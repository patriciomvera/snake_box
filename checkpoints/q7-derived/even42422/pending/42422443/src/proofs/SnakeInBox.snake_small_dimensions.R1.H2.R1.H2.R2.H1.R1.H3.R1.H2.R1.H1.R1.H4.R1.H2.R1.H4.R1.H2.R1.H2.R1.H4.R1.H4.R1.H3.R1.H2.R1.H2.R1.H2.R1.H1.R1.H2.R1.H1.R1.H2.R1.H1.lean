import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s37478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 93463857414180) (lf 57349)) (node (lf 15100813469) (lf 1008913531129298998) (lf 15100813469) (lf 15100813469)) (node (lf 129757137633420) (lf 8265105211006091182126) (lf 129757137633420) (lf 129757137633420)) (node (lf 9224444023324234301610) (lf 120959097602104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907719) (lf 3547567) (lf 11140726822) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 138549404860500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151174) (lf 131956025983066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679251) (lf 7453115184498247565320) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3260781) (lf 13153992772) (lf 1187857)) (node (lf 30239992635415) (lf 1116971880478834704) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492372788973043740) (lf 765688908842614796) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950943288) (lf 9002956938666584981512) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644171) (lf 819744752848519196) (lf 1098999263142838328) (lf 3959644171)) (node (lf 1441187619047669792) (lf 102265856147496) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693605) (lf 12819152934) (lf 7315693605) (lf 7315693605)) (node (lf 1056863) (lf 9003001976861882023948) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597575) (lf 3522845) (lf 15838576676) (lf 1597575)) (node (lf 10773348923201055662114) (lf 12885450816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 62128917192783) (lf 1080963973643927606) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 1098986074036666436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 3260747) (lf 11408965674) (lf 11476787339)) (node (lf 59926403964965) (lf 1117024662070427760) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777753) (lf 981902372551442516) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1062924286098046984) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 3449251) (lf 127556905664586) (lf 87970662170760)) (node (lf 1405158271937331240) (lf 9297933718055750565916) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 778319) (lf 1044912086343999500) (lf 778319) (lf 778319)) (node (lf 1153058410315186392) (lf 76971182948364) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129237020685) (lf 1116982328255512604) (lf 8707908145663846449220) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 1116985074618368040) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 990885382885965866) (lf 6912794663) (lf 6912794663)) (node (lf 2056383) (lf 11408850964) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 990899676335603748) (lf 4630683653)) (node (lf 127005875364007) (lf 14631067738) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953375891) (lf 119859653066816) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449960527) (lf 122609640030288) (lf 7449960527) (lf 7449960527))) (node (node (lf 95117487743115) (lf 3424599) (lf 7453367404769078444074) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 6420241635954756255760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626206978123) (lf 8855446079352376918102) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980582645) (lf 8707610875103090622472) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190509573) (lf 3539327) (lf 129756868477016) (lf 46731190509573)) (node (lf 102816351084699) (lf 138548935098396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 14965932052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846119099) (lf 8707628891700623392780) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 13087637548) (lf 9003056061838852423768) (lf 221199)) (node (lf 1035941177349128326) (lf 9150449846254446313516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 655423) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 8657969217) (lf 134148203675668) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 1062977062656868388) (lf 11208302727)) (node (lf 57727112224777) (lf 981897981551394894) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076869) (lf 123159127523406) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722695761) (lf 1099000919121363032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973575) (lf 3408225) (lf 120958225186866) (lf 1140973575)) (node (lf 12550856883) (lf 864770298930003984) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130743) (lf 118756383326216) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 10939924496) (lf 990899676335603768) (lf 14429642887)) (node (lf 16980123821) (lf 7084324435803647606824) (lf 16980123821) (lf 16980123821)) (node (lf 1892547) (lf 1826852) (lf 1892547) (lf 1892547)) (node (lf 16980599021) (lf 909804095509299212) (lf 16980599021) (lf 16980599021))) (node (node (lf 1237135) (lf 963877534318641198) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 100067235512366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976939) (lf 15838576735) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 1044953867785797652) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 1062942977795899428) (lf 90119)) (node (lf 12953329809) (lf 12483584058) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 864791189650931766) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 1004411581708681284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11342585993) (lf 3260741) (lf 129753513033766) (lf 11342585993)) (node (lf 96218878664843) (lf 1080981569252753494) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441748167) (lf 136354475212896) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255332403) (lf 8559919828922833928200) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361882121) (lf 3375473) (lf 127556503011396) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9298140877041540218896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 105012756152332) (lf 16980353243) (lf 16980353243)) (node (lf 113643749955257345633878072) (lf 9395404812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550643867) (lf 10940022812) (lf 945863679390908484) (lf 12550643867)) (node (lf 140750441922720) (lf 864783493069537320) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906709733) (lf 1004418176765280294) (lf 15906709733) (lf 15906709733)) (node (lf 974959) (lf 294932) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3490079) (lf 990889780730806308) (lf 1335443)) (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 105565599039546) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177957) (lf 1004418178912763974) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624500363) (lf 3490127) (lf 11409162282) (lf 13624500363)) (node (lf 1351139264859291660) (lf 7600761199080276983824) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 66526963769429) (lf 1080983764853276756) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867109) (lf 801715503818375176) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 3219847) (lf 14496235600) (lf 1812111379)) (node (lf 1531963) (lf 102265050841116) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 122606686879764) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 1098955282677268492) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164982626875817996) (lf 864783498371137576) (lf 9002956972751445442630) (lf 10478164982626875817996)) (node (lf 15369543813) (lf 95669054717996) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 12819251250) (lf 15638257831) (lf 15638257831)) (node (lf 1958111) (lf 13556596756) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 1062958370958917668) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 16107462768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1089988771729391762) (lf 138551351017536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194347) (lf 134155384815696) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 3227993) (lf 1062942977796210730) (lf 11610988683)) (node (lf 131403384938639) (lf 7600833256674315042832) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023543) (lf 7305676339897124077576) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 105564055560256) (lf 134155183489116) (lf 10182981046450943836164)) (node (lf 12953542813) (lf 8855364982673246896156) (lf 12953542813) (lf 12953542813)) (node (lf 942181) (lf 118760074313748) (lf 942181) (lf 942181)) (node (lf 70926889558109) (lf 107761535320076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 516111) (lf 981879287706239020) (lf 516111) (lf 516111)) (node (lf 58829979639883) (lf 119858310889516) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915945) (lf 14093639762) (lf 136904835915945) (lf 136904835915945)) (node (lf 17249050849) (lf 990899676335603732) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 6567806593440074252326) (lf 11208417415)) (node (lf 11342758024) (lf 1080977173353726030) (lf 11342758024) (lf 11342758024)) (node (lf 48933972254741) (lf 14362001492) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132323209296) (lf 1062970465587028060) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3154239495) (lf 3514795) (lf 13153894456) (lf 3154239495)) (node (lf 16308986035) (lf 117657408552976) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057755) (lf 105012487913480) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781943) (lf 134149546344456) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738647176) (lf 89619862028304) (lf 972888576092618808) (lf 10738647176)) (node (lf 2072733) (lf 8855211866882985787432) (lf 2072733) (lf 2072733)) (node (lf 1925283) (lf 108858027065380) (lf 1925283) (lf 1925283)) (node (lf 17249050869) (lf 882782498147827724) (lf 17249050869) (lf 17249050869))) (node (node (lf 1826959) (lf 837769597188259894) (lf 1826959) (lf 1826959)) (node (lf 15906611403) (lf 105564793733166) (lf 15906611403) (lf 15906611403)) (node (lf 7449960523) (lf 105015306289202) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 1099005860212703252) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 13153894436) (lf 1106053)) (node (lf 303139) (lf 963872585778118714) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 119858981978166) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 122608700489796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3211591) (lf 1044926379994841126) (lf 5033271307)) (node (lf 129204361715851) (lf 1080983768276009050) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441649815) (lf 138555109113976) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 765686706262409224) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512728588) (lf 3506545) (lf 13288210502) (lf 10035389081661512728588)) (node (lf 1107989974220161190) (lf 6715371533333206204444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 891817738975625228) (lf 15101304989) (lf 15101304989)) (node (lf 141303956283625) (lf 990868890009632780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 89620667334684) (lf 8117513256112264724548) (lf 12550627467)) (node (lf 614467) (lf 119858042454056) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 801734198536060970) (lf 15906676933) (lf 15906676933)) (node (lf 2105595) (lf 118753161674772) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3260709) (lf 5369167908) (lf 872488965)) (node (lf 56628540137479) (lf 1116998271643877440) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728595) (lf 131953878499386) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 111063492853834) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944059559941) (lf 3244369) (lf 127554758180906) (lf 15944059559941)) (node (lf 130303739125901) (lf 8855139796094808195088) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549304248956297300) (lf 1117015860944044116) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 13724936103172250681428) (lf 909801896485879816) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570453523) (lf 3441021) (lf 16375513168) (lf 5570453523)) (node (lf 11585104751532957909034) (lf 8265006121918684200988) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106390194929471084095537184) (lf 105015306240020) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832378013) (lf 981877088682983464) (lf 1044956066809086032) (lf 14832378013)) (node (lf 12027664488512300269574) (lf 6863008545114027376684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 13154115652) (lf 16577781927) (lf 16577781927)) (node (lf 8658067577) (lf 14764703764) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 129749620490276) (lf 2617319431)) (node (lf 31338833174565) (lf 16912769148) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327403610195) (lf 1116998268757901376) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611021453) (lf 3490139) (lf 9003001993354556440618) (lf 11611021453)) (node (lf 1071961176664227982) (lf 9150359758868735950864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 120959097626716) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 8117333079141820743688) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 119857706909763) (lf 945853783786061874) (lf 5838921751)) (node (lf 2072763) (lf 1116978477548601372) (lf 2072763) (lf 2072763)) (node (lf 106994141370981130044981282) (lf 129755190755348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020102025499227619420) (lf 115458116829196) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319063) (lf 1116987276527599660) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 138550008840236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803241) (lf 14967046232) (lf 136905372803241) (lf 136905372803241)) (node (lf 17248952545) (lf 115454224498708) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3522875) (lf 765703201487142950) (lf 1122313)) (node (lf 127554691580040) (lf 117660831105108) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045589) (lf 16643981396) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 1099008066416705644) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 3309923) (lf 14093533240) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 136349106503696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 990866691188293640) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528440295513) (lf 8707754990291166740488) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 118757994446984) (lf 981891930814890000) (lf 120952453726264) (lf 118757994446984)) (node (lf 516155) (lf 95668786282536) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 122609640030244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 8707754992490189996044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 12214362166) (lf 4362346525) (lf 4362346525)) (node (lf 14832672909) (lf 117659421818926) (lf 14832672909) (lf 14832672909)) (node (lf 16846266603) (lf 122607492530226) (lf 16846266603) (lf 16846266603)) (node (lf 3326217) (lf 91263223513124) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 14093533220) (lf 1597573)) (node (lf 1368227) (lf 1116994973108994106) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 138550679928886) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788191944845590572) (lf 1004421477313478724) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9597722763) (lf 3342663) (lf 1062940778772955174) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 1080987068958376032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191327264458147414166) (lf 1117005965339295822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315731) (lf 909801896485748744) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520417976457) (lf 3309941) (lf 129755660517446) (lf 88520417976457)) (node (lf 35737953558569) (lf 9150341751067296202780) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 122604942393356) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360920) (lf 801717702841630732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 8560262135479863541828) (lf 1286173)) (node (lf 1663171) (lf 138549740404776) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 891817740988891178) (lf 7047274567) (lf 7047274567)) (node (lf 2105535) (lf 882796790993436692) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 129749620293668) (lf 1409392645)) (node (lf 96218610196615) (lf 688163) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438002440724053245970) (lf 8265105217603160948794) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 990902975072010314) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652990688889487364) (lf 3195219) (lf 8117369126630537445418) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 92368640737296) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711950553) (lf 1135043453861691476) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 1044909887320260616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 3383707) (lf 129756465823826) (lf 14161240211)) (node (lf 12550824091) (lf 119857237147676) (lf 12550824091) (lf 12550824091)) (node (lf 123709890961569) (lf 122608700391444) (lf 123709890961569) (lf 123709890961569)) (node (lf 16846315739) (lf 7305676342096147333132) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 837764099630121004) (lf 8560280157574954451026) (lf 270359)) (node (lf 118211393151111) (lf 9150404810258172526636) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642343) (lf 14966898758) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034801) (lf 107756703383572) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 1098993765584617508) (lf 4764917767)) (node (lf 57728185999399) (lf 113262784577614) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995624981) (lf 8855446067257749012544) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040714415) (lf 990910678095855704) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119757) (lf 3293533) (lf 107764085456946) (lf 11611119757)) (node (lf 63225878437907) (lf 819734302656217104) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855771) (lf 74773166325768) (lf 138003407855771) (lf 138003407855771)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 774708755769425936) (lf 8560235103986494619698) (lf 1761431)) (node (lf 1581229) (lf 9298140883638609985564) (lf 1581229) (lf 1581229)) (node (lf 1876163) (lf 122606686879780) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 129751768203276) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 11678277678) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 1080958476085788716) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 15570821224) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162371) (lf 990907372917112852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188959098322862084) (lf 3440961) (lf 11140530214) (lf 1188959098322862084)) (node (lf 32438613270539) (lf 123158389325908) (lf 32438613270539) (lf 32438613270539)) (node (lf 65426915254343) (lf 131955757547606) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663525096) (lf 76974940848136) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222791) (lf 3309929) (lf 15838576696) (lf 11745222791)) (node (lf 31339772796967) (lf 963849490866536464) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 66528306077753) (lf 990866690986868744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 756694358065217564) (lf 1044950569250865208) (lf 3959660571)) (node (lf 1564859) (lf 100066832859176) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 129749620613156) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 1098955282677628940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092321) (lf 107214598209590) (lf 6510092321) (lf 6510092321)) (node (lf 120959836651660) (lf 136351119769646) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943787) (lf 1062972119552196658) (lf 16040943787) (lf 16040943787)) (node (lf 3260685) (lf 93462246801444) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 945849385739436068) (lf 90117)) (node (lf 1319057) (lf 1080963977066709046) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 102266795671606) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 129755190755384) (lf 1941613) (lf 1941613))) (node (node (lf 11342520455) (lf 3178821) (lf 118758396592166) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 981902379597906006) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103366625961301253300994070) (lf 136354072559706) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679219) (lf 630578719991365640) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 3309933) (lf 115461874925636) (lf 9346855575561)) (node (lf 65424633258023) (lf 1134986279256752144) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 12818939916) (lf 15101305051) (lf 15101305051)) (node (lf 113643749955258445950812216) (lf 8707854069482969071624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 837759151358033948) (lf 1062977062656868408) (lf 6107389979)) (node (lf 1441222253865320504) (lf 837761895305265192) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852564549) (lf 14966636582) (lf 7852564549) (lf 7852564549)) (node (lf 1007735) (lf 8707908114877520871436) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3359007) (lf 16375513124) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750412305) (lf 1116992771199762486) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484331) (lf 1099000917779185732) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3293515) (lf 107763548586026) (lf 13624270987)) (node (lf 59926403964941) (lf 1135039058432458864) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332287348821) (lf 1008923970718318676) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867123) (lf 747672307484622856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 87970662154376) (lf 3506553) (lf 129755928952906) (lf 87970662154376)) (node (lf 11511308769138242404392) (lf 95667980976156) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843423) (lf 1062926485121916940) (lf 1843423) (lf 1843423)) (node (lf 1153058410180968664) (lf 945832893064970252) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10477894764999764770828) (lf 1134996726765027356) (lf 9003056050843736145988) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 1134999473396285480) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 1044928579018416170) (lf 16040927463) (lf 16040927463)) (node (lf 2023663) (lf 11945787412) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 1044942872669356068) (lf 4630814725)) (node (lf 127005875298439) (lf 14631329882) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605092909203) (lf 123158187999296) (lf 133605092909203) (lf 133605092909203)) (node (lf 7449927759) (lf 122610042732624) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940491) (lf 3490135) (lf 8707746001783609655338) (lf 9731940491)) (node (lf 96218744414351) (lf 6715389541134645952528) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398212635) (lf 9150593984532266614870) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 93467615510536) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 89619861889040) (lf 134154915053656) (lf 1243008891726479364)) (node (lf 9224227823600260169882) (lf 927827290783072284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 115461539381268) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9298289549712696230074) (lf 9002776796880513089548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 927836092177694764) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 113261241024556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004648) (lf 1564752) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 8657838145) (lf 107757508788244) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 1099005860212703268) (lf 13355786375)) (node (lf 57728185999369) (lf 1008919577168183374) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672078421) (lf 131955220676686) (lf 64327672078421) (lf 64327672078421)) (node (lf 111225898279995991999184976) (lf 1044956072647655516) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3154255887) (lf 3440993) (lf 127555295051826) (lf 3154255887)) (node (lf 12282388627) (lf 8265006115321614434320) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 891817738707189768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880279) (lf 120955406614536) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 13087408144) (lf 1098986069003108408) (lf 14429905047)) (node (lf 16980123805) (lf 94569274638376) (lf 16980123805) (lf 16980123805)) (node (lf 1892515) (lf 122607492284452) (lf 1892515) (lf 1892515)) (node (lf 16980599005) (lf 945832893065134092) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564823) (lf 981891932828155950) (lf 1564823) (lf 1564823)) (node (lf 14832722117) (lf 819750795330633774) (lf 14832722117) (lf 14832722117)) (node (lf 8255283307) (lf 16376127604) (lf 8255283307) (lf 8255283307)) (node (lf 3293443) (lf 1062968266563715092) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 1098971775351734308) (lf 155655)) (node (lf 15100813457) (lf 13087752250) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 113261912113206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662957) (lf 909834889686761540) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 756683911430455428) (lf 3293509) (lf 134151559610406) (lf 756683911430455428)) (node (lf 129204361732267) (lf 1135024764781297750) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415315) (lf 138553498501216) (lf 135804250415315) (lf 135804250415315)) (node (lf 7718199347) (lf 8707493781512778776584) (lf 7718199347) (lf 7718199347))) (node (node (lf 44532435656717) (lf 3408241) (lf 129755526299716) (lf 44532435656717)) (node (lf 93696104730988573316399126) (lf 9298167898639304491024) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853149) (lf 122604942196748) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554793) (lf 882782497342128140) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 13087506460) (lf 990899676335702084) (lf 14698127515)) (node (lf 1597507) (lf 113260972589096) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1099000915765919782) (lf 16443580645) (lf 16443580645)) (node (lf 974943) (lf 107756703219732) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1044932977064558628) (lf 1597587)) (node (lf 30239724216359) (lf 981890282822516800) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513262256791076880) (lf 113262180548666) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507057823917) (lf 1044943972181205062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 3539279) (lf 115460130095146) (lf 1155085)) (node (lf 1351139264859242508) (lf 702640712344371216) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12691900407449987498068) (lf 1117012562409111636) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727597867093) (lf 74770549080072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 3375485) (lf 14764703824) (lf 3422724115)) (node (lf 32439015923739) (lf 105563585773596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1564692) (lf 1843297) (lf 1843297)) (node (lf 8255332443) (lf 6272640659568023879692) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361549) (lf 11275624488) (lf 9002956974950468698186) (lf 10537361549)) (node (lf 125357547602052) (lf 783720898799976492) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 14966734898) (lf 16040911047) (lf 16040911047)) (node (lf 1958079) (lf 655380) (lf 1958079) (lf 1958079)))) (node (node (node (lf 107761535877253) (lf 3457325) (lf 1098987168514752548) (lf 107761535877253)) (node (lf 8486322021408760414342) (lf 16107724912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1089990970752647314) (lf 981890277923520576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194343) (lf 972892974609006674) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 3277145) (lf 8117513241818613563434) (lf 95117487743109)) (node (lf 855780147877691534) (lf 774698306382430224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825607806998102042) (lf 9150666047623862812768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147507) (lf 7453250292487068925960) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243039678521843716) (lf 1335363) (lf 129757942218856) (lf 1243039678521843716)) (node (lf 16980123835) (lf 981870486714220572) (lf 16980123835) (lf 16980123835)) (node (lf 876647) (lf 120952655151124) (lf 876647) (lf 876647)) (node (lf 68727329366109) (lf 108861046964236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778255) (lf 1008900885470511148) (lf 778255) (lf 778255)) (node (lf 50033081278475) (lf 123156845821996) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803301) (lf 14966997074) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249018097) (lf 1044942872669356052) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 765703199876530214) (lf 13355901063)) (node (lf 15570641062) (lf 1135020366734786638) (lf 15570641062) (lf 15570641062)) (node (lf 64327403610133) (lf 14630469716) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 1098999268176199772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3539297) (lf 13288128568) (lf 5301985295)) (node (lf 16308920467) (lf 119856431841296) (lf 16308920467) (lf 16308920467)) (node (lf 53332555816989) (lf 1004418174752014344) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577650871) (lf 990866690986672136) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446984) (lf 107212048072720) (lf 1044946171204288568) (lf 118757994446984)) (node (lf 16979959965) (lf 9150359772062875484200) (lf 16979959965) (lf 16979959965)) (node (lf 1990851) (lf 122608834625572) (lf 1990851) (lf 1990851)) (node (lf 141304224653533) (lf 7748515293456293724172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627507527822) (lf 864791194952532022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722061) (lf 864786791604420654) (lf 14832722061) (lf 14832722061)) (node (lf 8255266891) (lf 122607492333618) (lf 8255266891) (lf 8255266891)) (node (lf 3178761) (lf 765703198936973348) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 13288128548) (lf 1138821)) (node (lf 319523) (lf 981886984287633466) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 123157516910646) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 945863680263340100) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033287691) (lf 3227975) (lf 1062940778772758566) (lf 5033287691)) (node (lf 6862972516324592599178) (lf 1080983770423492698) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804116164807) (lf 981897974504915022) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 9126969352) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512728584) (lf 3539313) (lf 118760544075846) (lf 10035389081661512728584)) (node (lf 1107989974220161174) (lf 7084306414808068325404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218653) (lf 891789698409218060) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283609) (lf 747674506507878412) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111115) (lf 107212853379100) (lf 8560235113882099269700) (lf 14698111115)) (node (lf 680003) (lf 123156577386536) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1004400584847409194) (lf 16443547845) (lf 16443547845)) (node (lf 2105591) (lf 120952453365780) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 115454224302116) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 136351925076026) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484325) (lf 945866978798223434) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3260753) (lf 129753781469226) (lf 24740957921293)) (node (lf 15906218125) (lf 9297861653864642740240) (lf 15906218125) (lf 15906218125)) (node (lf 136904298930391) (lf 1135030259721961556) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724918087124272316500) (lf 74772159692808) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013723795) (lf 3506557) (lf 118761349382226) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 113260167282716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106390194929471084095471648) (lf 12818251796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980599019) (lf 6567806579146423091212) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345229) (lf 1008898686447255592) (lf 1062970465587003472) (lf 14832345229)) (node (lf 12027736546106338197510) (lf 7084369473998944649260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 14966882372) (lf 15503777959) (lf 15503777959)) (node (lf 8658067569) (lf 15570108436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 972892974139195428) (lf 4764803079)) (node (lf 22542605918217) (lf 16912449603) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369429) (lf 8043744292016778559552) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040943791) (lf 1062964968028889170) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 3539291) (lf 8707908131370195288106) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 95667175669776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 860264503768612872) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986896983) (lf 8707628889501600137224) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237139) (lf 138549404860483) (lf 990889780730855474) (lf 1237139)) (node (lf 12550774941) (lf 1134992876326518812) (lf 12550774941) (lf 12550774941)) (node (lf 1892581) (lf 129749620613140) (lf 1892581) (lf 1892581)) (node (lf 14020102025499227553884) (lf 118756651761676) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319055) (lf 1116999921515298860) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 8265069181109560524844) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 14765514844) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 17248952513) (lf 120952453726228) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 8117333095634495160358) (lf 22541129293831)) (node (lf 15570641032) (lf 119857706909780) (lf 15570641032) (lf 15570641032)) (node (lf 64327135043605) (lf 16912449620) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 630578715964833800) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892722831) (lf 3342691) (lf 14496235576) (lf 13892722831)) (node (lf 2007219) (lf 138548129792016) (lf 2007219) (lf 2007219)) (node (lf 68725987057749) (lf 1044909887320743944) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528440295481) (lf 7748542312855034740744) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14496825480) (lf 1008895936393117712) (lf 134148203872312) (lf 14496825480)) (node (lf 516151) (lf 7895990182247599030312) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 118753631862820) (lf 1876069) (lf 1876069)) (node (lf 16980549869) (lf 945832893065330700) (lf 16980549869) (lf 16980549869))) (node (node (lf 6509830173) (lf 13087719478) (lf 6509830173) (lf 6509830173)) (node (lf 15906414733) (lf 119858445107246) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 1004418177570586674) (lf 15906726091) (lf 15906726091)) (node (lf 3178765) (lf 972868784883023908) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 14496235556) (lf 1138823)) (node (lf 1400995) (lf 1135009371618508858) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 927841584434233398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314358828) (lf 990899676537126980) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10403029131) (lf 3162443) (lf 9002956955159259398182) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 1117015863829921888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571222) (lf 8265105228598277226574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315699) (lf 74772159561736) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 3342709) (lf 134153707094086) (lf 720655664502898824)) (node (lf 66524816023607) (lf 6715389547731715719196) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1004418175020449804) (lf 794719) (lf 794719)) (node (lf 1153058410315284712) (lf 76969572335628) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944730714125) (lf 1008913529384468508) (lf 8707836088069808390212) (lf 15944730714125)) (node (lf 1728707) (lf 927833887852838952) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 105014769614890) (lf 7047274535) (lf 7047274535)) (node (lf 2056439) (lf 945847186716147732) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 134148203675684) (lf 2483134469)) (node (lf 127005338443943) (lf 1335380) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020455122562727954) (lf 113262583201856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 1044946171204460618) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 3227987) (lf 909820588183715882) (lf 9887652997286160605194)) (node (lf 11142112669538808283150) (lf 756683907872915472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136354476007638) (lf 8265123247394833252438) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712114419) (lf 1062924286098178056) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 3408255) (lf 134154512400466) (lf 14161436819)) (node (lf 16845856947) (lf 123155772080156) (lf 16845856947) (lf 16845856947)) (node (lf 1153045214564942040) (lf 122608834625556) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16846315707) (lf 765688907835981836) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 878304193461829676) (lf 8707854110164899299410) (lf 270351)) (node (lf 127007486173319) (lf 105564659515436) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642341) (lf 13557555274) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034785) (lf 115454224302100) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 1044953867785797668) (lf 4765048839)) (node (lf 57727112241161) (lf 963883580894396494) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 13825114190) (lf 64327135158341) (lf 64327135158341)) (node (lf 8855513644349823500462) (lf 990910671653404760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6346382602072256233604) (lf 3342685) (lf 11946033202) (lf 6346382602072256233604)) (node (lf 11289668611578869858322) (lf 9150404794865009737744) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675210) (lf 860280996443275272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130803) (lf 111059801817096) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 819744752043212816) (lf 8560280139982768406578) (lf 12282159251)) (node (lf 1581213) (lf 8855446047466539712540) (lf 1581213) (lf 1581213)) (node (lf 1876131) (lf 122606955348004) (lf 1876131) (lf 1876131)) (node (lf 139105067245789) (lf 134149814779916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 13087653934) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 8265105209906579554348) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465768) (lf 15570108511) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3187075) (lf 1044950569250865172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 3473729) (lf 107763280150566) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 131948912214051) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 6567671468958578475016) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3178861) (lf 16375513144) (lf 13892706439)) (node (lf 31339772796951) (lf 981863889644453904) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861204) (lf 76972189450252) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66528305946681) (lf 1062924286098538504) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107144219) (lf 774708756574732316) (lf 1098993765584617528) (lf 6107144219)) (node (lf 1564855) (lf 819747496795750440) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 129757338239012) (lf 7047258149) (lf 7047258149)) (node (lf 1056891) (lf 8117513225325939146764) (lf 1056891) (lf 1056891))) (node (node (lf 1319069) (lf 963870386754863158) (lf 1319069) (lf 1319069)) (node (lf 129755929673868) (lf 138550143057966) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187)) (node (lf 3293453) (lf 882798990016725028) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 990885382684229668) (lf 155653)) (node (lf 1581217) (lf 1135007172595253302) (lf 1581217) (lf 1581217)) (node (lf 44535523139655) (lf 837769591886659638) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 129757338239032) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731907717) (lf 3195205) (lf 120957419880486) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 1008923975214694486) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151126) (lf 138553095848026) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 7748263089678137262088) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361898509) (lf 3342701) (lf 118760409858116) (lf 44531361898509)) (node (lf 65424633258007) (lf 8265105194513416765456) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103322218715) (lf 9396019212) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643491687329514818043960) (lf 9003001974662858768392) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361555) (lf 878304192388087836) (lf 1099005860212703288) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 8264979106917989695528) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 1004410480183771174) (lf 7852564517) (lf 7852564517)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3408159) (lf 891810587452260388) (lf 1335435)) (node (lf 10773348921001831055364) (lf 927847087293972544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843434513) (lf 1135007169977679926) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726061) (lf 909835982755938374) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 3342667) (lf 108863060230186) (lf 11476885643)) (node (lf 59926403915789) (lf 1135043456478969976) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426882133) (lf 1080981565829988436) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159701) (lf 765686706262540296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 3539321) (lf 134153975529546) (lf 1204243)) (node (lf 1405189058262908968) (lf 100066027552796) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 2056315) (lf 990868890009763852) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 8265123222106065813544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1062942977796333610) (lf 16577798375) (lf 16577798375)) (node (lf 2023647) (lf 458772) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 1062957271447273508) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 15033720928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1089990970954113218) (lf 131954281152576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7449927727) (lf 120959097602128) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049483) (lf 3178841) (lf 8707755008982864412714) (lf 95118293049483)) (node (lf 131403384971431) (lf 7084324422609508073488) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072694859) (lf 9298167937122211463254) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549861) (lf 6567806576947399835656) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243039678521843730) (lf 92369916026920) (lf 127558113624156) (lf 1243039678521843730)) (node (lf 1581243) (lf 8043708243428550230044) (lf 1581243) (lf 1581243)) (node (lf 843877) (lf 115455096930324) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 97865930522636) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 94568939421740) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 11543412780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 778320) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249050873) (lf 945863679390810132) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 1099008059235991588) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 1008919579315667022) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51133264076821) (lf 136353267253326) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132323242088) (lf 1044956066809110620) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3473761) (lf 129754318340146) (lf 5301739535)) (node (lf 16308953267) (lf 113259361976336) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 909832137216704520) (lf 1810525) (lf 1810525)) (node (lf 16577880247) (lf 127552476479496) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563860617) (lf 927831143100301328) (lf 1062958370958917688) (lf 14563860617)) (node (lf 1417373) (lf 7600833269868454576168) (lf 1417373) (lf 1417373)) (node (lf 1990891) (lf 14965735460) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 1044912086343680012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826967) (lf 1008913530592428078) (lf 1826967) (lf 1826967)) (node (lf 15906463941) (lf 102266258800686) (lf 15906463941) (lf 15906463941)) (node (lf 7315742795) (lf 16375513183) (lf 7315742795) (lf 7315742795)) (node (lf 3318163) (lf 1062970465587003412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 11945787428) (lf 155659)) (node (lf 15101075617) (lf 927843788759089210) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 12214501430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 909834883244310596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3342661) (lf 801731996895559718) (lf 1138699)) (node (lf 102816082649227) (lf 1008926174237950042) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748119) (lf 136355548954736) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 9002641686692668473352) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 134153572876356) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 9298239956233342550032) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 882810539720867852) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775554777) (lf 76971182817292) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627475) (lf 927831143905607708) (lf 1098986069003206724) (lf 12550627475)) (node (lf 565315) (lf 11274977320) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 12819185706) (lf 15638241477) (lf 15638241477)) (node (lf 909407) (lf 5369004052) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 108856349229092) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 1008911880586788928) (lf 30239321546759) (lf 30239321546759)) (node (lf 1513271052884099088) (lf 12482936890) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980517101) (lf 1062958370959122502) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559947) (lf 3178833) (lf 118758665027626) (lf 15944059559947)) (node (lf 11611234445) (lf 8043483056850111528976) (lf 11611234445) (lf 11611234445)) (node (lf 1549291054346977364) (lf 1135026961187029076) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 112434676557187077582389332) (lf 882780298319003656) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570207763) (lf 3391869) (lf 15570108496) (lf 5570207763)) (node (lf 67623924949035) (lf 864776895999770652) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555800657) (lf 778260) (lf 53332555800657) (lf 53332555800657)) (node (lf 8255332411) (lf 91268860657676) (lf 8255332411) (lf 8255332411))) (node (node (lf 14832345243) (lf 13087604776) (lf 990907372917112912) (lf 14832345243)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1564728) (lf 16040911015) (lf 16040911015)) (node (lf 9445859000902036996286) (lf 14093533204) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1062960569982205988) (lf 1105927)) (node (lf 8486322024707295297670) (lf 16644595832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 1008911876090396736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194319) (lf 990907379560972370) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940485) (lf 3359067) (lf 9002956957358282653738) (lf 9731940485)) (node (lf 1071961176664260774) (lf 8264916043329066860560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 9298240000213807661152) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147495) (lf 765686708812726280) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 13086916643) (lf 134155988795496) (lf 1237015)) (node (lf 1532077) (lf 1008892084881096732) (lf 1532077) (lf 1532077)) (node (lf 942183) (lf 127556167467028) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 111060070252556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614215221262) (lf 1008913530458210348) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 131952938975276) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789388457) (lf 14497079384) (lf 132506789388457) (lf 132506789388457)) (node (lf 17249018081) (lf 1062957271447273492) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 7305676356389798494246) (lf 13356032135)) (node (lf 127554691580040) (lf 117653516222499) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045637) (lf 15033172052) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347177) (lf 1099000919389798492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 3162467) (lf 13556596792) (lf 9731956875)) (node (lf 133603213631667) (lf 123154966773776) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 972852292678778888) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 1062924286098341896) (lf 2039929) (lf 2039929))) (node (node (lf 14496825494) (lf 963859940119330832) (lf 1062960569982206008) (lf 14496825494)) (node (lf 1135012671697289372) (lf 9297933724652820332584) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1990819) (lf 111057050353700) (lf 1990819) (lf 1990819)) (node (lf 17249050861) (lf 8707745985290935238668) (lf 17249050861) (lf 17249050861))) (node (node (lf 1318945) (lf 12214255651) (lf 1318945) (lf 1318945)) (node (lf 15906463885) (lf 113261375242286) (lf 15906463885) (lf 15906463885)) (node (lf 7181262891) (lf 1004411580500721714) (lf 7181262891) (lf 7181262891)) (node (lf 3211529) (lf 11140382756) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 13556596772) (lf 1204357)) (node (lf 352291) (lf 1008908582051905594) (lf 352291) (lf 352291)) (node (lf 131405532684431) (lf 131953610063926) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 1004418178778546244) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885902347) (lf 3260743) (lf 7748515307749944885286) (lf 2885902347)) (node (lf 8633913991695816810658) (lf 1135026963804553306) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211661586583) (lf 1008919572671791182) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 882780298318872584) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512712200) (lf 3195253) (lf 120959567364166) (lf 10035389081661512712200)) (node (lf 1107989974220062870) (lf 92369446043676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 909832137485139980) (lf 16980353181) (lf 16980353181)) (node (lf 136905641238745) (lf 765688905285795852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373275) (lf 963859940924637212) (lf 8707809066472044118084) (lf 14698373275)) (node (lf 1614019) (lf 131952670539816) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 93464864161834) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105583) (lf 127550328438804) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 120952453529636) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 13825761358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63227757748243) (lf 138550948364346) (lf 63227757748243) (lf 63227757748243)) (node (lf 15906676909) (lf 1004418179181199434) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888517) (lf 3342673) (lf 134151828045866) (lf 24740957888517)) (node (lf 129753983303820) (lf 6715371526736136437776) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101272279) (lf 1117024657037197396) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781798484) (lf 945830694041714696) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161207443) (lf 3539325) (lf 120960372670546) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 10469670940) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471083827036192) (lf 6375800852) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16980599003) (lf 765688906225369100) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 1134999476013858856) (lf 1098999263142838352) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 100067101294636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 13289119814) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067553) (lf 15838576660) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 990907372917112868) (lf 4764852231)) (node (lf 57727112241189) (lf 16913031292) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995625029) (lf 8265105220901695832128) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040911055) (lf 1062972121699680338) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3178845) (lf 9003074050948594499626) (lf 10537246853)) (node (lf 1466419) (lf 783705505637187600) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 630578720997998600) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986896951) (lf 9127264264) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237127) (lf 734172510832263184) (lf 1044932977064607794) (lf 1237127)) (node (lf 16980074669) (lf 8265105201110486532124) (lf 16980074669) (lf 16980074669)) (node (lf 1925349) (lf 134153237331988) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 120955675049996) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1564833) (lf 1135001675037114412) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 8855364991469339918380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 14764728412) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 17248821441) (lf 134148203872276) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 22541129293829) (lf 3375425) (lf 8707628905994274553894) (lf 22541129293829)) (node (lf 1400875) (lf 119859854393428) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 140753663541484) (lf 630578717038575624) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 3211625) (lf 14764703800) (lf 11745222795)) (node (lf 1999026) (lf 927820693713305616) (lf 1999026) (lf 1999026)) (node (lf 53332555767837) (lf 1062954524547579912) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926621122617) (lf 8117477194329896861704) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1269787) (lf 1080953530431176720) (lf 972892974139195448) (lf 1269787)) (node (lf 516143) (lf 8264925063722461151272) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 120952655151140) (lf 7315726437) (lf 7315726437)) (node (lf 16980549853) (lf 990868890010124300) (lf 16980549853) (lf 16980549853))) (node (node (lf 4362346513) (lf 927841589735833654) (lf 4362346513) (lf 4362346513)) (node (lf 15906611341) (lf 123156980039726) (lf 15906611341) (lf 15906611341)) (node (lf 15906726059) (lf 1044932977064927282) (lf 15906726059) (lf 15906726059)) (node (lf 3195149) (lf 1062940778772611108) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 14764703780) (lf 1204359)) (node (lf 1466531) (lf 12885426211) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 981884780365381686) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091627) (lf 1044942872669577284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3195211) (lf 8560262118987189125158) (lf 11476770955)) (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061472918) (lf 9298167932724164952142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 945830694041583624) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 3252619) (lf 13556645962) (lf 79724123619464)) (node (lf 66524279136297) (lf 94568469331996) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 972854491702034444) (lf 778331) (lf 778331)) (node (lf 1153058410315284696) (lf 882782497342259212) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 51129237069837) (lf 1080953531236483100) (lf 8707854102468317904964) (lf 51129237069837)) (node (lf 1613893) (lf 981877083783987240) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 93464864358442) (lf 7986798663) (lf 7986798663)) (node (lf 2056431) (lf 1044926379994693652) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 945863679390810148) (lf 4630618117)) (node (lf 100616656707719) (lf 1597524) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222074355730) (lf 12885590080) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211023) (lf 1062960569982378058) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997285959254020) (lf 3277139) (lf 990885382684344362) (lf 9887652997285959254020)) (node (lf 11142328850567594852390) (lf 8264898028930557345808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 16980549875) (lf 1098953083654012936) (lf 16980549875) (lf 16980549875))) (node (node (lf 945853788618670227) (lf 3473791) (lf 120960775323736) (lf 945853788618670227)) (node (lf 12550758555) (lf 131951865233436) (lf 12550758555) (lf 12550758555)) (node (lf 1013431976714764448) (lf 111057050353684) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16846250203) (lf 8117333081340843999244) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 864785697394393132) (lf 9003002015344788996178) (lf 778273)) (node (lf 1035945575865442498) (lf 864785692092792876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 13556768842) (lf 66528037642281) (lf 66528037642281)) (node (lf 8658034753) (lf 118753161838612) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 1062970465587003428) (lf 9597689991)) (node (lf 31338833158153) (lf 963883583041880142) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734814781461) (lf 117661569302606) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1044953867785855064) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3318163) (lf 115460666966066) (lf 1171471)) (node (lf 11289920813158002606098) (lf 102264245534736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 12818907144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130791) (lf 9127460872) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 837759150552727568) (lf 945863679390810168) (lf 14429642899)) (node (lf 2072769) (lf 9298167905236374257692) (lf 2072769) (lf 2072769)) (node (lf 1925351) (lf 1564708) (lf 1925351) (lf 1925351)) (node (lf 16980599029) (lf 882782497342423052) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564827) (lf 927848737299611694) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 8855446056262632734764) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621449384) (lf 15571083368) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3219847) (lf 1062964968028782612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188972292462395396) (lf 3506497) (lf 108862791794726) (lf 1188972292462395396)) (node (lf 32438747488267) (lf 131952334995540) (lf 32438747488267) (lf 32438747488267)) (node (lf 65426781003847) (lf 138552827412566) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 630578718380752904) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 3195245) (lf 108864805060676) (lf 13892968591)) (node (lf 65424767508531) (lf 1008885487811330064) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839366271999406669852) (lf 76972189581324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 66527500640313) (lf 8117513223126915891208) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959644179) (lf 878296495806578716) (lf 1044956066809086008) (lf 3959644179)) (node (lf 1564847) (lf 7896026211044618059816) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117)) (node (lf 1056887) (lf 9002956940865608237068) (lf 1056887) (lf 1056887))) (node (node (lf 10805813393) (lf 981884785264377910) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682572) (lf 1008901980485746734) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846250155) (lf 122608700391480) (lf 16846250155) (lf 16846250155)) (node (lf 3326221) (lf 891806189405683748) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3490065) (lf 1044928579017981988) (lf 548869)) (node (lf 1843361) (lf 864793393975787578) (lf 1843361) (lf 1843361)) (node (lf 61028331806795) (lf 105565330604086) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722712109) (lf 891820491177246788) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11342520453) (lf 3227973) (lf 127554489745446) (lf 11342520453)) (node (lf 102816082665643) (lf 1008923977362178134) (lf 102816082665643) (lf 102816082665643)) (node (lf 103367511432038939215052822) (lf 131956428636256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332435) (lf 8117197971152999383048) (lf 8255332435) (lf 8255332435))) (node (node (lf 44531361898505) (lf 3285391) (lf 120959433146436) (lf 44531361898505)) (node (lf 65424633159703) (lf 8265123208911926280208) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890977949) (lf 1004400582834143244) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445145505848) (lf 76968230027276) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361547) (lf 864780749122306076) (lf 8707755023276515573828) (lf 10537361547)) (node (lf 1441222253865320480) (lf 105564391079976) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6778560549) (lf 1004411579695415334) (lf 6778560549) (lf 6778560549)) (node (lf 1007711) (lf 91262015537172) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597579) (lf 3473695) (lf 945853783786012708) (lf 1597579)) (node (lf 10773348923200854310916) (lf 105564055699520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192721) (lf 8043744286519220420662) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 122608834707526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624369291) (lf 3359055) (lf 111062083518506) (lf 13624369291)) (node (lf 1351104630041640972) (lf 85771570872336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526963769431) (lf 1008926169741606996) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329415253) (lf 9127100424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 3187075) (lf 14093533264) (lf 1543675923)) (node (lf 1405189058732695592) (lf 819740899725983772) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827031) (lf 6375637012) (lf 1827031) (lf 1827031)) (node (lf 8389615707) (lf 1044912086343516172) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164982626875818004) (lf 774711505823563816) (lf 990900775847329862) (lf 10478164982626875818004)) (node (lf 11953940565910645915652) (lf 7084333445201925619756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1099000916034355242) (lf 15638257863) (lf 15638257863)) (node (lf 2023615) (lf 13153894420) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 1098986069003108388) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 15033983072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981902380672499858) (lf 136352327729216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449731119) (lf 134153237332048) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3211609) (lf 8707773023381373927466) (lf 10537246859)) (node (lf 131403384971407) (lf 94567664025616) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135043461982863588) (lf 765686707202113544) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1243039678052057092) (lf 94568939282476) (lf 129757136912476) (lf 1243039678052057092)) (node (lf 12953542829) (lf 8265069172313467502620) (lf 12953542829) (lf 12953542829)) (node (lf 876645) (lf 122609640030228) (lf 876645) (lf 876645)) (node (lf 68727732019293) (lf 9395699724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 778263) (lf 963864889196724268) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 117659287601196) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 14094426194) (lf 132506789404841) (lf 132506789404841)) (node (lf 17249050865) (lf 972885277557686292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3326265) (lf 93469628776486) (lf 13355835527)) (node (lf 128104447402121) (lf 1080977171206242382) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610181) (lf 138552290541646) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242064) (lf 1062970471157170268) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154239499) (lf 3490145) (lf 134152364916786) (lf 3154239499)) (node (lf 12550824083) (lf 9664364560) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 909801897895477256) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781975) (lf 129751499767816) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942537) (lf 927848735286345744) (lf 945866977925742648) (lf 14563942537)) (node (lf 2072749) (lf 8264916056523206393896) (lf 2072749) (lf 2072749)) (node (lf 1925315) (lf 122608700391460) (lf 1925315) (lf 1925315)) (node (lf 141304224719069) (lf 1062926485121597452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 1080971124630487086) (lf 1564815) (lf 1564815)) (node (lf 13624713357) (lf 837765193840148526) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 16376389748) (lf 7315742763) (lf 7315742763)) (node (lf 3326211) (lf 1098999263142838292) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 458788) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 102265520816186) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 117659958689846) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792429613) (lf 107764957970500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885787659) (lf 3162439) (lf 8560090982201348735014) (lf 2885787659)) (node (lf 129205167055019) (lf 1008926176385433690) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415303) (lf 138554572243056) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846332147) (lf 74769206771720) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 111063962566726) (lf 10035389073414974177288)) (node (lf 855784546461073558) (lf 6346436651858344083484) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 882782499154460684) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 945832893064839180) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 7969939303522319876164) (lf 14698111123)) (node (lf 581699) (lf 117659019165736) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 11409285162) (lf 16443613413) (lf 16443613413)) (node (lf 115457138689183988937637950) (lf 115454224138260) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3227941) (lf 111055640920100) (lf 1089541)) (node (lf 56628540153895) (lf 1080969474624847936) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513271053890756624) (lf 123157785346106) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104396091565) (lf 1099000917913403462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740152582155) (lf 3211601) (lf 120957688315946) (lf 24740152582155)) (node (lf 15906218155) (lf 8264843985735028801552) (lf 15906218155) (lf 15906218155)) (node (lf 1549304248486510676) (lf 1080987063388209236) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 13724936103172250681444) (lf 891787497707962376) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422740499) (lf 3416479) (lf 15838576720) (lf 3422740499)) (node (lf 11584834533905444192282) (lf 8043645193033766928412) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106390194929471084095537232) (lf 1826836) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8255135803) (lf 747674507715854348) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813389) (lf 107213658685480) (lf 1098993765584617552) (lf 10805813389)) (node (lf 12027736550504854511682) (lf 9297942734051098345516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 13154902084) (lf 16577781959) (lf 16577781959)) (node (lf 2105473) (lf 14496235540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3408175) (lf 120952453726244) (lf 1543577607)) (node (lf 1384489) (lf 16912449571) (lf 1384489) (lf 1384489)) (node (lf 48933972369477) (lf 1080969471202066496) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 3391835) (lf 8707854088174666743850) (lf 10537279629)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139091) (lf 122609103093823) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 7748398197666958622728) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175943) (lf 117658683621443) (lf 134156257230956) (lf 3691175943)) (node (lf 1532061) (lf 1080949679992766492) (lf 1532061) (lf 1532061)) (node (lf 942187) (lf 127550328922132) (lf 942187) (lf 942187)) (node (lf 14020102025499227619436) (lf 9395896332) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1319067) (lf 1080958479508570156) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 136350985551916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835899561) (lf 14496292952) (lf 136904835899561) (lf 136904835899561)) (node (lf 17249018049) (lf 1098986069003108372) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7453250308979743342630) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 117658683621460) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995510293) (lf 16107044948) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837160) (lf 1062977062656868447) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 3228003) (lf 655416) (lf 9731956871)) (node (lf 133603213598867) (lf 131951059927056) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 990866690986729480) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528440393785) (lf 8117459179931387346952) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14496743560) (lf 981874338628845584) (lf 1098989367538040888) (lf 14496743560)) (node (lf 532543) (lf 7084333443002902364200) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 115455096930340) (lf 1597603) (lf 1597603)) (node (lf 17249050845) (lf 9002893890470824935436) (lf 17249050845) (lf 17249050845))) (node (node (lf 2214830097) (lf 12215148598) (lf 2214830097) (lf 2214830097)) (node (lf 15906611397) (lf 11677630510) (lf 15906611397) (lf 15906611397)) (node (lf 16040960235) (lf 1004413779524010034) (lf 16040960235) (lf 16040960235)) (node (lf 3293449) (lf 801731996492808228) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 655396) (lf 1335429)) (node (lf 417827) (lf 1080966176089964602) (lf 417827) (lf 417827)) (node (lf 1071978770998051014) (lf 136351656640566) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314407980) (lf 972885278027612228) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033517067) (lf 3293511) (lf 9002893904764476096550) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 1080987066810892384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061571270) (lf 1080977167783460942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 891787497707831304) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 3277173) (lf 127556637229126) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 756690504942682140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 105012756348940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956185305) (lf 9395535884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 9002956971651933814852) (lf 8043618171440365453450)) (node (lf 1630403) (lf 136350717116456) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 122606955462698) (lf 1892455) (lf 1892455)) (node (lf 2105567) (lf 134148203511828) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 127550328602660) (lf 4630585349)) (node (lf 100617059377319) (lf 13826023502) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222141603906) (lf 1008908577555513402) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484269) (lf 972888576562495562) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887580933094851559428) (lf 3162451) (lf 801734195918815274) (lf 9887580933094851559428)) (node (lf 1433647) (lf 7084306408210998558736) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 1135039055815114836) (lf 16711885015) (lf 16711885015)) (node (lf 13724936103172250566740) (lf 990866690986508296) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013756563) (lf 3359103) (lf 127557442535506) (lf 12013756563)) (node (lf 12550824107) (lf 117658213859356) (lf 12550824107) (lf 12550824107)) (node (lf 141302345474265) (lf 107758515421204) (lf 141302345474265) (lf 141302345474265)) (node (lf 16980598971) (lf 7231889365801174908940) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 819749701120606252) (lf 8707836095766389784658) (lf 270363)) (node (lf 127008023109831) (lf 819749695819005996) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 13288333382) (lf 1908841) (lf 1908841)) (node (lf 8658067521) (lf 16375513108) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 1062964968028782628) (lf 2617434119)) (node (lf 31338833174537) (lf 113260637093966) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045651) (lf 8265123235300205346880) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040911023) (lf 1099000918718709842) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 3277149) (lf 11945836594) (lf 11610988677)) (node (lf 32439284424723) (lf 100065222246416) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410684874907) (lf 74773166194696) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798647) (lf 107761266884616) (lf 7986798647) (lf 7986798647))) (node (node (lf 1499287) (lf 756694357259911184) (lf 7748515314347014651954) (lf 1499287)) (node (lf 16980074653) (lf 8265123215508996046876) (lf 16980074653) (lf 16980074653)) (node (lf 1990885) (lf 134155384815636) (lf 1990885) (lf 1990885)) (node (lf 14020102025498824900700) (lf 127552744914956) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1826977) (lf 878301994572759086) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 1008900880974118956) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 14967079004) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 9482761497348356702400) (lf 972892974139195412) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 97867675353126) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 123156241842260) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753663541480) (lf 6272523563778688778248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 3228009) (lf 15570108472) (lf 13892706443)) (node (lf 1499191) (lf 9298086833846011674640) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 1062924286098661384) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528306077785) (lf 8707773004689676255240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1946378251) (lf 1134996725959720976) (lf 990907372917112888) (lf 1946378251)) (node (lf 1581247) (lf 7084369471799921393704) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 127550328922148) (lf 7852597349) (lf 7852597349)) (node (lf 16980484317) (lf 1062926485121794060) (lf 16980484317) (lf 16980484317))) (node (node (lf 6509830161) (lf 100066497560630) (lf 6509830161) (lf 6509830161)) (node (lf 129757137682628) (lf 131953073193006) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040943819) (lf 1062947375842844722) (lf 16040943819) (lf 16040943819)) (node (lf 3244301) (lf 11408850980) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 15570108452) (lf 1335431)) (node (lf 10773096719422698307588) (lf 12886237248) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8781650092016033906830) (lf 1008906378532257846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 1062957271447494724) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624254603) (lf 3244363) (lf 97867943788586) (lf 13624254603)) (node (lf 24741897609229) (lf 1135030262339436640) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 9298239990318203011150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 990866690986377224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 3424633) (lf 120959835799626) (lf 87970662170764)) (node (lf 66524816023593) (lf 8264916049926136627228) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 1121531563521933528) (lf 891789696731217932) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888187405) (lf 1080971123422527516) (lf 9003002007648207601732) (lf 18143888187405)) (node (lf 1459221260487139394) (lf 1008898681950863400) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986798631) (lf 1004418177033715754) (lf 7986798631) (lf 7986798631)) (node (lf 2056415) (lf 1098969576328445972) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 972885277557686308) (lf 2483200005)) (node (lf 127005875314855) (lf 14362894422) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 117660629778496) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605188) (lf 3408215) (lf 1062942977796014122) (lf 9887652997286160605188)) (node (lf 11142328850567594852366) (lf 9150341744470226436112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 9298140915524447191126) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028069) (lf 91268592222216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190509587) (lf 3506559) (lf 127557845188696) (lf 46731190509587)) (node (lf 16845856939) (lf 136349911810076) (lf 16845856939) (lf 16845856939)) (node (lf 9445746397716005191840) (lf 12818448404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16846250171) (lf 8560054939110678544396) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 11544059948) (lf 9003056058540317540434) (lf 221207)) (node (lf 963883583311200390) (lf 8855301941074556616748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196226605860044900) (lf 14966931530) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8657969249) (lf 120952453529620) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 1098999263142838308) (lf 10134560903)) (node (lf 57728185999397) (lf 981897979403911246) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135158293) (lf 119860592590926) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926084186217) (lf 1062968266563772504) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973579) (lf 3375457) (lf 118759201898546) (lf 1140973579)) (node (lf 11289920815357025861650) (lf 105562780467216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 9127583752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130775) (lf 115457848393736) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 864780748316999696) (lf 972885277557686328) (lf 12282159239)) (node (lf 12953428125) (lf 6715389554328785485864) (lf 12953428125) (lf 12953428125)) (node (lf 1990887) (lf 778276) (lf 1990887) (lf 1990887)) (node (lf 139105067180253) (lf 891789696731381772) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826971) (lf 107214061338670) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 9298167914032467279916) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 15839256684) (lf 1925227) (lf 1925227)) (node (lf 3227907) (lf 1098993765584617492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188972292932182020) (lf 3522881) (lf 111061815083046) (lf 1188972292932182020)) (node (lf 58827831894059) (lf 131954482479188) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426780905495) (lf 123159932829786) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255348851) (lf 7305541231908302716936) (lf 8255348851) (lf 8255348851))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 111063828348996) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 1080943082922999824) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861148) (lf 860280996711710732) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943320) (lf 8707809033486695284744) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107127827) (lf 878297595318222876) (lf 1062970465587003448) (lf 6107127827)) (node (lf 1581121) (lf 8855256902879259574312) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 765703202493775910) (lf 7315693637) (lf 7315693637)) (node (lf 1056879) (lf 8707854071681992327180) (lf 1056879) (lf 1056879))) (node (node (lf 12953329821) (lf 1008906383028650038) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 1135002771931168814) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 122609640030264) (lf 15772246187) (lf 15772246187)) (node (lf 3375377) (lf 909820588183601188) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p37478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187630e86270ae10b263d682c903d54c4603685b307894c3e10e87370e620bc28c7c0f901ea00b21d2c38d074942562b0802104913f5e1bd86e102ae0c4a7e3c51b0f8614c27cdcf9b08a211ac2338fc49f373e6c22f845b1f8d3e6e7eb8473231d11261cd84489f333e647cd847321293e6622f845b1f314c3627a92e4a6170df40789208a61307c4983c179034d464622f9190a32711cc22f9192a60b064c07681eaa6071eec28f92ff086623344678939125e237c45f92ab03721212980c5890bb120864408820a5cb07e497252ff83061cbc21984c6a5fb080c0b45041a4f206927c9cf93207a3e2c22c90408a6b146c29a43ab808e0eaa97dc5270a4612ea97cc5a90bb14bde32586490ae14bd61bd8157061d4bce28d87bb25561bfc978c8e3123f248448f52ef8a3607cc27a8530a5db16a42ea519f9fce467c22e91bca5d71e4c3cd8778a1370e34020814725620e92224c69d0891425e29391d925b21b9c24e4f9f9f3e426c22e9096a5d3355c72b845d1c454b9e8868fb708ba44ea224c13b08914b9628d87c30a6249c41c352e3873217fc2b852e18ac2008412552df839e07640b4484590e6211296ec1d703ca05a296dd2d525b3018412552d78a4a149c22252d58b6216b43d642dd842e0b72969c1fb02d13e4e9698f8f08aa3e4a969c46f08ba4152934c7c724d14b461cd84488fdf23743f752cf82ae0c52966c3970b4e0f0288dd11b224a101489851fd843216a4123484da3fa2132965c0e305811a162cf86850606154411a87e911e54b262ff80a905310b461be82d0a58f15e42e152c5859a4b0e32b86530ae112be23b84ae87430e341d052c1842a023c14143898faa0e2295fced502123d1a95ec79b0f221c8295dc7b30ea14ae60ac849aa3db0e442f691ed042a025c14143a78afe0e9a445c8dd11154ade0e781d902e14ad6096803f08be4884959d219028d204e46e8812a563223440ac87310294abe100879f0f2214442a04f059e0a11c422c8f009e0b3bf422f8f04a55b15742af8742a3b316cc8ec52ab895214c2954c7d50a814a9e31f837501c60afa952c92d125e242a951c0f1023d4a8631f860d0ccd4a7e3db8384a53b146c3df84270a654a6e1c6857f07454a660479248a52f16042f38215011e48b414091fb10554a56091880aa34b4a0c3e287ac8a871f542a14857812e0a02091c92710ad047609181d30239150e291820d0a8505ce0b985850b0246920b9d0450afa411a0b7c16f03a205ca949c13b08994a4601b83a300f24a3e3f68884a3870dbc8e15275806e0e8a937c36f0f7e49bc93a928d90ea4a2e49c884ca513238440cc92f10314a1e0ac8170a50b47f445352838e661cc42b85281a02e42041298edc8493086412451d98432476293fc3770f9e0e2293ec25320a149ee1bb8388a4f3070408852778c7e19a293ac63f04560b0220dc52901fa106a939c51b03f2470c299927190fa239e47488e6a4df0dcc18c91c2a4db1cbc0c18332a4d70de439f92698c921eb2933c52506f21d043d65265841a0e22921c55124861862931c47302560522930c57b0449497e2d0805b07694976129925b844601ec92cc82d0fdb24a43f652578c9e19d2391c7370f591c7e39187930e3d49563e38778a4a723fc41752518c22153c35a524f84220984112524d84c2088a925c74b0c31492601881090171491e3ed8882a48b1544921c8fb124e23b2920c74b08e21ad2916c211007648b291fc2a5247b198491dc5e50c2948e62f382a30c2948de102816c902307ec0b647e191121f844088148a46b0cf40f552338c3248c644388ff923a23fa914c1af0232036a420d229108148be3f089170d6948b61528226a4571bac0b183129137226c914c9271105489e2c1804108e60e9a912c66d0cd61eb2911c45f025a0522910c585044d487e3758163093548760f981cd0a62208c49c88dea437052490cc831242f241c4085215817a484e44d89270fe5484638587110f59483e0d080bea41b193433a520b83a6074416887a30629482632782d0a40f1cd426f4679813a036a30dc5230a85185e38787170f59151e30d85470c2d19ce33987950cf120f62f28618820f041c41e441b8cb2106a902c37d059d47ce2948659083d001e003800323e5480e0ab8168a40314a420d483d80663eaa3f4c7e91079225e46e8896a3ff1e3c334893723fb24e4484488f924e226a3edc7db111d3ffe2f385e51ffd47ee49388409123224444e51ef8bce47ba8fcc15903d5219e3f48866a183179c2f290c0917b1f8445e51f7800e00042cc83b291eb170c3eec7dd11e922463ee8890a3eb1bdc7ad51f38bca0f428f8c89f123a22ea8f7c8fb0c3147b61e891eb8fca210a451c89b124e23ea41cc92910710b2e1be82ca8fcb1f944514837924e20da8f4c3950755479e08a91e591ca20164878804a3c705740b0802ca3c3057c0ad802ca3bf05540a9802ca3bb038c08951db8cea162433b51d980da092a8ebc52507ae106a0e4c1c903821ca419a875323ab21a449c892a870f0dbc1c351d3816604328e8cf31054a42ca8e7cf1720420a8c7fb51cd854a3d6a8e5c7970f2a0e5c1cc841e8447084411151c98f321e5c8e3c06500d207aa8e2c38d08d20e82783d1c5238e00c401a8f06a38f4714747803b1ce547160198039007e39d28e1c1f90709) (ReplayFast.packedGroup 6 0x16a412453a5a7020e1a289c2010a2615029d1c50f0a814cde1009336a6a31934079867723b64d4420e53a1831613829cfc63d0815462622f9188a73b05ec278939b8e4e13229ccc3d709c14e5e2c082a5245a4e569298618a6f707cc9bd539383f606d29c8c3d708354e3e394924b0c7e09dc9b1c909251621a49b182be83931ca43a981c912564a2c15f538d922219a29c5c3d7271306543a084e0a70f07c49c2c7c1070d4e0e079811ea703201c43e537f81e24812155c3870556212c43d537d8f860e1a9bdd29d26f34a240d4537782f606a29bac0f126b14dce3e1838724e214ca9b8c0e508154dbe2c585d8a6db2434334536b82f206a298bd3170d6d4da63bd8386922721fc4895367841615029b2d35b0a694d8e0e08334a6c34ccc045535f82f61c9c21984c6a6bb14cc9adc8e712214d663279204a6af196490253558c8e0b029a9c58d26a3169c2ec4f9b9f364b9a9a7c11326074c0c334534d900a20729a5c8bd11114d2639384c6a68f4a943a953458a624d0e3a99341922e238299fd29d267b4794089533b84b6407a1c4c37707114ce606781b4a66f14442a04845908a20a299ac8ef11bd07fe0ff927aa667017402f81eaa6631f8c413532f840a49ea8f3c42723ce4a7298dc1cd11e14c1608886672607202448952ff8c9a1072979c58326354b6e326866ea59f039408952cba022160c81152c58f6a13dc29852b588b63e9a955c63124ad4aa6020931aa5432434333529f8c9e0b3294cc87111d54a5e3a8857d0ea50b261be82c8a43b146c90e42cf84320b3a948c6cf260549d625492f2a4e70dec967468584261a12934c37d2589499610c92daa4c70e34948525d806a497284bc219212d49863dd92aaa4971ecc950520f8072483a920c57d248148a62be924aa4430dbc93951d383de474a905c525260947b628e92fea38b1ccc9344941812e47b249fc375259524f629192a892770dbc94f493984224ad21d3c38d074d24be1529296925b0e3493a48578bda215a494c2a32531249e3e9867492430754905491d8fa24992487c03f244123a6108926091bb011491442db8082498a10bc21705b5087e108821e857f0dd415f4283842a0a0a142c21505090a0610a828087ab0e441ea48d183ea4772299c51b0a650ebe1c783ae876b0e3c1da430986e60c2211ac213046908ce109823285830dd416042bb86ea0aea1e8c39107a10c2e1b9830a86630dc419842bd86ea0af2112c211044908861088220844f084411342df842e0b7a1c2c36f07090e0e1b7838287030dbc1c043a3871a0e8a440c04123890e7e1c6839e88730e4c21c43b1871e0ec21d9c38f076510de1c98436887b0e4c21e44c98a3a1322205c521081521fe440887e90e3220443848619102218242ac88110a920264408808839b23a40e6481f91d2207a454c8e9115121ce47488d0900f23a4403400f90e6003a41ac87310691ff643987fc8fe321cc3f8485d90e621723f1c8dd0fc5236646e88d88ff723743fd490d921e2432428c90f10a1212e487884a918324844604917925e24b2467c92f119d21ae497886a909324bc42448ef927223ba3f3c9390fcd233649c88cc914f24e44534869927221a2483c907122d235e48388d69197241c4654865920e2192458c91d1161227e48e889e8fef24743fb48c79252231a457c929115d218e494886291db249c47647d9924e1f6245bc927116d1e3e49e878e926f25043c748f392761e3a478c93f0f1d23be49b878e8aa323bc2a848ed91da1542414c8f30aa1209e4788550839b20a40e64823904e07323f3c8230399003e3f3800e8fc71f8c00747df8fbe003a3ecc7d9001d0cbe1b8832e86670dc4199433586e20cd2265c51d0995131e28e84c68903147c24044858a3e1212241c51f0905121e28f8486881b148420643cf87220f3a1e9c39107a50f361c883cc88770e4c21d45318a3614c2297c51b0a5d3f1e0fc8fc687570e541d552078a4a481a1c4c20d07114b6610c92d8a573149c95c52e384364b8a94ec1f72539470e3e191c2a65b082495152938d3a4a4a913c38d244d48b62c0922ca4db0dc4936525f871e497a904c37d24110b361be82cc85a70df4169441f8a52107a149c21b05250a5e10d8296852b086c14a44db8a4a136a1f0c39907c110662948418882f14a420b441d8a521072188c37b06210c561bd8314862f0dec18b4445873611121a1c3790685092e10c824a848f0864123424d8432093214cc21b053111361cd844c888f0e6c2234245843209121e1c3970785127e293849e893b149c24e449b8a4e126a187c37b061d0c4e1bd831285e30874178429b84360a6a1e2c39707890f061cb83c0877b0e5c1de43bf872e0efa225c39b0895125e29384968933149c24c453f8a4614fa988c64d23ad138e29284e289bf149426f44dd8a4a1372270c52509c114f6291853c8a77148c29d45418a461502970c39726214b5e1cd92d6a593086c964456f8ade4b8290fc527243d48ae1bd922aa657193c33b53298242019412442cf848a092c2d682cea64f408c3a5901c904b20940e6532580820e92991c14925634ac41d25321a3be05b241fc921107d230e47488c290bf248442f531f8c9e19c298ec20302414c6e3599319874a4c5e44589189f3f04ac84d4f999f323e7a98ac81312314c4e2d885a90e35)) (q (ReplayFast.packedGroup 6 0xa4aa93c147243223a2a92c59900a60ed2a91c03f028e486411252c78b324b1aa90c4892a3f169c1e1551d844e1acc4838830aa37164c1d555198d061acaa8bc58d075554561bd837d2a27018412255118c7e199aa87c3710e5223baa86c7c1278707d49e1550baa165434630842515d95436213842115c9542e5778c630846321a9edc043073e4f6c11155098abe0f0422155078436086416644438886127aa82c7d3265d540e3e585d10ce11a5e34d8696aa031ca43a954ff85d604f434882f4a88b00b48c79444a9fb00fc10f54fb83de06a2a7cc7d126cd53de90282d1051608ec2b854f5841653ce3e8861aa9e3202c0a354ef83b2138aa09c0eb282553b63c987a30ce153ae01a825d0b0a53a603e94e7a4b20892a72c1950e82137a9a0c7b52681538e3e6871ca9c303b4077802ca9bf061c0c294dd810a020401654db840e4e8e3e493a2a9b34e041c254d782f21ca4199493d841a24f2a6ac7b509d214caa14c1f7084650a2a68c6d902a20c22a67c20924fd52a613b93fea65b0824078932d2951532627b81a8a98f097480f532da65a086c04e94c7041203c4a64927b0f260d641a282990aba159ca6794d100225312a69c58707495346901824aa99f011403091e125b1533687c902104be452aa65ced521ee098480751e1a3c200b41718312a9930d141ac93e2a98f0824996809d06b20d1414c80890ace086c06694c5a3be05a2a4dcc8929363232a61c421167953060f9817b09d64de69bc8530a83f07cca0f54bf9eae0a9480f54bd9e8e0a9480754bb8d5649d2a5cd01b22820a947a954b78c1a1d5aa5ac163093d52ce39393a8a963408c8e6914ea95f1b3c38154ad827204d40f554ab841249eaa54d205294f1e5493d54a58412528e3e9927aa9431c9c27692baa93f0de40c481eaa93b2bc4646842518c9526e2108c64a933033c08e537d83f221d49be54978cb203f420e549395e2524c6465495853e35729dac2772769524e2138c88a9230cd4a458386a91f09dc397818326fa523619a948b90d621daa44c09d109550e6a1c83a2909717d414b48478c7e09dc154884710964a2c43d82bf03764e12a43d28d057d521614b80a1013a047aa41c1f926f94eb639793aca90309dc154884710964a2c43d82bf0efe0e1aa3fcc8915e2108c632547d83ea4a9c3e0928b10ea0e12a3dc0b31e2d51263979448a83f05e439784eb066a512c0d445dd91de507a2edc5db0aa6177293cc1ef100e207c93c5479a3ca0442411c823022151de02280daa8eb014411a54658cb25192a39c2cb03c20c5aa38c5fd053151be3938752a8db512c0d3546b82c61272a34c15909394d0629893410ea121864308936839309dc0e453a98f6a4ea2a33d18f05a1519607e82d0a89309dc95394490669518e13b92a6a8c3106c9649356a64305bc0439320a8ab0f5ca2a545f8f6607bc306945d81664c12a2dc1510db24c6aa2cc18f03d5515e0388112a8ab1e443ca945389c251460ed9200a89f49eca20c7930f2a5102a26d3b70351512e40f886ea89321ac42753b982f21ca49dc81a8a543183421387b5253a4d0c47287852541511e2bc83a2a88b0a24902544383b61382a1fc237059a0b2c3d1943e8fcb103420585990fca0f4aa20c23705a250fe0f08314a87b16cc03683c2a87705f41994287850e4d5e07e9356a873170ca1bc7dd110950d610093fca867076c09053998e6a4e62317c62f0ce950c60ab816ca6e707e49b9542f81da047aa16c387035250ae40f887ca85303940885427a7b60e92289c7c90a254aae3e892aaa84b1f1c3179256a84719349f95421830a061c0164823900a208aa0fc9090ccd503e31f80e31156229c40488551212503aa0ec63f01c6237c472928b100a2434a07d2a7281e0442a0dc61928331ff448254178f6e4f0aa0ac6e30f59504e323840a8d2f1a5c3d654118c8e0afaa07c2a30ccd50362e188278fba20b23f2c7e5104d502e01e80bca813038c31f9304a80f1edc1c3464583de1914a01540581c60442a01c4f70f6a14ca93bc8e5121a201446f928b01c618fc93b893f04b6044aa00c275254d4ffe0bc872906694ff63e88540a7f717d414a53f98b2647a28fcc52723f14fde3e89336a7eb1edc9f853f38fa619da9f8c3870ea64fbe48b8876a7db09dc19a5287896a4a1a3fac0bd0b861f743fa53eb83164e629b2d3650ccd4d0e3df934325394fa61e3840aa7cf02cc9eb53bf8f824efa9f2c7c90a1e4d9a9f1c2cb05a2194c14c53e18b0e010c9efc39f27bb08949edc83511194f668f28534a7af038c13b8111254e4f5694587fea7a70224101811b27a307840b453cfa3c20c529e6c0eb08194f2e27b80caa6f71d0427140cb83e6109c059929d26f623940e088050221030606580c100591b5e31886728c8b1ca40bc837109ee1ed40f9851b11be23844348819122e0cd419981a703521d4c3a89297011e179c341812b0c2a23ec8fd812311da0a0416e86d70c8a23ba08dc0890406046a9e4c42726e54f1e0ab8312a6e318f49b853c581c64f0e1c3938102210bbe39d818d05de0d0a9e0c63f277f4e1c4898666a77b206441253bb87c20fea9dcc753276f208449a4f3b854a3cea9dac1830e5e0cd29d9c25302194ec60d4934d02214ebe06e81eaa75b060c26453ab80c209229d4d3430a6549e693c81a8a74f) (q (ReplayFast.packedGroup 6 0x10ca694217842e36ba117c5850d06089416e81231055085e6ae8cff042e340a116d4070fce21d210bcda9045a161c02187a1045e085c13d846f08da11542308d4d1aaa350c6a4858b0d221c5436387450ee634cc6a882510542179c1c6d395044909ee116822f042e1e841bc837b06ee34ac22e846908e609ec7358e631c9a39642c586910e2a1b1c1b383690ee6380473382f905422ec45d98b1b17720cac0f887bd285909ee234845d1bb2371cac98dcc842f34ac095846f08e6085c0d98dd2842f1e8412a85870086089441788ff1056048c1bc837b06ee085c1b687451bc61dd43b98e011cce0be415085e70c262ec45d98b1b0cbe0cac13cc1f12859085e2db87ab0f320acc3388dad0f4208a41bd837705f209ac10b8b7716222dfc19581f10f8250b2116c22d045f36341569538845b36a4695822d180a378a116c12b0b0e010c1c687a104260de41be8683284e243c112829d17c608b4117822b17ce09e413d9330903706a4383891f103530166028d310b0e010c9ef87a117c60be46994c058b0e010c3d0837906ee55ac67a812b1bd22f8c17c8e030ee638825f1c37906f60df46028be304ee2eda6f4c2b31bbd33d62c380430f4233d46f454e9826253a2ab9c5870086089aab5c2a12aaf161caa6c0432aad53a6345843aa82f161c02183a2a7bf0a74aab51f78bce1862492c87f1249391e3de8e458e06249443f83849c631ef41c24e2186da06649914e0f8aaa382e2b286c69c0f07d4a0b4d9b8b4e55526ccc54d05b933fe67f8d5c9b031f644054d3f808211cc0968d17828e485c444922699ff33fc2c3858505e6388268ac5e70c2934461d292310c293436028825329d133fe6958dad1b5e550467f8d0988ba371a67fc7a1008633d612893de99d31be43594ce5854a088a670c091097e0f4a66ec22119b7494c30a4cd380a656b23d0cd5d2b3615ec6698ce10f42336c02483e707e256a46728223105e20b447f87dd19d233747188e45107a1d2c9fc8e4699d33384ad58cdb9b02558c6728cdb1b693396acd8d5d1b02093c1308ce499b7566c66d87a119a635742bd8223105a1f746e18cdd8b3219842e04cdb9bbe340c67083e507de1e846698d5d2b3615ec6c08cdb2a2a093c111882b1066223c3fd8cdd1b1a54bc69f808f1b02558c6da8d0d1b7533766c082af2b15336e3d08cd31aba566c2bd837906fa3374130956b044620cc3fd95770172336c046958e99b71e846698d5d2b3615ec6c0956319fe366466d8d9b00a60984084925a8f4333841ce8d5d1b0233d43d08d0899c333846748d0319eb360414e958b1aba0a7c6c64ce999a63574acd857b044e334c6ae959b0af620cc44583a31b5d33866708dae99c7561c4194ce199c2334c6714ce5aa2a3372671cd5d2b3615ecaa68d5d2b3615ec1134ce199a636046d78ce12a2a093c6ae959b0af655cc1d14ce199a636bc6c0829d2b163574acd857b2ac60e8c441888f19c2338c66d82a119ea0fb46728ce9012e34362f6840507a13386446883519a63574acd826111d1334e6ae80430076334c6848ce11b5d34266c0829d2b16357467f82a12b4533866ae80431b021e861f983e70f42568a669cd5d006a00ec021959b0af636046698d0d113220d4110824f04be545468483f319c134366c0959b1aba00d4aba803b00860004ab18d111c0e34341f68e0b2b5a383a688cd812b36357401a957500760004ab183f307ca344468b95ad1a29334e6c08d5d008600bc1bd837d19a60184126855323d236ba669cd5d006a00ec021959b1b02558c6708cd319c633d41f38ce923ee3392ad6c405076547de2028007112247da47bc89f11ed56ae1f98ddeab533604ab18db4ab4f02f4a0c883cab4b22441e8484390861feca97559bab363762ad1cd81053a562c6d78ddf1b1a0fcc14f8d02ab431a44968559f8b1647a2acec12d028d566e1bd8d8106fa47f41339588ab331fbc03e53dda7ba0e8aacbc5650535565638a85d2ab270bd4aa2c58b0eea5512ac8c6ed0ba5563e2fa829aab1b5534111484190820e8aac5c37906f60df4aafc2952abe0a4aac4c1e303aa05a2ac3c7ef2af15616a88884d127d308e18c8c22ab07163c3b886c6ab031334222557f88e63e7aabdc0432af60892abec03f04ba53a2abdc82d0fba4b1aabcc05300f955de04780b8aaeb558c1bd837d0b2e1664126806119c51e863d083790f560dec1be829d2aea1574300824d00360a4aabac37906fa0a7415082951b1955ce446883511d155c62ff80a9053555be01a88e8aadb17b41e84d3f9c8a068469f556b8212370aab4c57b281a23a2ab3c5850449496692c807caacb148407581ccaa4f04aca93556386f60df4ab0c5b300da0932aafc55d00360932aaec581044e494c41e555b905620cc417888f0ff623fc1e880b9084a1852aa7c5870086553aaacd42b034d55260489548aaaf509c11343af8b320ebaaaac4892aa7018c1e15551812e17b41e9554f844e5536419954b91160e8aaa4c8332a8f1fec05e46af9062241c35755458e2a550e34886c6aa830de41bd953f82761a74178553daa5a02e2a9dc855126d54e61bc837d2a5154de1bc837d27f554d6341812b2a6a0c6ca9855338d0604aca99953585ba216c4098146aa670c74a98c147262a1acaa97c08f017954b63fb882eaa5716348f45529813a) (ReplayFast.packedGroup 6 0x1ab2afbc03d074538863d88e20980b00c460254b389d252ca9edc58727b5561631f9584aaf715e4abd55f5a97e452aa5bc7b3296d53260f994c8a7831f049e053c583ea4f12948c4a725214996a8a9264ab93168cae454c183e653029eec1f727b937f62758dfc99cb00ec67255f3807e0892391c3790e4535461088d50abe300f41d2523d8aea48f2ab2c3752ac957be1028168a79307dc9e4535f89de4d7a930c51b24c1577e13395deab73057cadc524d806a4932221c6e3088557b60f89406a80707cca0153998a124e62943c207250d4fae28593ea90af085442b491d86ee2472487c211121d52261589488abd703cc97f55e9839e076c08f55e783120d0aaf2c579125955362c3846f2a99578e2c183a4abc30f6c07b8418995b15e40218caca8d71baca3555df8b161c5497c55dd8b4616943d6534389ee4d0a710c4a91c4150d62839434abb7027404c9204abb331fc575842318bd575e0c584deabab080429e55d38f461e7434f92f6aba30f841fb55cf80d60efaae6c1d903a206d2a84c01d02ba5422ae5c5f707c157262f785890ae1571e2d583c0ab77019c0f555b9847a0c52a63c263298d56be8948ee102123d4aaa5c12b1b15549e29480f303d5530627585309987146c28f8cc2a8f319442b854598a060f5ca16d4550a82073c0e984e10f3a48029eec0e3084e51e494e53d983e61f0ca1652218f864882974c60d0f66199a206c0e5084a18f420652d7841a1f5429f52938d261b1a927c09d053148fe3ca879d0ef1482e101920b29ba486e29294589cdb1f3c9974e618416047a727c63d272937f60bd8dfc9c7f07cc0d34e1983ee108ca6a4dfd83e606a26fdc8eb10fe470a6d3ce3f2aea369a6f9c68305b9372e096812b1be5362e01f921b0449197e32f8d67ab5e36ca32fc65f1a933b4c6e5465f8af234bc6758041025a197c1d24d1b8f76530257fcc97195e108c57f4cf9897e35246704ceb9a363b4c67c803f0af633ac22e8dff04be4f72675cd1b1da633e401f857b19d6148c2938e1508a638646fe825f044a359c41687dd0af615142e14d1b99d636cc67c803f0af633ac6c185230a4e1494239846925d2362c730839b2526111c96b8dfb024a00742af867b1a360b7417b824b049e55ec6b3c6ed0975346eaa5885a99f333ac67c8d6708e635f267cccf91da635c267ccceb08ba359a675cceb0aae164c96b8cf91afa117c6b84cf99b0633ac2ab92d70b26393c2c883f107c633e422f8d1a99d70eac6754d1b9c7e349473882a52b7533e62bd8d1b1c6a390472a84052b7248fa675cd830a4e149473683f127b2493c675845f2b5e33e2927cf07249e35c422f95af1af9493e2bd82612af21fb4416924e9cdb549cad78e4fab8e39b422f8e4eab8f11c422c8e56aa4f149c29293d9a7b2111a970c0332af1360e29385291b724b846c14e2fa43234a26c3c12d08a6051a6c2c45f0d653566902824c9a5300fc0a3454583ca075c0b6854525b932b612f82248a8b361ca4385992b2638a46948d851ab204b42a285b7028e485c44495270f2e1e94a8d8cac9b0b16642cd845d08be3614a8d8e2e9b0f34a46c38d59807e3562a93c3a51b09361e69481e50f4a0c4c2cc859b0b2e1e5c2db92dd2b26361c6f692d9049e3564a9392fb0e363b4ca8d8e2908ba3612ab7c2612add356629385291ab157161f98d66ab87027414b55c180864f728f3c1f723cd56fe41089368d5b1d2c356525d80a24972a06d40d044556f620295aaab7715d47248e2f247a1014adcc8fb111e2ec26b5d5931ad556de0cc87450a2d49362bd924cab6b17d414c4d598b3616646ac92e11ad534ee0fc87c3070a49c47e34d298a4e14a42cd85991a524b8469d559b8a4e1494acd53d9802a47a2704c42301ca07dc9ec81129b0b149c294859b0b3236149708e089c5f149c2948d8b25c238baad9c59123d156c62fa86388fef1fdc05b55af8b260eac96e55ad8af600ec11348e984be23a23f0c7e1074156ae02d85a1076556a63ef95a3913e2ec202ac0550fb1485690a83d2ab37111c96b80150aae47a2ac9c5270a52398aac7d22f1111561e0958146aaef10846544cad8e364bea3fcc0bd0ff2485c0a54b538a4614945a98cad09d632caabac5250a5255ae05485ff07c1556e3ba8516aa73485c44483a0a98704b468bc0411a2d52d600d80daa90f149c2928e66a62b051c98a86b4a86f0c4c18a82e5284f08fc2b848819102197e32f888ca82303aca0848c7918e22129f8c0eb0c8e521a9f7c7c10c7a07d421293dfa6620e129cac7bf084e4a749b6d35b0cd1046e068811aa6634db443d52c1a7de1d4294ac7f12af1341e2938525024a04b40958d1b1a0e1a7422648f9aa9623e2769c69125ad39ae68d8d071ccf0e6c9494e6380c60efa5a5c4e9169539663db872727e134462bf8d109c9b08641354e218a3613cc355926125e21c0a701d4c3166538063e587208e471f1c3914de982561a0c0a3929505bd1706a1b85c09aab52b4968423380b608ca6a8c2a5121d353614f8ed29a93153c21d4d43a45a02442f2955a99eb17d467a4d33866e4b22698d21b245933fe41a922c99eb0cdc14c4cd38dee12aa602c109017d2f9e15a834d05352f8e04880b8976302442f283d096ff16646694b778bce0a8c9604b1b8b32170a32fc815028d184e37594b484f7)))) (q (q (ReplayFast.packedGroup 6 0x2e342548b92aeb739dc1508e74a1a70a7c8694d4d9d16353475d575980a201dababc0512ea55d5616296caae4b1e543d19724aea7160403bc03500ed05c68ef817080ff24b401b807eae0f0874b83541ba142506c7a35703ae065d2aba8c04108e64bcaba7c69d2e053a5601f8e94ae9b1604112574b8eea0bd2a0dc5e70546023ca0d80b8ae9315fc0b94ec79d8e0a847555747a02e0a947a757458d8a1652ba1d01f21620a848a55741a1460a8480850a5a0260a8485254858bf25212b9fc86927694cc63e09331270d3056646831b18295cf60f896ecade71954b69809f02b25bcab4cd69902d121b6436885128211c163de870507095cee13b94109fb31e8c2d581612dc13f267ec845b1f915cbe621972f18895ce6078931cae6f13ac52057358f820e12b99d1052b1a406ab98c7c10ccd4ad695a8faca27f43cc89f86f922855cbe2108c3aa6cb1efc9b2572d83f25cae3e1853524e2520ab94c7950f465c9e360871aae4b1b0438e572387ae1062b90c7c10cca5c7e4899384a86f5a4ca1b5427ad26058cb1f9681284d5c763678480ae3703441fd53b78e5205e49db57198e4e05ec27884c6a76f4edc3a956f7adee0bc294cd40325324ffab8bc08704e55bd63d587a90bf20a6cb7a80a103d54e4e0c59392ae2b1aac25484f326815c4e2118c3a8e0b249438257118c625b72b87c05b04695aeeb5d93feae1b141c9d0570b83f214d2b84c9170e995c1eb7b802cae0b09cc135808304995c0e09d844aacaf0d34b2b56ed8da20c6cb76558d8b0e5632b80c1cf0a815bfe3dc8c4eadfb179c66e56fb85ca1a7ab7cc13b0c255bde3d587a902665912b7ac0a52dcd5bce1e184188cb7158c2b4865aad2f0e5cb4b56f18b560f12b4bc3992d2e5bbe079841898b31eec3de8c58addb1ef4b1156eb80a6496e01a925aadd356e48f056e78bf20a6ab72c4eb09ea31aa62bc4ef18ad5b8e2c59688adc316ac1de56d58aa65b52b4fc1d12d3d5b7e15a835305355b7610d82b4adb71ef43e08c8cadb330fc62384a518792fc62538bf0adaf034408e56d58aaa196ab05c57f2c155a5e2b09696ad8f1eac3ce87a90f2a5b1ab69c7ab0f525b4604d809903d55b3e02480daa7c71eac3d482c5058e4f8a91ac7ab0f525ad4b379234ad9b019c1e056cb8bf20a5ab64c0a503d55b1e96a824cad8b0224b61c20327a24c72a19c1cf28655b060ed8342ad7f086c10e8a2b2c4a281ab5ed69313d55a760e8969cad774754a8056b9829a0c5ab5bc1d106254a2627b928929915ad62fc8294a8e7086c10c821d28e55ace3d181632d66184c1cb92c30432087418b56b38ca6195c3d1839b289e4b0c10c8316ad6312e4a7a56af938226fc2b856ad8b46175ab55c01f07815aa61f98672ad335a640b756a7843209a2b43c1f7084614d249dc1f112762494b4356a587ea19cab51d5c7093d5a860e8849a82bf0c4c188815f04915a7e0f08120ad3b078408f569b8c5a1de2b4cc15909755a5e2b3865aad2b17bc31c56938432087418856918bf2570ab47d50f0e525a364958750ad17147c9af8727119e23caa36c4f929ae05e4a3656898b46174aa3cc65528f15a1e3d886ab0e053f767ee844f1f994a1eb0d9603250d59fe3ca87a32cfd058624d849702c20f02b42c39b072e125aa27c21d07361a742b84921a89e08dc4905683979610845e149d393a2274c2b849cd939627342b8568185ca0c4ab3fc6bb0e3559f617293c68efb1cbc0c184c68e13086c10c96068e0b1c243be8704acf7062c2255679831606d2b3bc7292ceb1aac3a8567381fe07aab38c50909c159be0508296a76f4edc0d34b7d923e52bc38186d116f959b6114826a86631ca41985329a7564ca2286c50d274159ae43494a8acd30cdc14a5667900e21bab32c7bb0a69598e3148672acc30b84915565f82c60c5ab2ec1510909346e2508d1aacb701c41364ac9884e10845645289a51214c2b2cc3452caf0bc417a54d180c61062430c3730db22184a6856558f6a13cc29856538a0614eab28c7a30f2a1c6ab27c4f71a754d9e73083f526cd593611b826aac9707cc9b5564989c2136c0c792d0a9cf1efc29a53e3a7c607aa03bd4e700ed591e60a8c4506363232331c7bf0cc614d2b22c13703d5590e2ad8559298959060ca818d089558fe0b18314ac7b010c112558d80865632119c5a1046558ee0f8893aac73233c43b56378d4e23b2b1ac42116cd54b601d80bb2a5a088ab19c17b289a51bab18c6ed0bb558be2399556ac5b0f0407c82caac034a3c0369600ac570cdc17a562980d2092ab0ec09b2c39589e2848778ac4b06541a1528f80da092203fd28f00fd588e1c289250e0d58860d980daa7c7076c9f182caac3f01ac24883c2a96b0044a5a561d8356036ab0dc4b528d158663ca87a30d86173c38d4ead80663ab244bc83b112e497a9f1c33d014a4f8ab0bc33d053158562cd95f8ac27008c06d5611a95a1132b07c23724e502fea9380f10cb502ee05f80030175582e01b960aac1b018c9664bd588462f52b05c07b2c134a3c496560781e20b2a331c8e5121a198ab02c2c50cb536066c08148ac07018c1e056018cb2571aaffc03d0b8317041d155fd8292003405e55fb858a0a52afcc579287133762c08cdc9a6300ec6984d559da63552a22d507288953de96194f699d315dc67446ad8afa) (q (ReplayFast.packedGroup 6 0x13d42738b2eac0b3d5c14f90b0817f0d9c05f5601a3be482aa47c1f9291d4a462739290abf717e4b0255098b0e5e52a42c6032e9131663dc8c58a8371b94b4053cd8c8e4f329f1c5f92bf54a3e371950899cb1604672505b8dca59f2286c7350a19189e375963e888716cc947415d82ba110a05fd6c32d8a1e8c05f97250c4e168c2ed85d90c9e5704939820320a2045cbda5051840647427fdcffb20a232242518c7a8c4f080c31380bf23a1189e31396c30f3a1e5482d83f12ee60eaa82dd6c3010202fc3138673008a5c941ae96c50f46030cba2941b20b502fe9f296c327c6545c31396c527c6168cb6983512d86080c0b29601017e193432794852d2d5b4e3629778ad2f473c3d195c124e65ec417a9697096e112495a8bc4ad2f168c3d185d90aae0bc409d9766817f5b0c0b296010406168cb6285d70aaa1eacaf480bf023d5806b618081010a080c2d196c50f46045cb6996010c9e570493997b50bb21b0417a83512dee15acb8356018b46176c2eb86c10ab25e029f1c6272d861e743ca87a32e52080c9f1951b0ef20eac1f885090aa6155c08f970301e65b34bb353e3a7c65ca4313835d2d8a1e8cba296972c015ace8438251203d5a5eb6196c50f3a1ea43ca87a324ca16b49d5967d2d6612eaa0dd41b2c0349cca4dd7a721a7434c18e831f180d506e3ce87a90f2a1e8c10c92650b5a4eacbaa967d23c2194cb57975f135a29342de9742a7c75b0c040808502ca080c313874502021e743ca90f721f23e942ba949b2a361de4807803f07e2506c9f19484a93743a4020949b0c4e43e487b85750e8a0404a0d85f927c648d2a4dd6c32d8a5b4c82d53178b5a5802313d3e50c4d434e60b8319188d189e31686272d8a0d74bb897292f7a434c10187a3262e49cca4d93832d8a5b0c1ae97712e52189cbde90d3262e1e8c939949b0cb25a5c04080850406045cb7997072f75526ebd3949b2f594c5eb618081010a080cb94835d2d8a1e743d4879524ca4c5cbdc81572da55ef610183f323a35a740b650d3ad8a5dc4b618081010a080c82d90d301da5bcc04e809f2f624742a4dd49b063e5cba313d6c32f6e4f94b6297712e525b0c2f787a32f765ef4325864d0c4e580ca279766af7b5b0cbdd821d0eee0204042816504061eac3ce97bd2bd2047ca9380ed01e25a5c01683f90276137cae557bdad8a5b0cbb897bb010202140b282032e521e8c08b96d32e0e0e6c1cb9766af771dcc17a57b98f3a1ea43ca87a3043249948f08a4d135a0c7c51157718cd65dc2bdbc59107555ed62ab86c505ea0d44b7b50d3a85e403c87b8f4721d215ec01d97b521a62234baa883521420a7c113509d84aa41e282dd0d30f3a1ea43ca87a3043249942d696012eaa47841cc91d09fe7416c12f82591fe5416e82d825121393fe61528ff8af6b0e8ca0b803d1e355ece3089231073d5eae30888af11f9434e87b900f20f2434c8745781ae0e0bd2bb6d13f0df61bf48a651d1a1d243ac80790a121de43b4a0b85ed012e1014bc051cfa39e49f48e8829f1eb141467fd84a92ed93fee6368c71094e31a27bbcf3b2f563ddc14f90509e6f5e0c5dbc46708d23eda5d5cbb704562eaa78ecf1d054a0a8c7fd4f1d9e6e0a8478e492fa1523d3c4979016907f20fc43c50d384aa2da27c1d06121a63e0abd8c0632b8d312e6268b2d09d6312abc7c4eb18815e162d5840f2c0557060309790a37f029c26b819696d3161cae04b6596ca2da27b5c45f1ed53fa68df845d1fd14c5e95197909f2f4c5cbc78f96a62f116c2398f8e816f06840a4800d016d4b9e2c1804108e64c5a95ad785256a4b9abd7d7af1f6e11b47d357af88e211bc88657ada02e44b412a9080ad075a0c7b357ab9e7643225bdc31b16f52df63de838516fa21e2bd4c5ad048d21162f6884510ad4d763df935d0ccd5e9e5c38b9706362de2489c9132e6958162d69604aeb73b5487b825b20f142ee2f285e721755a0e7fc82a31e3558d69728b92a0035a0c5e64f3ba0020a8479d50019e420a8c80050bf96c22dac18d8b5e9ddb3bb481c90bf1d753bb677690bf04a23b02776ceed04a6424a85fc25d04ae3fd27b3d0391ece0a7c85f527da39e0a848e85099ac6a5d6a77dd09924fa3beab1ac2a3054a3a925b2d63516c95e965c58b9308422e52bd1c91327095cc60fc81f31655244e4899730aadb025cab657a19e2e3e240d0901ca62f4c5c1d1579f8b06418abcecfb91f82116c7dd4bb3863e0c745d94ebf84ba3afabcdc2a1213d5e66096845d21355e5e2c2914eaf2b15fc2bc9060af2715ec2c0858723415e462d68248a5974b2c2c28587221945eebc8847308ba45eabc8d16308be4572bc7c45d20b15d661299758af1b1984773578b85423e82bc4d0ad05424502bc3d14308e63ebabc1d10d220a11ac7d3533ba6763b94bc18ea6a6775e1c99d8fecaf0f09841299086a997532ca63d4c71dca097c7535785a5ce117c2399102af07098412a8ebeaf03226c1e8577fa07a3e2c22f9046aefb3b9c753977b85423b0ababc2532ead5de636085d8aeef31bc62d842118d95dd689782a121511c162de8704aee71b143bc57718b465dbe2c485d6aedb129463b576ba212555c80f5769ad3e50cc09095272d995d9e25d976582b2127abb1c6c50d7a4bdabb0cb971726129c5c7575f9492292c961575d972e) (ReplayFast.packedGroup 6 0x450c8a484612219017e100805f096a06160ac816c80bf4fdc288805f06ca0da4a578201036a5f1cbe28185010e5f4a0c2d7cf2f4e144402f834f06ca08040da818705260d6c0c297cd1cc25f1c9fb91cf16c62df4b59cbbb063e2f3a84ed09d2d66097c12c8fecaf9f144402f82012b9a5f742c897cf23d15f7602f8185040214440da818b030e0fe4bedc5f307c15f661de96e12faf16bc3d657d5abba174abe9c0832842158c2ad85d31c995f46bde85daa39716a41344185af9a080428885410f2a10740c2815500c64b4a0c2d7cd0a2208042a0879524020f6c20e91cb0a26017c9fb83c30ac606d4ae68185005a0d94bdf84012f9f011c0b457cd8402144402f81db03695f2e1fe95b307f15f26a1e82d10cb25b82be3c7cd097214fabd3d7a72f8b017c28882012b9a05a25becbbb179e2f345b18ac716fa2f0abe1d5cd02d95f06a83802d231e018416857a7a66e017c1008511036a076c0c3818b031257343ca82d1240a05b43ca84b52f4e50f4157828b083a0f841fe57af84320b4abd3d2c9053217d42aa83ab07fd5e5600b801f01155e0e0fa97a2ae1b154c8f456ff83ea0e1aa9dc52106ea191ca9d82c0a95f0e641ca85670ab218e41ff511ba9b20442610c03f044a48640a1405f80be575425a84b901aa4fdcb7f91e907ce154c2899795077a30846378c8d18c6446c6474c2181aa017cb7f95d523d212d41f385532f2a0ef428984b9019e3084a5754ff88b2449aa57cae715ca2bc4579911b8d56446a610c2010a22035402f96ff0a8257548f484b50aae0f9c3c8970d088a154cbca83bd1842446c89d8c5b18ba10cc62f4c2180be5bfcaea83f301aa47a41ca855b2f2a144410085410a46031c06c879923be144c1c484b9019e02ac9fb8c21035607ac06e94ff0c1a52bcbd7912ea9ff3124bd38c66a95f1834355949d225d30865e78bc50d562f42430c56b29fd017e02f83892baa12e406780c701aa4fdc10097c12a3621846108ade90c30364aea820127ee0354063805f0972144c28897c32f8205940d5808329fe1b1c2a985410f260bcc9e3858b2e0a5e0c1358229096a1e6429181eb01ba01c41a787af019e02aca578861274b07d49d2810c90c32b9456e8ad715e22ba457985210c7a1ca418d8860a95f57549fb80d5018e017c25c8511096a0e2425080cf295e2bbaa7fc56d29fe00b2705c58f1c1618e2be1c399072a159c2ac863907ed5e5628882010a821e5406a95d5096a5bfc8f483e72ef3154cb23c067082d52be35081f50402292c5248c8d18f21ef41c38879123e1504a5787932dd2591a610c38927ee308462253af8d221112610c2012baa12d461096ff0d420e2425c80d9018e03540558c47177630fc50f8a230f72147c36791df02d201c4bbc8c3b28b25e0c9d78c410a262fa448b8c4906ea18fc39388f2aef3147c21280e50c7a043c3ff8807114e2334488840b25d20f1c624850d06ae310461491ed09820dc447853afa8b2310428994a118913296880912b08de3eaa610c389187a5bfc35097952baa4fdc25a84b90942031c06a82010a4607d4bbc8a7f14fa32d465291df0f7a0e1c3de81f5015621e443e891f100e52bc18d8169184201c41bd810d03564ebabbcd795019e0e2406380d5015608043e097af2ef15f0613996432f7b09a42d485d2af73157c2e95795819e2b9ab7fc0cf2f2a2b9c9fb97952dfe31bcbd7d5d5071230f40fa836f01b2144410085410f5e144c25a84b9018e03542128c5b18e228ec6348a3d18e651648ef851f0d9e31acbc183870e4e2fbc43a863f11dd5e5628895d0adff1444ae8820127ee144405580d5018e033caea838909725bfcbbccae7147630f451e81f523be05a403889beadff5bfc3e087bd19695bfeb7f9778af07080429180fd293e5182bbcd5d118a13fa67f491a2abab1444aea4f379e6e5e1cbc156ab8ac65aaa4dfd3a5022915be4df89c10059017e100856f00bd588e2af96cc80bf033c06a816f0116017c0b655d1af5e441c8a484731f614726baf97791f5a11bc8814b7d8b7a4fba2b7c511040215043cc80cf01aa148c2b781ab26c115be9fb8511127a033c10085410f5e12e425084b50a26588c901949b0ade2e5c55c8b8d170e1aac0fa8b7c8adf080490193f70a2203642a084b9096a144c3ca85db018e0354291933b043250f42b797b9003a472403281890316107422395d1048e481496497950aaa17d48f483f6aba3144c06c80c701aa14449fb85530aba5efc8f495d0af734cec90180d9018e0354bdc97bd04960fdcbdfc5530aba18e2bdec219072a5312bdcd33b0432031c06a839929895ed6045805d00c61072bd3c4252a19427687b909d201d019e1e1806724015e568ef82992b860624a4f918f066e04f2bc0c06301155de622a84591f4d5dce89b910908ba3ecab11cc49191e2bcc5cc8c9118fa07d418f85bd0d9e588abafd107226a11747d8563383de02ccb1957558be218e2ba4c79d0f2219c2b94c79d0f2219d2b92c5cb0b8a4a0aa48c2770f8218fcb9282bf03760704a485725909e4a2c4358875066a06dc9c25703a822504c4548852adef171c2e692828cbf197c6ee56f3840e12e4b69c7cd0c355a5e2e8814b8f9619da0a2c58708ba04b4a914005829600140a256818b4e175a8abc12d0256455ab3ec5a32b2958fe16295c0965f))) (q (ReplayFast.packedGroup 6 0xb6c6734c699a0a0eac28f8c6905b638cc67388c9115a1f6ca9288c51c4931a61d588a1113a235c45788c919e20eac28e851b09fa068466b48c98a42146c67f48c5891231a2458c5210a3a493cae193890836317a256c04923d110ae6f083f307de0f940018de50a42146c25684631a3e38e416d889d115e10ac08483ab19e112b60018de50a42146c25688c51192223c458842b1a0a0b6c08483ab19cd34d63e6853a9a4717cc2b84d219162224a67fc109085533ce2bb8cf3056233fc1d18883111e334c6c74cff8086357a679c5771a0a226e01e82db11360e8a669c5210a3a025c2f683d498c707f408f48db8cc2148428d8429116a20d4ab744ff8a42146cc0f8429017722bc44e4003800613fc05d48cb8f9619ba27fc58d0b22232c339866109fd232e2c88de089ff148428e851b18c6321ca2c8c80895b147c28d8cd28763148428d8661095a10a205dc0031bca232c2c68d771a4200ec2c88e6f054a15cc290851d0a3e146c1d48cff0332348c732874b09fe235446d87db0ffa20d405e8c05017633940048cf30202093c1d897811c55348e28e851b0a16144463f4cff9a4200ec73782a519fe0f8c6a18e3a99ff3484290851d1cca0ff467f8b3307ae2ce267fc1a11a9d232e001858d1aee164473785731bca148428e851b00920fc41f38e651c761d2cc0f88a1113a223c46b88af11f613fc215883d0332040414e82a10cf2368a256ccff1169000e0018db0815f148428d8661085222cc46b81cb08e234da001cde5015e12b400148bd87ee0f5c40d408d8a42146cc0c40038ae6148428e851b1196220c44688850fb6223c41a88af075e10a445e83c7079e0f34001808d012e153c6af8d351a4636da69ac29d2ae5348e2b98e69095637246e78555091233dc9c482991b4211b45b485bd25e533de28e851f18e9232ea0b839f08da35d245ecdb70ae612ac6de8dcf119633dc82a88bd1add33de0218e691b91232e28e851f0912206c1eb8c749037148428f8c5c895b02bc6f285570ae612b440d803d095639a41d188830fb6223c1d782db1ade35a46b68d73099a1224222481b9bca15cc40d845b117b10dc45e8889073d206e2568cfd07ea379405784ad19fa13942ab85730a42147c28d88cb075e12ac40d8473244e221445784290cc2394c72f8e2d0912111466cc503194512ae28f851b08ce1bdc1cf88c70955232e2b985210a3a146c44987db1162227c44184290746198400183cf1a45206e290851b103610a43308d52903715cc290851d115a22bc44788850746000c1e7881a895b02bc2db8595095a0fd468244ad8ae6010c1d18883111e0b6c1f48dbc85b7148428e981a815f37940578ddb0b123754441888d05b6223c41a84ad19ee3364c0f8ce707d633546a88cd6895b22144578883111e148428d8de1303e10ac2148109095a33f41f58d6c895b12b40398b6890370fac69e44ad911a20d42728889119620542b9878b038606f43c0851f0a3634d4239890f2afa18349738df5095a206a69ad4eb1a6937d623980049bab15cc4968cf719b2010c94d42db85b6369623684731a950b6e44488d71bc2072c6ea40af9bca02bc6af41cb8a3a146cc1040af815e6054bfc9417111a20d444488d7102a01c428e81c3037a072c28d82db021a200440c8da50c1a34b423984fb035200126d2d417111a20d44878d2c85b7354469640af80e21e34290851d037a072c3c0934b302a505cbfc8883111a223c40a88351bea16246a9890f053a19944888807021a474c057829f05b60f3c6d28df71a6638f26fad34b282e220c4468835102a223c0388df51a9d60961278b689beb1e34290851d037a072c3c0890f053a19944888807021a474c14f80af05b6368c1e78df5066e4b2471d4e6988b639a29a5d8251aed39a61d2934b086d348e7348d2307d638f221bc51d0a3e1a0421b58258b1235e2bf8c5210a3610acbf8839eb047027c01658218e9613eac08c109302122564658894b03f148428e85e5079901ee03d87f111690ebe290851f075d607612f95f2b03702441e758198cc210a2c0bc51b0a423182c0ac5210a36505cbf8842aaff3148428d97f8812b47ec04a828302fa1f62345c68b05b9604e2f283d2b02300c403d4b7d896e2df2422c4f72791085610a8844b01f5ad4ab89200b01b1ae435f9478b0170dec37087acb00301b4c005809840e14f2c03c5cb0b8a15c2c02c6df0e35600e3e8864d0a82074c20e51c7a38e0932c00c5b3078151c6373849c867f0cfca3857fb8c9e4824bfd82ccafff15742aa85d8aa3b1614a8e40f5803603d41259208affb1a6434a87aca33b1b8c3d68699093d4156236845b20a93f367e6919d08b24652bfdc0f505315fe6a0b97f108515fde96685a72d9a01b490457f58b52092a8ead1d506695fce3d8872927fe47543a8442f885e5fc64588886afdf1a3c34687acafdb07bc05981a8a8bb07bca2e57eb8f96495a9aac0eb26a95fa6323822b127d5f9e2c485d28db71b7436d8570afcb1f3c0ff461d8f96187436d86b90e355f8e31e84250ccd5f4e0fa97d2afc3055cbefc20702d95f7610587d524f5484e5f1921317615f4ea6c8112af9f1934be6c7d10ced52be3df94aeaf8b1f143bc57a78f72109ca5788e311ca247c48686ff0f1219a2a57c1f7084e14d25bec6df09390806024952a830f) (q (ReplayFast.packedGroup 6 0x79c28c8003081e5fbc0f081db0a360f5ca2c9399082e0e5c1db808d096e1b7c3d6849b0e7a133c2288412811b000c363858f0b1619bc001858b0b1e164c28d8c89190e023470f8e6f1af216f45b4408d8006162c2c98661011a3872209c3f70b1e29142b8440f815e0784001851b0f4619543288415093a127c1cd8691081e12cc522842a881f1e8c05781e1082a127c22080030d220e6c2098c6901f603dc0e981db2b0651649cc88b30d8e00b42c983fb008a5a62057c78d23ae02bc3c6972309221224001879d081e138c0e78a851b9234b422e8db0950b546c0b448b38ab615b4363478d916602ba228c59323d2005c2b8443d8b161b1a215c6c30ae10b6e28e851f1c1a384c6878131087a47c416d40af815e147428d8c7f0853081c30d439f8732163c69140afa3ae02bc1eb839e815f000c21486910f465a143288655015e15c21cfc0030b26162c215808d1c1a0e7c70e408d811a607c71d8d6d0cc25fe2046c88f11062274457808d282e35da215c0030b1e3782214c7a319be334a057c51b28b22912001c42908561e34b29842b0f1a140c001842908561e3465f87911bca148429e81cf09c2114462d4003885210ac3c68c5d0f2632fc05780031bca14848f48503002214f40e8849d259a2a1462d4c5d8a42147c62e8cbf8f1a51642154a859cba11ac6a7418f831e00b2228ca8508ce118c2288e1b099a384a542ce1708b611b472584cd1cb523163e2871c8f1b148428d8c61085610a405780031bca1e3428c81bd0f02146c462839b193610fc5228c6d28f22a1424983b70e7215c41ef841b24022fd40ed81e701e61eb45768cbf190e4e6464586ab19121f3c62197212dfe180c43a86012516500265fc5190a3647143e58c8b0d563222542d479082e10741ef81e128e215c2462c42b07ae147c28d8cd9085610a46f28cbf118a138c0ed92010f461e5465186ab0e3a330a462c42b0a3e146c66c8a85150e02bc0018de50f3a1ce420b85a7118a328a66cc42b0852334c66c87a319bf1e7420794ef093533662158cd903c2475a66cc42919a610ac24d879b19af475c66ac1db0822138a669c499092e07843d1841c98ef081ca7948dbada61b7cb5048b9a8560e12215c4fb0852379428e842b0a761f3445c442b885613ec214851d0a3e31d436f94e2885713ec2878de50a3a10aa45cc7c9085510a645c851d0a3610a463f48c59ca2117c6a748bb882e10643d181e1093d10a646d88b90852000c28f851b118a334c1cd8cd518ee331454f88ba98ef236c2148c770a1231a263bc8b919a6147c28d848918ed335628f851b2402105c0ed848927323312669c8db085222e446289010a3614246454cbf9202147c28d85091989231645c851f0a3631dc6f288c50d5622e428d84b71911326e28f851b18ed31a620b84190f3a510a480c4db09ba1e74a2848db8a42146c45c8c60919306549bd48c5917222f628d8c6c917710fca3c48b9ade612d46f288b90a06147428f8cbd0a1e32843558cbe917312d467b8429285a12d440d47398e721cf42b846e38c9a4802214c51f0a4222e41eb8c5d11720f5c29084290dc612cc63246e38a42146c45c83d718c110a645c83d7085202bc6f2852111761b8c62d48bb91720f5cc0b88b907ae10a42908c5b0a32000c37688bb1bca14843558c6691774e8c3e4873503aa5a6cbea48b999ee22ce25a84fa916303cc20e46e39cca11c46a744298a3a147c2148c750a42147c28d850307ae326a27fc83519c910deb4485d30b4e1072214c4291bca147421b842909f7147428d8c7e89571e8c207849e886f12cc287842b98d632143558c828853379421484cd0a42146c28183d7192a11cc22d8d44885313346f285210a360f8c28183d71c26325422f8d36876316943718570875f1f1c33a439f8cc213fa057c0af1bca0ebc1cf8db083970494a9140af815e0ebc00183ab07e20f8c0e5866109fe0ec46b641cb99aa236c67e40af815e072c1d78003075610ac67841cb875e19846f285210a3610dc46d84291166235c0e584711a4d10de0018de5086e11c41d58cd6886f37942bb83af0cc21d2c0e588d711b2240448c9250815f37941d7839f1c3637941d7839f015d10ae46d8d74873f19842bb808d09fe22bc4429227253600f467d8d3d073e11b491383eb1a950ebe6f2842b09f6387c1d784731aa50ebe2bb8e1f0956397c28f851b073e220c3ed88b7075e10dc7168e53091233dc66c88bc89f710ac45c8db107da0fd46de85210a3637942bb8da5073e221445784290cba222446b8883111e000c28e8cf3079a334c2ef88b10c7236843a284fa917310ac45d88b91b6237942bb84731b7a226c67d48b9885636c445d88b91bca15dc1cf88830fb622dc1d784371192341428f889b118a38ca464cd131136389245dc8b9085637942bb88bb18d20e7c44187db075e36dc6f28d050aee5fc40848cdf0aee0e7c44188b7086e23246e44c69885636c2464c51d0a3e122473183d7194122ee1f48da51b6122e66e7842b1bca15dc2558db08857000c2158de107e60fbc1f288b91a3a38dc16d889d115e23241d58cec9173379445c88bb115a223c63482db1a3e11c467d4c699c7211c469e48bb800622e41d58de5117611c467d88c919ad22ee68f88c919e122e60018de5075631a421b88b9117622bc44f8d051192) (ReplayFast.packedGroup 6 0x171460050538e4e4d7c3d886ab119a5a32198c8df10d20cc2822c1fb293d40fe44d9204a077056425b816c8ed71eb426a8fdc8ebf1dac3af87ac97bb163c5ee4fe38d861c7a7eed7fd08953f5633a86770b4e4c027dec3151f2316bc37595529edb08ac8484f1d88422e2a75fc4b50a8539be7ea845d235d39a604296009ccb13dc0f993a89cbf1934bd8420b84165b4a2f7c5ef0be21eb272ed6d12ce5396e3278e0c9ca718d431285709ca3145c6684e4b8f2649ea5eed2c30ae217d490244cd899a145a5eac6c30b292b3e5678bd517b93916148865326fd38f609d921e9c7714249034e39a07e414c22e8f909c6f11a49f04e338d22112a716c7a30f2a1c8235fd7932a1241142ba90428d731ae435f85709c571b8418b4e258dbe126a70fcfcb08d6468a70ec7cb0e9937ce2fa8df29c370abc4254e1780820e8a709c03d0af2166c2e04e0d8f8e19da6fbd0370dee40ea1cfc691073d2ad655b831b15692206020812b08d222026fac7930f4619da6f9d5b5052a02841684de5aada47ac42b4de1840a50c26edc64d2de1375607986e29b9f056436f84b70935372631686749b7b07cc2758532856317d4158924e9b6f07dcb324db18f8e4c7a6d2d2a50cc9368e0ab96289b434ac40024b778dd6597a421c4cd2e9d10d64218b768727014c1c987db0fb210d4a924d8f8b961b6a6bcc55f0aae174a6bbc24b23fa01949024d75916e10ea6b9c6e124e526fe0fa80b3137d0ee632683b908390a4e14980f7301d08c609182130d0604ac47687d9046237ca6b7c87d1152109431e80e527d20394212887d10f6201c48681112fc602ac30183fc9adb149ca0a4d698abe155c2ec4d5f83fa033c08f4d538882127a6a7c0ab2991352e3e886310ce935160788e610fa253e41fa86749a871094bd141bb8d0204b4a98411586720bc2087c10f0376045269ec46508c63eda69bc7b702f613c413c4d2da70e05e4a464d278c9a19da691c849109d347ebd491fd0ced347614980a12d91344e18f91c29a1f09441298ed49a0b3afc83c4cff8d821c7a67ec6e10e4133ee31f8cf78f7e52bc213936c99e71efca578427283933c60f793e699db133c2224cbf8b0232fa673d17b2f39337eba786128d1704c43454cd98af6088266ac7a32b820c52669c5c90b9e15c2668c3f92fb61002662d73f10e9330e2bc979e9983457c8ba845d1f7932fe01d82a51a8532f62b1855b0ba932ee2ae85550ba5326e10d97ae98ab51ac221862698a70dec0ad964518731b841894c2785c60c3a600d2f70ce12f6e78e90c3208a0a7c7b64b558b02336c6724b058f9619d2480c71526dd233e4678fe3233611748db48cf9fba11a42299194918b1b0446248bf863208ac83c48bd83d2148c0eb8529023e542a413c57b04c249344138b1a9137110c07e9800903713dc0f993408fab13b48f6478b919e22fa3c3c37d0cae1eb23a6d2f70ced02360f99378800702343a684b500051e06179922a8007000c40d44fb8b4e0ef2215c4fb0b2614f429d81cf0f9a550c215474d8006148428e8c5f011a081c04685030a7913ee3e485050a7510ae26f87910a75063e0c9818e85b70114c1141bda89a1d42046d817000702340de842b0f2a1e441eb841724020b6c24a81d3000605b20dec4fb1935000e21581bd011a1e543c880030e2651541eb8767082e480416d86c703a603dc244855325a2555400a964289f75164215445184ce176a215c4fb19ee103e25a81592fbd06f6215845100061a840468693081e1f343ea84a1096a1e4c3c5851d037a1e0428f8c53197a391428f851d0e9a314a228c40f08a233da3a6c31b278e309a228c08d00061a443c992b8885713ec207c0030d2202343ca879107ae0b6e20b8cd52401023616d808d11790b6e046851d0387516463540af863624ea046c0af08561bb404680030a3a147c28d8cbb160a0b6c0e18b55081e1b1c2c9858f07ae0fda207c68f0d22575a0e1c51f0a36331428c84f919a2070c32697ef081e1b1a0e1c51f0a36147465d8787038606f46608cc50d420f5c48086910d8e30042c980ab07f10b6e046851f0a362c14662851d197610ac37680030d421e2c3c381bd0f0213945ed86032b061d3433d868f0d2224c4495891f10d211445aa83d707de0fd427188c903b630e498893b9276e535c66082db08d2117437f8e330b76226a228c68f0a3a146c28f845097b7023428f851b160a331428e8cbb00061a843c381c3037a2f6c2c9858b25b6330427283d70a160fec5aa80ab1803513495d4bdb89ca10ac3768003160a023428f851b198a147465d86a10f0e1b1c347869107ae4e4428584e3119230045aa81db18724c4466097f3257609dc49a8bdb10fe57b41ac8c54960b147428d851f011a32ec00185090a3a146c28f8cbb0e6a0f5cb248691120110ae057851f011a146c2158b551986000c3608cc509f2147c28d80030d823314350878703861e043a88933125624d440f886910fe57b462a8359068a2f6c61c97ed29522c149968c00885702bc28d808d0a3e330c28e8cbb00061a843c381bd0f021b0466286c32fca31542158c5d926a1e3643f838688a34fac65d442b8ea21d3c272860307ae0fdc25683fc815f516405744138b4e554a057ccf7011b023428e851b015e31fa207c58f0b1619ba057c0af03a612d430d408d815e))))) (q (q (q (ReplayFast.packedGroup 6 0x36c4c5856f09de02cc7bd4641886612140df93488aa328f42b585590d8e0e6c1ca92b48a2728fc21988c888130e541cd8f68846306e41a883671375071e18f8704837306e402f81c7131506e60dc81c7149a08c44cd89930d5646bc3d8872908125c543a881b7836e4752204c1c7149a08c44cd89930716242c4bf8a2304ee25f20dcca47037228f452682310ad6156428986c7072a0e6c35584f3233d06e651e84e50a1606e45268231072e0e6c52384090d925d92204c38b1216142c27285510812278c323863f14c22a8454945518a361aac3d8968e88130e2c485839707320e6c20488bb13ce29a44ee440983060e2c51184e50e522a843e986ab0f62231cb8a875103ee24cc47388730a5e4e6c20394ab12cd0e2e39481f92e2906e61c58231149a231c0dc8409150e47cc5478a01090f527c3c587d4881308c4526838b03721ca4b8a81f9256106e6a008a4d04621ec43948371118e3dcc53c8a7514e227e4204818314b206e443e88f10c8e277ca46890a8717293411887b10e520dc446383970736184ca00838b1ee629e453a8a710306102452c81b910de21f4478864713be242c8e1831f066a26bc13a943e8373239c46188730a6214bc9cd81b9080a121a204c8c7083e278455089df12d629fca57863f26690e2e1cb839b0c26500452682310f621ca42b585590a261b1c1b883990d560e2c54391f3151e1f542198873235646a4478840913ca29945508a98871708c452686ab072e0e6c30982f70f621ca41c58a8303061544b8a875103f224ac485886927da275a2a8c8c709764cb21c5d4010462293494886cf0d561ec439497150ea207dc0fc892b12e2242ca8789e113c6191c53042318a2629520e3c51314aa071c27c8a3c838f45ec0e381f303e207bc53c8a232fba25aa0e3c1c714ba45ec52c8f73149a1ec411889df12161aa431e86410c861e348bd8a7f1216253452687b10e5205e4463838b11d624d42988751252e540453c86a30aa2269447f896b26f21852354c7b10e5205e41b889372d1e208443f88710d5206a4983963b2696535a118c72902f20dc41ca83990c8e24dc4798821122e06a4a8080ab0c060fea0e3d17b1ee629343d8872902f20dc41c5841f13c22a844ef896b14fe07bc071863f243a071c49b968f1042215443886a903524c1c95382c129ae023c01c812704fe08c4a78521d918e0e5c1cc839b243a29e4a2c88bb082e500431d931aa2f715ac2ac85130d8e293435587b10e521d44495886920ab535c16a82f49ef30e541cc863722f5144e28994a29ee729341cb839b20a93da67b48f791ee5144e1ca83990a1e0fe428983f6a9830e541cc971aa947291c51e836913164944463930ca93f10ccb2e50558d9e1b4482a49e78c7a191c4f3548d8636470aa45c4270ccd3de622d8f788a27009c00c851327ca514631b80da9bf737ecb85542d918e36dc472880503ee0e541cc945113b6501467980ab285a292aa28c8c71b6e23ac43f9483121551364b18423084e28dc5508a4aa8871eeca60542d8c5a0ffaa15d0a1201e0a8487c4cf383ee33caa0ad0a1201e0a7c7a352718f6a5bfc9389686a5fb022497e51f3872e0e6c36786d123e5500628f851d150549f61b7837524f927861cb83992ddd275e1cb839b13ae184c4f053e9918e4dbc99653b7ae1223826a1c63d1a853f362e8826e918f3f3451f93b7094628f2258d00f2b1a43a21d0c4b1118e0e829dbd3b7148d4f9e3e0866893cb18f431f8a65083e27929dbd3b7147a1294b798a4ca77307640b653b79f9a28fa9d4d5592dfd3f362508fcc94d318fc53441a783e205ec0d3539f8e4e1edc3a8537f84ba4f827e6c39707363f329bdd48b29ad4de60598278a15b42b480d536faf12406a856d0ad053e3d4a9b6c1df0f594d3e80d825121054d362c3963c90b30ca416f43118dc20c4241cc2f90d16216441c8dfca69700e4a9a40938c62175a02ac09300a94d067368a22a65b4cb4aa7901aa65b0e5488252e9806a160466d8222a5131ed4944527d9216276a8ddd60900f9392e3cd87910e3937f62d0970e9a8b180c93e4aa1872e0e648af4a4382b237f24d2c64f1a89267e19b8e4a9217242c9968a22931f036c8e749858f720394212863d0b7a4d3a485ca2306ba288c5218aa112c6139420f92b1131e269410294a3133e109431e890b12fb0d644be490b8f664ba44858917068a46ec4c252b186b6288a521ca231542494452152a581564daa521c3591485392e10281571c960c4a52ec3970736146c28f852114ca297425a8fcc9bfb0e5c1cd84b50931290e4e0838912c6107c5238a3703de295405984e50846500c470881926d637f4464c3990736282c4648a42a4a30d74511524da69a37f28f9ca010c262a1a8ddc60d2a012a86511835b23752a768f98a9d0f7e2a828f9c7b90f762a628f5d1cf0add46ee51191bb004e00641ac80daa3770e641ca83f8a36f18f49b251afa35e13e427b8a78a35f264c279899aa3371f647f2c7eb00f93f360ac84988d4f3f347f2845d237508560bc872906e21ecc31e842501ca148427c936b277206f440b860910d2229c47786a727fe4e7c206859d0429465610397c6883f19641cb839901fa107a8bdc0d907fd45d613b90c2a2bf193420b50c3a8524f54a08509181fa47ca82ac9f90c2629c2600c5530abe) (ReplayFast.packedGroup 6 0x1e8c31d87950f3a25d406e81db03a651cc1a1927b0436257c0fc89d712b242a480b82a12f45275e4af895d12b60d9c4bb89d706ca25524ebc72903f20dcc28d8179280613dc46f922110d21f9c17d8332938b18e48e7447f93b211fc50f95070436086416589c183a6529a23fc21503ee040428d89d908fe086410d87c313ae27744ca9483138a541c16587a30c760374a3989c113e9277e10e8219029a0c0418789b693bb26ec52449d793b208544eb821d0432086ca83929f05961e74b608a1693b711fc10c821b253e299a4ebc7c303ee11fc9b99483138a28342b08a5f09d20d4453549c589ca35ba10ac21513b211fc53189bb152e18f4290821d0432086c3849507059625cc4a887a30f2a1e7406e81db03a651cc1a189ff142a270493d8a2c93830dcc10e821904361f040fa90db21524204195832d865a0c04181931a9377086410d929e935f1b2418b4951842a276423f89af12a225ca4d7c21513b211fc213842514c526569e4937312a310844b2494f843a086caf3482190422a344cc84ef14ed2086b9b899709ce264236cca73132227145138a81090f02cc69b447f81fa196464d421580be08521b8c56d0ab615a42b196ae842b2764a83821904360b2c0e987950a82276438495070432519410d929f059603740e987a328e608740ed879d068607843ca863b0ada00a400f8025002e139430d84a12746140c22589af1376270423f80ab01b60a741b88a6f151628444a78995042a2a221b8c9d92a0e086410d929f05961e8ca39821d03b61e741a1863b06e2284c36c898286e30a7429089d92a0e086410d929f059603743d1947306e2121c4d18aa3140a07bc0bc842502a2208a243c3710a422764a8387a328e6086c10c82cb01ba18ec94f8729090e29cc53e899113ee060c3d981ef28b5121e4ec95070f4651cc10c821b253e121c4a88997152208560f78214890f47b4243818311a6260441094fa938325dc4ad895d12de25a4243896c937729ac4fa8a5714b628342438a5e88ff26ec23f89811306265c4c88487134511fe23f8a130db327a45078a1714360dcc36c87b32d1511fe2ad85691382180c31c847f14062a44551848714f911fe0f78d4308fe0d64519447f82f20dc40f785210e521ecca808933125622a40e688ef08fe10324e0c21b239e5b744e489d5136e2714243c6d9090d26ee10d899503de26ec8e796dd138d26ee544855b0ad2180c31c8d4306b228a24d7c7a32d4526b67a7829f202d269630196dc933713c49cf499381565b722b0c1950ac11d5e00c82030eae0204a6e80c1285d1d5e00c811d263a03bc06047558eae1dec3aa498b84ee18fc9b1866492ff161cbac497d8b52099c96c4971891250f24b5d2a71a460aa24b3c70d0e261eb24b1d247074525366458b3b09e231fa49ad43d12173e4493948f388de11748bb48c98c9e3352463c5870af2407a45dcfaf1a7a3ec2438d12722623eac49c901690c71b742da47d5808e022a3e7c7b725820e0a3c6c0190e761cfcc03478bae6e2912382c4ef09f213d4664456783e607c40f78ae28ac3087410d8741068515660f881ef12bd107e27b8752873707840b643978f824f7a1cac4272811006651e8019072a0e6c198d0e921e211747d2423190f60e020ffc7c31bf500ae156833e804f12e4bf040218dc21aa200cc019004200aca678a23118e02240b784b9148e28f4986898b019e4f4a010c02712c600ac01084b9148e07dca2688c72e5500860108027a68200aa010c16f00e200ac01096f3148d00864b181f5118e51343e185350d46239451b8805083e23444ed4019804e07fc01580210032022c25c816e83ff009c015802100320e6c4b1808b24fa26b45238dcf03ee146c51f8a3d0662242c511909513b61f3c6b989f302a20d740ff8359068a29544c589c1141613cc0bc82308663231c51e831913e6055c969930d1315009e013802b135a27cc18c8704804f00ac2ac85610dc2009c3e696b10972175c3904027872e00ac4638a471fae35cc0fc82d5212a107c1708a37147a009c52584212e55009e50588c7004e159c9ba827505320cc4a128a54866307e41989654872f0e5c5114705a99e288a204c63f08111aa63e297268d470394211933d2d0d190e059856b84ee3cc22a8cd0f1a09145684c8d4c8a27218c416440984520b02116c36f02f608b21d7c6e106290e663da8530872f533c015423181c64ef4bf641b9806e46ea015c231005615444c581b9149618b41cb41b9918e29342898a4703722324a2188eb10fe15449c39250872f144c0138567072e0e6ca6083990f46193cbb3829727d10e661d78550846315440dc8357141500ae01582310aa206e428a8f7906ae26ea118c5130aa229345238963289a1454a16402b9316144c2a888c7004e006401584bb265a0a7406d82310c5a52e2118c8c702de01c49968513153a08c420f890b2a1626fc4b14231804e231c996829d0aa2159c14b93e90eee190a015c6a90d46144c2b58027072a00641cb8399073622eca85823101b60fecac1802b0042009c00c8a3d12c615bc05984088d530e5c1cd8159093e1e8c3c98dc90aa108c614e82310aa11a8e2a88643804e0e5400c839907ee51441fc45139486190c0dc85131479190e2a881b900560084013801907364f942878a3d1192258c505805f06aa)) (q (ReplayFast.packedGroup 6 0x864a8786d11f9a2a6a182c2150f6a0c14a419373278a21f443a84e9100e22a494588d1006228d4195d413279a5044bf49551252a2292182c1f7042a28941828a0706a615844de8a2b29aa52cc46f88e525162014a0882a328510c1610a864714161ed40fb851b01c60dd410e8219043645d45188a67135208acbf4906720ee0cac1825175842a191c50587b50a360dd4368893706ca2154b9d89bc94cf1ed40fb85d114ce14cc2798a2694cf086447288052cb64b3a514c21506ea087410c8b7713ca28a451884a70d9e4cd46db4a03816645d24bad421284e299ca168aa312ea26740f7821524f22a442b08a170e5205e45018a2f06b2273c05993ed2cce5012501c975133a07bc10a86470a420dd410e82190f6e276c43e88752aca23bc0a686c914020c5c501527992ea26740f7821501c605ec39384f124f228bc3db8d3727ea4f3c05586032dba273a93cc21506b20d144e78a1701664fb493c886ea85b509c4ba9421133a07bc533821506ce273c05994050ffe4a2ca08827706a2285aa13d4db0432509ca1697952502255aa16d421123a509ca1b942d12b150de4aa855912be25dc012821b002e0a7406d836d0ac225bc39384f11e764fd2a17c36d0ac2085407183750ab615a44e4897b13aa270c4de851d0e4e05ec0f795ed0c8e1edc1168875029a23bc3648a01243a26daa13d421284e24740128017285a036c1b68561042a038c10e821904362a1c84090a921b6405c7a7829f139225ec4ea89bd13be07bc116542d849e086c14e86312152405cb7e912ea84f247410c9795284e4a0410a80e3136a26a470380ab2e21509ebca8025002e036c10c821b2152405c7a79281053e269aa12c26d134d50869fb8a48a8134e3c4ae5401a71e28529f4c21512be28ac52d8a06a673142c0c59338a7cf162431c53df80d656ea9e9c4f12c654f3e05993c2a77b4a240da536d815217fc14b533983fa4ce29b1c0fb00594d2e0fb9714a68305ec9a496392c754cfe221841b30014cf621381f7267d4cb6000800b028d4966021825d24b24d3221dc12d08754c862b1855b0bb11e2e4c48a1f0f1609e2981d6510ce14bde39384e911de237c1cc52a98b064aa2961c571238a174a960c4a32e59225e44b8dfc9c3b16a410c858b0e224844bf785fd0ae116ae2d597d68033006470e4e69803239a25eec01917b91ae600c86b89ca700647294c0180323002958c01928cd363e00c8d8e99a7006466942db80320b6a39cc0190e710ec600c83b0831f00640c7474d80321d32946c0192f814a2600c9420a5070064b7b527d80325c9230ec0190c391b6e00c86daa4d300649e7526380326032928c019300d05c600c8170a46b0064b83522180325d8a90ec019286d482e00c9426a40f0064b7451f3803253128f1c01928f1478600c920aa3bf0064ae951d5803257228ddc01929b946be00c94dea3570064a2251a9803253828d2c01929ed463e00c91e0a2f7006496140c18032030284cc0192641425600c92f69f2300649344f79803246927b9c01925053da600c91de9e2700648f1402d803200b22b8c0190ae138ae3a585469bf70d541b589829b930d644af4dc586ba27526d2cd4d1b3b0d9c4ec8a049a9b27644db4d43842a09dc4f48d4d069e15841a2898113fa350c4f54d6f8afe498a6aacf1305463faa6a6c9e906a228126a1c1f109e234dc1518e589a1f086cb414a7394e60fea631c0cf149a343c0fe8c6303c2087417a871502d9348e3ce86769a1f093c2ad82190ac6176484e4ced842a287c522948f148133260ee936c9987087410c8e2a993707cc9444c278f6e5bfa5bec63f27cd2b8e2c5967c95431f0cb854a9d8d3233b21dcc0fb0771045609b811495331cd4b384a938b0e330a547c7d324ad2a2e2bd981c951307d4b9a415b82b6309a46dc4b311b500ae04e802a950f000c6e24a8380063672540c019056e08548c740b7807202da53fc5f9246929e6156969094ef1edcb3b4a758d223552539c4010a160f82538c277069e28522a8c5511fda403c12b8ea694df086c534d775202d26b64d690a893a70d6c4de49c7843a08645bb89c7139615b42ad85690ac6129c4e94a658c5a473a530c57f0c2129767fb906704a6022c7614a5b8306512252cc21b1fed29560799200949b086484e4a4b83ea5c82428c21d043205341874541840e15023c7c7c90ada00a429d85410966073c52092d1240d0c164298851039a0c143c74a47a906290e94682c0947f281c0bc898693e7146c10a8375043a08643e1948310fa21d40e689f311dd213631f87bf254e2134a454a3d84ee282251bc98709ee28b2511ca2d12be108c51241b78e521edca8081b727e9284651184f71421288e4cb84e9133128462788a8c94171c9439387292d7d280643a928b10fa0dd407181f5127e27e618381cc93b71edcb7f95ed12a90cce19989db0669274e6b989d293ef227cab649e3842a28bc515863f13c527ce36496b893c71ecc4f149e783e24fd24f2c21d04320c424f1cda528dd27864c180b312b927762ad85630bad276e13f8684934b02ac4d249d9843a086497a49d782b22df24ddc7bf0c7a4c0ca14498f853a009410d8017131d254603885b704dd11fe06c96dc842b276410a847f0e1225444ed8423137625d223fc21513b211fc10e821904361c24a83929f0596) (q (ReplayFast.packedGroup 6 0x4e3410a80e30c7e07dc2cf885305824a9c30286090c1a1efc28d82190b6e1b2c455880902260444038825b00a2196c13689448d970854071863f0b3e214c16092a70c0a182430687bf0a360dd41079371081a0e4404b805b0d96096c32d942927ba1ffc274874711de1f9436a86d3112d1b2e10a8853254e4dc404b839101c618fc160859b0b6e181430487bf0a360dd4107933d09d21d1c52695510fca23c444e86cb11e9196e437821506ea083c018825b086a54bc39487f311e20254199459f8c0a18340fb88e7100e22a4a6a8113022200c49b88091242916764c68a2506be270a1a9c6090c1a18fc0fb80e30f7e146c1ba887d10ea239c403928b295e14cc0898111254e0b043a3803104b6023c2cd835311dd148610a817f0c7e083407187bf0a360dd442297832a1a2654b969483148e1834304874710fa21d443d88ef100e4a2c486859f11a24a9c5be803104b6023c1a9c6f10fe908362ce8521042a0d4c071817f041a18fc32d898713465e0ca8686030c1a02acb6e897a8cb70d942ce8521042a0d4c071817f0cba156c2b4821b0c720dc48e780ab2a1a287a2cec521041a05fc2ce8215153e26641af83492802272a2cec52102fe083402f83590cba156c01285690436005c06d89c512f51486106852106c62622290c353041a26243a2821501c605fc31f8029003e009410d801706d61fa4bc1950d0c0602ac8f54353841a255402f8972866b08541af834928122562106c215056e05fc32e865b0c7e009400f80ff06a621b44b2897312ba08344ac833512ee1ecc2ce8179042a03ac290821d043215644af838710fa21d4ab2928b2a1e053416086c9060e0c5c4ad433586ce2562106c1790a46085431f938f04ee25dcb8194110f920f1c427928b10d621d44848335270e1dec392872f12be199c4b78377041a180c28284db0f5a4b5c3bc848b14e921b60bf835310da07bc10a80e3113204443ff928b254e085451e8370913300a400f8025002e02cc2b7486d86b2287c0bf8737842a038c31f9783134a54321a9c3530e6e0d5452847378052007c01280170ade05fc1a98645042a038c059950d06a20d14519464583320854012821b002e25dc1aa834b01b625644af8d4527810d4e2b0817f0c8a0d341a94645842a05fc31f80e328be0d341b843538f6608544b789590e4e13c43069347249505fe4ba817f06a6191439b834d14291cde1a3873706b20d345034737a6e613dc27584f5141e15841aa8a94868f260c6fd8561068e268c4c38a1126e51916322835302fe25d444c8969131207dc10a886d128e02cca02880511ca21eca0194831466281c39b96be90db13ac4369373137925a610a89cb142a2664059856103de5014546880102f6206441081a8913319141a9817f12ea085444c89cb142a26640598561069607bca028a8d153e20040bd8a1110325fb244cc02502fe005c06d864506a6086c0fb889912f6260c2b0834b132e268c6a294b2913307dc10a8899128e02cca02880511ca500c4b4835d143525a62b0834b1529251e4dc8561139122664368345137121b60fb821501664934a02464586a605fc4ba895512e625742b0896f09d60d149b9895e86a705fc4ba83530c8a25544b9859d12be22649b9464586a60d644368353053a05fc52489690c8a18c44a34645841e261c4a48645146525a61b38352928f08543e18993278921b64ba8a448b3b0dfc6e44353804a05fc00b80db12ea08544b4859d0a1a0d4c4e5899904ee21b4a544353842a083c1a9827712f6251c3224353842a4a64a08835310a525a60bf8975042a25544b2897312b207cc0bc82772822214c42788e710d64fb43bd8533113313d44b4459d82fe25d410a859d14c6272c4cc827703de02cca0893d52809167610a80e3004a05fc00b80db12ea167444c898d144a270c3e193ce9133085444c897b137a1f0cb96948326e64f144e3887d10ea13ac05889b7100e22a4945832b11a1226610a827721865044059928b26fa261a2cec21506ba14344d18a0313a9143610a821b131a190c4e1417f86b605fa1a9c2150c8e1ca43da81f70a36038c1ba88e7100e22a470c968728524b3ca0993cd0062014c286859d08f224dc42a83528b3b497c1da859d2a7514361c88091042a083c44c88930ffa003c44f80bd02fa554443693ec82ff29244ba821502fe25944b9895f29064dcc43e88a928260f1c182897706af13cc4b44305842a0d5c1b5850d12ba2564a47896e82ff085418287e902fe2a7c531835706d628544e582772e0650441e3884f0a1a21ac9da8a8c82ff085410d87c3278a02ac0bf8a6b06d629944e1417f842a1f0c9e2948310fa201c468803110ea4a2c45493732e5a191ca0993cd28224d54048817f09820d4e195835282ff014c1c8948310fe1f0c0fb851b042a038c1ba820f126e11e492f88991126003c44f955102fe27cc52bca0113dd1fa610a8a2514660d5c1b58a07137a09dcb819411078e213c286886b276a28aa182c305148a287c10a948326e621f443a84f309d2201c454928b11a2295c1a9c071042a0864a0993cd28224d54aa888a50fd24a046fe4305842a0dd41828a2d14c61edc2908647278a5bfc43e887510ee201c454928b122e2344a0994112fd201c44d98a67142a0d4c4a7856113961c9454682a311de51bc2618a0094cf) (ReplayFast.packedGroup 6 0x8742ad8569043618e41af91cf131e29bc05581b3033210d4a2c9337255e1ebc4a784790c7e1834195902121ca3ed48a38847149604ac509857b09da362a23cc215145e2a4450b81f5198a0e1a21ac199042a038c10e821b086a28bc54b834f03ea285c13b94811f423fdc84f90af0c1e04ac2798d8a886b0854306842714e225aa1afc9cf137a07d49c2887b121a086413585b706bd096e12d9782881b146c10a80e306ea0d941ac834d130e282c5038a3f1452535c19689ea87971f8c419974c879308544ab822b12b50e565d888a324750e4e4fc893686c31cd4b13435f8f66085431f8029003e009400b86650c1a15ba1abc2a320c90d1e31c898e866b2a5c4b9873714590cae9f489bc860f07dc0f7899884b7085443d890d16fa294427b8352841b07ecbe1419d83ee04420bfc4f1268102563e69201082e074c30d84b3078500060008095149100060ce820d06a20d9c1b48a3506e2282450f89610002108c0fa821502fe09dc3bd87bd2822213c43593ed276a05e44cb8999134214143c7420d833a2584000820d069e0d9412d8a6b1466286c4ea842303ea05fc54f87af266d096e51a93f7000225842118a23139628540fa87b702fd08364c48a5112c2067451a820d04b615841a6830710fa276c0ce8a1e860f07bc40f8307137a28ac05984f126ed0c1ea1780b3060b34dc520425b92c2000410a8647084607bc001821d04320db450f8a09148a1edc4ed81791a9621f443a95650f46543c0a6831714ad083610a896101c600040018375041a0d3412d898d141a29ac51281ef184e05e443e81cd103e053418286311a965b746a78a62860b309c43a87b7042a087410c87a30c760c5ca878a0113e9096e5288961042a083450f89db10ea4a2c3188673264226ac4f297e913dd08364b080010052007c012801701b615bc106836d0ac22624012856907c208540718003043a007c10c8563043607bc0598f311e8a3cb47a684051e960f145bb8d4304560c044d489b5045a26c2106c36d0ac2270c4c68a6b144a121c52f419d92c202540008025002e0d6c1ac834501b606742868a0c833b108c522891d149105fe10a827727e20e1a04ac00112c2109451a4001842a05fc31f820d06560c14071819d00025e0ca869483148e21f443a887b100e4a2c48688d1254e2df401880510bce0a8c04a419d83ee038c3df863f1156229ca0788551012242495382c102260444a88866900a200c42f380958aea096c30c9599120500060bf832b060a0cd410681f7042a1efc28d863f26e210340ce835f00024d749b284c109860d5a000c21506c20f241e5839101c6083c000929d267a4f7472788df0062014c2ba8599119a186492188fb0e5602541c984c6800308541b081f709d61304261800128520d1c40288e529cd00061c881f7042a038c3df851b0c7e0dd40008cfb29ce1a8c2ba88df24ee00c4029928b10d223bc21a8333058100061d687bf0a36085431f8375043a086425080010cd247fc48889090d9211e4ab2928b029a0c1c16040018b6e15d42cc8a4d107a23ec48188fd0fb61fec3ee952f0b86000425383b486c30f2c0fb80e30f7e18fc95390c310a64a2c4738807121236f408995110cd200c42ba95a686bf083418281f702fe1efc28d8215043633cca0e85330982130c1a380ab1e760d5e25083ad042a18fc1ba821d0432561433385dd12221b2423c9565029a0c1e1838317093a27ea1a3c1f7042a038c3df851b0c7e0dd4a1489bb10461ffc2db847b251623bc52682c1060e225a0cec30502fe0cac19a9371041a07dc10a80e30f7e18fc0ce885312224a9c16095110cd2166c2db8575068e55441ab88a1113a33cca0e88d70fba14cc52685010952170a1a3c21501c618fc42982c1081a016c9539371012e1efc48895110cd215d41c8834706af47dc4519550868f066410a863f0f7e244433485750b6e179c42982c10a360dd410e8025041e005c14e82a30542036c3f28f19149a1a2434288f0866b08545358a2506c20d8c1a589c3131a33c4506419d83ee08540718807022206745358a2506c20d8c4e180b3131906760fb80e3100e044408987bf11ce14cca57851b06ea4dc42068091066a11ec25181cd033a140446a888f30265544426433581c618fc19a890925164a9c16095511122497a19ac63f2a2219a4c0988912a490c161958977060a0d744af4305865625dc4b2820d042a05fc31f8995290607e4bd1887d10ea21ec454928b121a504ca088b7d078e15d418289550c8a13ac4ae955104ee223c8f7432b82fe0834195833506ae265219ac21512be0cd44aa940311ca24349258dc912b10cae0bf820d0f7e085431f865d01c607dc290859f0cce0e54a5989111212201c454928b022600c41958347049e29347368cbc8657085451289d9065627aa1a3c20d03ee05fc3df82150a42167c1ca80e30c7e199c4888807022600c4484928b115202ac9ae84f729664d943a2865d0ab615a410d83470c72473c29582150b3a271c19589b6868f07dc3df82150b3e0e54071863f0cce244440381130062242494588a926ba13dca5993652b0a14ac28d829d06be0d1c2ce950f081a0cac23c88968b3f167c3068603042a13dc9ee80ab01c64cf4038863f272a16dc0fb87bf280649dc10c96dd2849167e30682150c7e038c3df859d0b3e)))) (q (q (ReplayFast.packedGroup 6 0x60604a800f12ee0da44aa835112ba05e41ae836712b20ccc10a827712be07c41ba821d0432086c0c0895b030641a46c8832c830708541ba82190436060c19a81cc8307086410d8d7f05f236520c0c095001e25dc1b4895506a225740bc835d06ce2564199895f03e208541ba821d04322ddc187896d029a147c0e640958656003c10a80e30002009400b809506ba0d441b480db0302060c4bd898304ee0a9cb7f8875251621a415f93b50f0a265c9f6817527310a9e1b487bd0f862684b79899884b709dc071885310fa0a9a0c1c32b06e226ac007832b012a0d741a88369004a005c06d818103060c0412d887c86035bfca4187bd142a5bcc50c425b842a038c40391d300e25a9a0c1c0b3065602541b48025002e036c10a821b0ad506060be821501c60dd410e821904360c1451f8987140e02cc13b83331a023ccc79581cd0602053418789ea82fb07d40f78986812b003c04a81f503de28cc1ad89a2812b0cac00789d51356156c2b48095143615841a78345068e2a544d1817b13aa02cc519821501c606048e98071030621f440f817c83070864b7f87bd1f9a2a920c0ca95134605ec4ea80b3100220640bec1a909de1b6204ac32b001e275410a80e3000209dc19781790302060c0be89a3152a0d6c519825b012a1ffc402928b10f60a9e15f877f2dfd096e51980011546096c9c2409586b628cc10a827712a6038c107864d286a2a7ca41887510ee4a2c42482bb012a520408682a7006a01441e5409581560f5c04a432f842a09dc071821b06662a0c10a8375043a08640e6814d065e0c3c502432f8432086c197833585f60c048354333842a09dc429886f057e1e149f6432f842a0dd410e821904360cbc834886f065b073417f90b68657003c10a80e3135600041ba821d06ca0d341b383071436268c0fa8179062e2a8c3268a872d2e2a943de96ff10fa07346ce832b0636435a195c21905f60c0483c431782f207d410a80e306ea087410c863f0f824e1c43e8875251621a449f92a704b62a5428e926d0e5e073419688ef029a26bc502425b842a18fca2c8a9f084e096c9e4430786b20d9c51943059b8a26f2181c36513a5003e0078960829f000427b814e83931ca4000841f2a02053e4b984f128b225ba04ac50b0869003e4d58001012a0724007864d0c6248346a5847f2dba1ebc0558a1f060e08540718219070e21f4403810d00e209a2007c1c9012a0a74000840306ca0d340078a2f133a285c0fa87b7070e05e4394887d10ee239c40f8917029e2a44a2c8a9709ee3f1c71f875108d629f20a7c7b7070e21dc48b887d10e61ca42788d37273a4fd494b923b11460caa007c095000207241a68365053a100c10a800f1306281c9c3884510fa21d450a8873251651649538a1312824e72007c7b3042a18fc04a800103920d341b2829d01c6100c1ba821d04321ca4182800f03ea4e1443e887510fe4a2c49f814f132e14740c181cd11de0e4c0a686c9062e26020a7c2150c7e07d49c28875251624fc43f887d0e521ecc0718179029e2a1c10a8375043a08640e688ef07260534364831713f9053e0bc938510ee245c43a886910fa21cc39487b3042a18fc1ba851d09e208b49ce88ef252e015c1c88332801f1ecc10a80e306ea087410782191292261c51f8a2b03de14742788303103e21cc0e6936b260e4e749a48127015a02c419588a510ba20d4007821f00ae053c3458fee865755b45d896ba86071ca43d982150c7e0dd4429886f11e224fca6b86c906065af2182c7b3042a18fc000836528b20c1c182885310de21f4953893f270a28b4213840c860b00041b29459060e085431f80e311ce0cac9c2830514850cae5168a3725390c16000836528b20c1c39487b3042a18fc0718375270a21fc182899902f20cac00181cd072621444ff432b8002516419a430590f624343d9863f084e2114a8883530cd107261ac8095935602541ad950500020854182834503921ecc4e7899d142e07bc05994a928964daa0e4c215072a0caca2c84790392267450b8a97016652a4a25964a8393085431f860d2542072450a4479842a038c2b6855b0ad208642b189cf139a18fc9ca895126790e5610a80e306ea14743938479139e25ec4dc863f03de05ec23d926d072a4a2c3f389df127d0e5610e839488f70874434839592560e5495d4479842a11e49e9817b0c1a5fb450b966b102d11e610a899d14b6260a195c2151522284c4e4863f0c1a0722182c025002e036c3a280010ab615a4272893d14220f5c1fe95050c7102561958095060a29142798a3a886b48041afc1db03a606d2182c32b012a0004182835f0a1651549f58725143e00040fa93f50c0648321cac6a105e90d7e1a78029003e009400b856f19da2822182c09513121d141b6856106e202cc1828a2d14561ed40bd878a860b02cc2b08304812b19740008403004a005c9fb945901b602544de897b139207d43db83871a6e13c4393887d10ee4fd44398917273a4a5c1ca4095a8b24fdc326801f0ac60d7c5058987145607bc059817b09e25fb440b88cd273a0f1c04a8a310f6206f43558a2686bf1d141b6821d043607d43db838710ee245c1af8997086a4de423c81750e4a0d0a23ccd450ea510d63a284f90db10d7e0fa87b706be39649e984ed13210d7e10d8d44865726ac3a28001042a) (q (ReplayFast.packedGroup 6 0x325431e87a903d20d741a88c4d186e52449df8d2d17fa101413a81c88577077c1808b530c5a18dc3d481e90a46149c28c85250a52333c15d8bd706ba0d445a68c95194e328c6578c4d186e05ec31e93870f821cbc696887d10ea524413a887311de2ff4265847d03910c060ef85230a4a0c045a58b4c8603148c29284f709e2329a15dc5252dca077c59a427f8c7a10843df9371250a522a0f2c0e50c7a183498241df83ca075c0b681df05e63b4c1b4819904fe3774697865f05760c042bd825518410c060f287a50626148c2928d631ae2359422c82f9184a30742748c1e83bf34bc18182a7062e13940ef81d7036a06640f287970a46149c3d2852509761bb400281690e36485ca8b888905ea0c049138e670d023852181c2a7062e07943cb85230a4e075c3d2832d242e222419784bb02d21c6ca8b83031af90cbe01f8d7c865b0c5c195c19900090c5e183847108b211bc72b959b1c450c1e6ab845708da351cacd8d38860b148c2938ffa8607534c7114301a42e204c4448919244e1acc35685852b8a35ea15dc5270a4a04942238dca854f075c0f2816c84ff1c5497d427d88da38520cec8e5100a067212dcafb09e62c22118c5250a5255dc649420f8036022a0e4c2d30452360a0dbc1f92f45060e25492ee83031f1c317417d8f461e5432a865101261c720a7c93310e624c44608640825f3e1414f90d481cf187c3148570816b188c31986da812b108c2128cae81271b0c35d857080eb5a5c2e8967f2129013e096845d0871003e2c1846d0e96563c1d34001801e085410c804f00020d641a680748003013c00780e7004a086410d8017000202d4049834506b6260c06d89e1012a51ea05ac00f049e007c10c821b002e2972049c001001e085410c8093053e3fb411589d91a85024e000804f001e009410c821b002e024c1a780db1e2e025679682512829024e10a821900eb281c4ec88bf13d1000602780e7012a0004201821d043627544dc8947069e0d144bd817d137a34dc278817b0f6e276c05893a910fa21dc4398917273a4d244cd894108be37a484f404f8436085400780e700ea009402780170332036c321809506520db410c8093045639b483c831d13a1024e10d821501ce01d4012804f002e066406d86431a9901d6027800f042a086410d8075012609dc8338ff704a24282049c30312f501d600780e7009e024c10a80e303ea01d4055810d100a201c43d825b184e02d2049c215043601c4097822b04a6024a097c2191a0a3fb203ac04f001e085410c821b00ea419c13b88bf1a9901d6027800f042a086c115807501273fdc13b8d4c80eb003c10a822b01ce07d4027809504a20e0443a886906520dfc1b68215043627646a68a0504ee35149da81b713fa13949c9404f801e0d641b2804f130e085410c89d9117e2602027c0e706b20d940be800f042a038c000840306ea083c10c817901260c1c4a4814f015606049b593b1102e207440c800310d22334402882527fe535c086812f04fa013c03a87df113e2764ab689eb273a08ac51583d720fd060651b84f128b228aa0a7c0932dba180c1ac83071416003c0738001043218c45179343145a516451584f113c603a62db909c8127003c127855b0ac603a4b6e8093149903a60bc80e706b20d940be8215012a000405582b301d20c5c551864d0ce648346a585b70f5e1f2c54f8279278a2a9429696ed1b3903a60558179042a039c0718375041e1edc4ed8e0704f221f443a800309f2207c40388690fce068c08693ff29ae04bc019804f04fa051c405894b0fb1039e04a897701ce37241a683650f6e276c4ae895510fa21dc0f8881f122e072430196dd0156053c9b540e781ce02544bb8215004a086c00b895904ee25742b0834f068a25bc4aa80db12be1c9c2788d4513cd039e007824f0432086c074409586ce025400782150432086c1a8836912f6260c13b9067045627644c04095801e009410c801703320d9c1ae835101b6156404a8179147e25744dc89e101ce51ec796880504a208c204ac00f049e085410c821b06ce0d4404a895912ba09dc074d06713b20f2204ac74506ce0d741a88095100e00940cc801701b6003c10a82190436038c073864301d2060c0c08fec83070d9c3a280b510ea4a2c10a80e30432060c15d893f04fe18fc9cb89cf0c5a42220c1c215030308ac6a640e99e2e4ecc79640e7842a038c0128199002e036c007821913722784a3d91d304a63cb204ac0250332005c06d800f042a086443e809501c602d4a3d80b306663cb45038251070102d618283810632369204ac87d10de08544ac895f01ce2572007c215001e02544bb835d06a20da41b3895f12ba25544ac81f102f202d4437887d01cf4da49f640b5812a003c4bb835112ba207c07380b505ae27644ad40e7812a003c4bb836712b208541a8895d04ee087410d909e816b083c04a800f12ee0d9c4ac836912aa086c10e8943004a005c06d835d12be07c410a835112ba09dc0bc818101d2039c0c180b50fc6216c41d87d91056086415383012ace08942a482dd06563d9c17c907486570254007897706ce256410a835112ba09dc10d877321690c0604a800f12ee0d9c4ac821506a2257413b8a58854f086410d8603054a3fac68782f91b3208d20c1cf151e66068c01f812b2f761f647a0882b2e99) (ReplayFast.packedGroup 6 0x1a2422a8fdf08da3f1222ac45508ae3f3a344cfc91fcd1a1691595608ccf02940f5465f8e52206a32dc2af2cd119162c2803f2a3254cc48d88352be5190e16296e68c5f5ee436346198b0208820dbc1b727bd185e0db8e1c8b5706dc2d5460f836e4b0a302c1b712cd17be0db8e5c8bbb06dc2f745d5836e1daa2dfc1b71fb916860db90448b3f06dc3af459d836e185a2b7c1b71a3915ae0db87868ab306dc629454b836e46722a2c1b72fa914d60db96d08a6706dcbfe4529836e5fba293c1b72fb114960db91c68a4706dc9b04521836e602a28fc1b72bb9146e0db87228a3306dc34b450d836e52b2282c1b726650b260db82c8898306dc8e24477836e4b5220fc1b724c910360db8f78872b06dc9084393836e48921b8c1b724d50d1e0db87ac83d706dc0f543358f6259d2197c1790e5206f2183c1f111724c22180c1b72ffa584203dc40500a601ec21642a7836e4f7c1e042318aee0e4c35941df866e0b846ac41d786a21b1a0cdc129033605220e4c54b07a106de6978477008206dc096845d065d06de0db8d491bcd06de28281c908ee160c0208473074a220c0db850d1b5506de44787db0a524b7419a960d054e06dc6eb85270a4a087416a8e6703be38a41f485890462075cade83471b1217d44be85a905ca15c20e4c4770b06010423983a51106223c29492dd066a58342938525098214140e4850d03ae107c73541d7854e149c29282312ada075c2028306839311dc1b8850508ee160c0208473074a221c47f8335072a093c1a39575046217940e4861125ce1974b1841c98a0a130423b8583008211cc1d281b71bae07240cc81b31a0e0c020e4c3472aea180c44288af111a20d423b839d03920fecab982ad0c1a14a496e83352c1a0a9c23b839d2aea0fec11880450cf236e4080840c898311dc2c1804108e60e9444688351aa21304055860308ee0e746ad957507f514361b884768a0b34fc23b4347868e367a260c4770b06010423983a5110e23fc44687fd0a520a9c291808f24720a8c32e80b90202542a19ac39508ee01040db8dd71bba511c44388ff098255d41f4841f066a096423b8579054e365c68585051c090cd6260841f036e375c1f483c7054e11dc0208ddd288e221c47f85790cbe0cd47388d251b4e14163309238866b3774675833508ee01046ee94471112241c37c8ce90d02143219ac4770a0a0dc419a8dfe8a1b06dc6eb84c107d20a9c23b80411bba511c44287dd0af215142df92a90cc21a0c0ef450588ee37742bc9798898336fc6ee839525ba13046c182551ad51306153847700823774a23888d102a220c3ed85452b7a1302265c54f07a113066758405265a0eca1cac3951ac110e62398d16854f13042918527054e12ec721439596d211da153c477073a0a9c21c84311a8211741ca4439854e1bb429385250872111433d8d2f08ee5d44724443988ee06dc6eb85230a4a395c6a3858325ce0104239874508723682153c6ed08ee3b4c1538ddd0cbe15142bc8d2f00825e646ff825928710a9e38a82a68987018413393a6898312841534477836e375c6d983ef0f521e5c33a81b71bae36cc23b83f1117911de6d984c11c8611dcacd8e40898336cc6b392dd0f2e148c29387a50976545c38d44779b664b74ac98e2708ee1304a8b8ddc898312846b38e490f2e149c3d285b70dee1c6463d44afa45a00eca9e44878abe155c2eb447f982608ac5fa447d894e2fc41158c0e88f716844764479ab7a1014ad188928873066428b441f836e0fac6eb440d880a10b21e5c5570ba90f2601a8d0c872b35047248e41298638421c9c8f512290dc62c1957e86a7187c33a4347a90e364a13fc58f04fd0aee15d8895095d0cd6a438dea8667223c45b8cf8865f54e40a3432d854247da18bc2f90d150c1e7338e28860b16a42eb430380823682180c0410fc10aee23b925e84ff17d43b982af0c7109f62538c7c839307246b842318a4e14946f78e671c69077e29385251bf2399c72a41c9a90e358a0dbc1b703be072429185270d8212ea0efc1df060a37420f4c31f1845077e0db86c10391025604a8c9483af37bc6f884051bd906de0e484e50f3e1e5c29385250a521de40db97db07ca008c22381d703be395c22a8e2283bf115c13e41d78f2e1e7c27281c90ef206dc29483ed078e180c31681e90a46075c29281df194e324c654827f023e2bea0efc1df0f2e1e7c27281c90ef218b431b81b7078e14a41f6823103d2148c0eb84eb192a2f5c180809505750c060f4852303ae346405982bb823e2bf2118c60303d2148c0eb8529169a2d0c5a7827f023e2aaa0e4c1df03920c045a941c98a46149438281c909ce13b45ae41c98a4a148c3828b5909e62d5a0dbc1df0a4614940db81c904620aec38284f50c5a331a15dc525167108c627384ed09de2d743168b5a839306dc2918525039213bc27a8c7e839306dc0e481df0a4608c42108b3a8463148c2928529168e139c5a241c99c9211c418341b78c06077c29185250a520c045a9862d057607245a68b43169e108431e81b706ba312a0e4c1df06022d4c31686030a46149429481c909d607cc6498231195218f4bd18c4b0f7e14942938ca1060624444738535094e39b465543038a4a14a4649863d0f7e199a0e4c60303be0c045a985230c5a32bc31b8bd70a4a329c26085290a46))) (q (ReplayFast.packedGroup 6 0x5ffc990825726ea22d4457894702022976150906714be0144129960a928f095cbbe48af8542040408b84c314ba419c52f80432536220c44287db115e10b4201960d10a256f4853809f1cd20f8245aca6904af5b1453897ff053a570c92796c514e20274327930b0b52095cb9c48ad94e20a74b629729008a4c843e380811349095e022894680f3298c28a825d04ae35547764007880a10b445688b5111e1fc4003807894eb17f41a34a71853a5a748e78a710f965fac33a820314fd29c614e91cf112a5a74af496c50e465ffcb37893094df2e1cb968b9294d71f2c60094ed0ce21c6c533c6490125299679382a3200d1b2e6818ddf054a35720b1c37b02c61b2c9154a639ece298c1518ff894c73c6c1508f3494bf5d048854a5d9b1a377c1508d5c94b3029414c8297031a193c94640f581ea0a5252bd6cd2639290e14e95371485292e8078b6921d1290e6c694951a0529062bc8575221528fe0208f88947b1604bcb4a3b8be6480251bc51924a128ce4b68312946325b49e34a2f8a3214a417a4a2d8a3e4c02515d18d23123f0a514d36d07f1289e316836c92e714644b94a258be21d0a511c0a52c2d286e28193ba943310fcae54a1787f6100450ac5032ad5077e17a81df06d9284e3008570940f281c1344a11814a0a62177c57105de46a2507c58913e52836ae185551035282e8dd91a926391c1e3dc87069413160c2c3948520c9263e1a1873b131d281e2d48524940b0c6c5f045458b125f9cbdf876d0ec21512462c2e106d91b7e36f88c494070b141344a018f461e5438e49ff8dd6481a4fece3d245527ee2d3947093470de41a3837186e2268a4fcc2e3235127d6425833d2a6e03b40f549f38bba18e24f5c045013e0b6c789850d09351d063a0962493d317743a149e78f8e19c24f1c6dd04992786319862312d9269606180cf005a0db40c689a48ad315a42ad863893bf48aca1e49db8a664b424eac3db2401274e3e5930293a31e4469149cfa6721d0a4e6c1b707851dbe034824483fb07f40da40af8da202ba3b1c7630edd2726ac581d31391272eb248444939359bc2ae8524938f01941254951803625424e2c7c50a41270e32782b7042a0df43e586db068d26f6237847321a126e6237847320bd26de2378454935f1154239919e934b0b9c1a149a38e7615c24a8c01112a126866b686e70ae126767b4886093332aac5708afd2c9e2c0a4cbc1f726961e0c710499595c22c0418d8ad884b7096c27384e91605264e35c965093235604300498f8e7e15c24c6c2ef06861d04222498795ea108457e498388ba11cc7be49818a6625ee28692d08edf1dbc1a34977836619e24bac4cd07f525ce299813c92df3efc8c0845f22ed25b637486e50ae117ee2fd834692d7024c17a49699be60b324b3c5f50ae125062cc8940867b0cf405295b492cb1d843b6834692c31a6c3a1495f8ca60d3c14c412183aa079c090495d8f321eac338495b8db61c6a4acc0b31655255e2da8f7292ab5944a81495384521e8428c830d0bba15c24a8c01d2519253e3cd87910e35252e690842c929307ec8fc494781e2046496c928d031a1caa4a2c6db0819250e2cc85c18af217024a0c5792bfd24ce104811e9263080c08f49198126594248ace010e3e163c36d48fd82ce05940f548fba51207aa241c6290c3e494400c40bf83b6073c08f809b0c9a50cc339951707ee572c0ca8d5f017e52941b641bf91c6237c46088cd0902120c3c181bf098d06f60bd87270379235e02e94d091ab1ce440548bd9886304c18d8c88917314d401648b19ed22042455cad715e20c6c56f48a99c5e53f2451cac515860c6c56848a1a02a407480c83331e2d227eba3912e913b44bc80b912b1e9e33940d0886b106522660c784de912f51a43c3489583aa079c08f48918b8e039a443d12f202e42a41508870909b2134563486f8e72136a436c7930f4619d2435c03910261fecafe485d9066087a429d44f05e921364268bc290a3429488c484fa03a42bc1509146909b108c5e548478b0a57ca41fd4bd21f120f62c0923b24a6088a41dc8ff1c55196e2fa865a904b00ec5f144af854a12ba411cc3b084a311240dc29710365ffa40ec0bf06d90d4e32483529037212c14b96cb0aba2c142eb4817a69e43ca3d2c7a5102e3dc414f90c4902f0a841528f38901717ec1f044d989b23322404cd730bb21694939480195ba30ac2118c2e8ff32ae42118b8a8feb2b5c2118c0a84cb0c6411582648fe75c4c56f47e995e6319c2118c8a8fc702440d080390ff11f8639c84e08fbf17941c8857d0d02491491d478d86f21e341a34333825a068401c833310160522257c091095d1eb620292128f530ddc3e9851e8f4b3c7c82482a31ff91e7e8028f25054641723cbcf6902d91e3e08f95e9027a46a23c5d15302563efa3c3cbcf178e129c5e5477f89ee13a459c419183220634016476b8c9a5ab23afc4c32fd64be23a9c1fb235e07ac08b81b48ea348343a3c3ed1ba91cde0e993d08e570dec0ab81ea8e47080c07881ea84cb099441f91c28e332e5455c8b9311623c72382d2e30bea0fea378c5892d0114fe3e4850f0a7d1b6627c83348dab2a04169406980d201940f546d38d02013a365c34103d51ab62c38f9e8d4711cc9f04697a62e40fc221447f86fa0dec23f87a08d131b7c25b871c88ab) (q (ReplayFast.packedGroup 6 0x22d63da93448907256c35d8482904313a469d40198f9637d400c858f0e351dbe238896e81df5414077475f86da046617093c681df046405d875f2d3e50cc14e80070c5a033c1b6837907ea53e41f68dd5019a187c10196c503d61c8c077966f0ea327443a8475f823204722a5c9cf06d90cf629486c685df152ca38857082434b4427141198176001cb62829d0c5a0bbc0228119022e030c040875f043254547b4812103d60cf4167475f8102001c1fa94f907da375402289d10c5a5b1414e930b291254143a8c9a5042a276452289ab13de28d450f822b01d51c9632795c08d5b48d4016850d23bd0bbeb4e8007040657a45218723010a020405d8df52d8a529435682ef0edd1ab605d8df524e60a74b4e8007040657a4521872313ea5b14a4d941486033d6c811829f21690bbe10c80070c5a0a74189918f05c203b46af836c82430214a8283e10e5502ee00386032d8a0a7432e81010b1219b4335812105de0474a19969f07da033c1fa862d0c3e1d4445a94f9124e086c10c821d042a5aac66183430e4a29144d589ef13122944732822b01750bbe09085c5000e19ac3368589053a0bbc1f98119022e1d7c1f680cf07ea187c3a893672c0622d41bc9389124e08744eb83011042441c870901d1f625d7c35649278db61e3245ad4ab06d922be80b910122523eac71b87a9a02e420412890ee85df001c33694ab000e187c3af88952d3a57a409085c50cd619b42c4829d040624c40428723270603b4b37951705de1ea440ed6c518c626aa3d4c61f0db6039c8dd83470d361a6409e42ef81da5bcc1b682ef0ac23942090c007103a048205dd07f20fa02ec83341218f520a743af96c5115e5a7c10181210a6a033499091f2915f080c022811726420f8406780c306da3da41bc81ea915b4284877907921da29f487547a9800e1ea440ec66d29551ea63af8007112a5a7408e96c50f5220742f88d6926421d4c285834f0e85207600396c50cda225451647a9800e5b143af866d112a162414e836d145a1cec19d87a890373d24808829f21451ea636382f48ebf18b4003c0070ce51d0625b96e0878b2c64588831b162501ae313831524d201ac04f8dd50789191e1b682e1068510be21795f6885b010c2cd842c8a370a841528f3e89a7546c38d442d84aa17021f0c081235e095e0c8836c8413154c2af86c6817f0f842698400800f001c2e280bf04121934bd88a56817f57ac00397eb0b96171414e8a71017e027c9b682090f3a19243a040bf817e001cbf5829d14e2197408082092d22404c80a8ff7017629a2129c033037502fe00397eb14e25b140808253017e110c12b83e704125e142164257817e001c2e58dd5259a00448f480bf1baa583400397eb2d8a110c1298101085908265828006817f094c12b87a9017e57ac00397eb0b9617143e5829d2d8a29c432e81012e52446485986752866192406780c30176448c1f395cb07d610b426f82090c8d02feaf580070b961f2c14e96c514e2011408c81170ebe42cc6ef9119211219d453e9123013e572c1f580cf017e1414a5292350a351ea600397eb0b960a74b628a71013a206a12bd12f04a7001cbf58a712d8a040412b87cb241a4b3400d804d0022583422182a10b960a745068ec320ce094c8f4960b2145095e15080072fd6172c2e287cb053a5b1453895eb04ae1ea4456809f26da086410491fd11aa1484ae590952866033c1f584df103a1a741a148ad82020a7453882a104ae1ea41f3930b26da297414e930b26da5dea3d4c2a104ae001c3e5829d14e2197408086752fd65a444288ec314d2429c01a807b04ba50aa12bd5eb000e172c2e287cb053a5b14538865d02021d7cb9486752fd61924b48885120ce29a412b90a7013e1d06ae583eb019e02fc26f94a50c8f513c28dc741103910b6885897f1dcd02ee202842d017655b212bd5bd080a252a003d6c514e219746b4932104ae4dd4323804926a60fc42c69517019e0f9ca7c85d925f242542d28927000e146c3d490091fea412453e904c8f531ea40618101115a49a4a4d909322ca29f48b648ad806a41d486290c704a601ea3d4d0b31d823bc453e8ef68a3746cc77d90c916e22c545c9827709ee2e0428d8b98800f5b14323858d25f229c41f894f926a657ac1f380cf2a2e095c32e8101000e3ffc45a8ff71fda21444a39014800f0a842c087a92eae41c4836906f00a6001a3d4cecd1d923b4476585e5080a2ccc45684f718c1191e45790212d8a095c9ba87a90b5208243238a5e841308249944647916a1ea412b93752d8a4e9c02684432bd64be42c584c314e222bc32e81011ade282a075c0eb0c8e291a505ceaf1d4a3af476385e714163adc1f58eb1080a30ec53fcb8b063e31923d4c8af0f52408253ec5ed128d22b6bd5842c8f535b1453888af1aba22d412b93211ad21974b948ff714be3fb42f388ad124e08243d4864d212a162c8118a0b109e0fac80a894710a25834bb44a0b8afe11b43a597b2928f025c20295a52b7922b612b8a5f115e3fb408088ad2efa01446b748af915e095c9ba96c5274e007400d80112642282a457c947115e095c0808a5f12ff25fc844494784ae4dd44a384c32ef9251e12b977d2a0a22b612b96c5285622b4a4d86750f4649ca457c25726ea5b1499088af274e004400d801d141522be32e8a712d8a) (ReplayFast.packedGroup 6 0x4cc4ae49af9bea039c2dac64b0b6911564d7845508e226da651c7cd19f91e663d387990e3532865b18bcf0b7a2f3264ac58f0bba1d6431c4c938af65032631c2cf2c0d268626c89a098a70cdc8e74c518f8a1c6a47cc579258e00f447c43558c6e0ad41aa9570986f43cc8748b5988d23e922fdcb59282d17de2fb85fa96af0a745ab4c2b8a06111a4e0c4191382105a611d17b19a9307673195530caa2952607c2552115302620c8417292e074c0f096f496bb2d745654b7b80862dea600c7c512b50d061a0959705e12b5e1458ad697fb17f43024bf1a6ae4b248484be38dc22962588c04316211c162ae85550e092f8637493aa97bb48ac421861297b32e645c08b930cbe2c525dcc55d0aaa175a5d9c0931401231646282f4976315545f34baba3323f8423991c0974313d42798b4096f700ec01f8f0a96ef3eac238913096bb2f5c2138bd896b725d42004b59a48e56aa4dac9b505692d5e9b691ce9437286c20043cb8abe0f2a5aad0fb1f4a11cc8744b539c062cea5a7d14508c7097c80e4187830e118c882846d2279118e2338463220d2d3669e88bb08d645225a5cd8d1b6a29f46dd4b4980763c225a2d085228a095480e4b438aae18e258cd76d227e43dc37b90fa95632d24558842316b52c4e8f1841c962300f478b4b0589aa133c1fc4a2d945a553c87e90ff20f6440453e90a2859f5454030951301e20b3a56bc2410ae12b468788f4721da43d41998fa4958743a4552d54f201d1e363e5878c84a7117c129414f89da053a4ddc42113752a8e0e9839a80ab0e3c02a422d83e208b2384c70917b909963c9826492ef0ab44bb49c985862722448c9a91121066e01c819a865b16041964a9faa0e4ac254dc6eb24152a5e38491a4952b1c247c84a9183e64b12391c37d0e452a360ab92d283071eec0c140e781ce26a64d480008e131c240004477845211da541c1ef275108b628e822c8377117c0dd4a7189de414a52ec2a516a92966b49918e94af43a4807962f21f529460da8646948f3e247d0829f1e1129169158241289d28de808910b054a3d2251acf891f6a0a947844a339b4620443af497f92fe3ee4229915c945b404c80a8fed202e29f47fb49b1800e00044d84a13a0f6094480841e983d2302418e8c5092ff113c2348fba8e0b159438249559e6e25fa45fd49b285622fc5b140bf817e0fea08ac11505e9083e009820e800f001c0688954934b28cc10c830e92ab2694b4e8a1312aa21b41894a1f856a283414d4a1392aa087400382e30ead26de22c89b7232d283619b82b494171f2c10e866b146d27d65d08b7b171127be2c0925a92bb04dc0f5495592aa0344003495592aa25724f5cbe3283248ea4aac9552a2e001c4d282b512aa25f498589b493d31f2c38d42ef82b251a43d382ee939f11fc5c949b5869a55c41fd49b3988e12a461e46ad8f561ab24d8d095142511f623e822b97f208ac60b49afa33e26bc8c884549353001c0689710934b18c400349a18a1a16fa4aed6d7000d255636b800692632f3c5dd831b1769001eb62800691731744726861d1c9a1f1c4ae94ed1802255426086b8912f42541a3481793420d1a035c7cb1801001e003806b16c51d1e5e581ff17751cae32797a880d701acb61426584321e6c4b6841e80d702140408203049e01ac40b826509865ffcbfa937501e229643954265849e01aca8a8219010a020413281570e8e225c9ba80f10e4602948f08191235e065cada813729da0c4a44bc26500d6086412793ab0aba154c5188157040602040429515112e1cac49881371171225e12793ab0dd20864076918e8e8f080ca188265849e01ac39297cd040602043a38817294a001c125894704ca16c40b2889721e5205e127806b0e4a545404280810f96052c2e284c32fea368c9ba87230a4217f452c47478e8e6002132c24f2a2a0214040824b048a15749ba8a590e4501ae003930b00d61e8c4d2406b80d60994a7a406b80d60996a52930b000e22fc0b2824f213a202418a858910d901ae40b909d0102099403592cd049e5ffc99080070f0e225c3c991db076101aea52824f2642545c98580850102080c00395eb270626a4209848f0b4e12240358901256a251c5d5907893534c840798dd52bd64e0c20993510f261e644f549a5a94a49cc45f4747a7061d1c3394265a61601c412780072d6235cc736909d0b6e099245fcbb5175222fc5dd498980d209224bfd1052aae406a0c4c18b031125e65e28bcb09522f3a0c4c1dd199206244f443838f7a0e0a4a6c50d0895225e250889692971cac05391ba928f2ecc5e08319177106461bc8190924f0fac300491988863ef240ec6eb0975095e944825684cb2eec5b18ba9179609945da47cf97765cb45e5461d8c3a1b74354478f8c92192c48c42478452091c23bc7a108ed1dfe35587ce8ea32f445dd8b1d1a6e2f222b0c94d0efe2d042758c8489072e645c984f7162906460c888fc8667116419940ef88923e6a05dc58f0d8d001e07787cb2956001a012c4f71669007eb4e878e800f03bc05d80070c065b1414e862d2d62120c10c801f267626cc4da89a903f252641b689790ac213dc72c89b0803f001c31696b1040640ec00f80250ac6086c00b829d2aa657ac40e836d0ac25f6c003862d2d8a0a7428b87512f95120e00380bb01de187c3e586290905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c489e4b7796ee44aa6e2c41b08863712701c333224d37fe6d291e324012cce5538b3d084a2cca6fdcdfb007200fc7904dfb9f1a00ec7864df99dc604247aa4df3a26a3ec422f91489be347d47ab452f847246aa12dc25b0a5d37be898912b08ae449a6f6ca4d1355365e6cb8a93208e15dc82149a1891a122c4d04deb9b4a10726f3c45d2031377e7c48b691f4d377622e910093ab00b46d289d49baf31bc2de8c709bab1abc1104dd19b4a0b6c20c4c09952a5582585cf892aae3e9a583c7cd266d2a569ab8a9495fb5f2407c80fd077d2a5654a98010aa658b2540d57118110b2e54082ca8a5f2bf458584ed160d06760ce852e80ff042403f4dcb98e22e342de8c6e9b9300dc0208e8e97372e6c6394dc58832105c07d97909b7f563487e4dbda04656348864a95a6ae600454a9623059536ee80b912d04c23b726dcc5611b6b4074ac691069b6740748a282611dc536ae5fa935518c1369e55c8b95084e2e4a6d2c0f726c52aa6032841c884310845544da1967e129459b4d9f8f225c026cbca930b0a15ec8d14d9195e6323c2128c669aff31cc59a84f118d52e6e2748c6a902f056424d8793102d2e265cf81ff1711205e3cd87a3102d2d1e09c91be955f2ac45578425168d1e9e3cd87a30f4e205a169d49723b20b4a534cb9b0c2922fe7f483c5a3263f6c22d8fca80f30f1403c8741800e00043c7814a80f30f142e8816f00f20d9c2a884b9094254141b288be80f3001c1e285d100f25414335816f0e2a12e425b84a10b8a1544316874114d217cc6bf8a4316c535fe50582f494d30fb43a0c067082e365203cca69078a17440b787150f9619d490692570e820fec9b6855100f22d8a534c3c50ba205bc25c87cb000e154433a920d24ae2d8c3fc969114d1138e39c84e29ab7153c30843c582de0f14ac481fb25be1cdc8fc8d7e995703540da49f5a56a07a24c1c9831ed63dba0f4c1e913e92026632831b1815170600d95b489c32cec2118b32878b202436b83c4885b35eca4d43c59012001c00086730c52187c6bd880909c2170440482712a0a1384003865d26760f147968f491eae10b478b41b79956006c00e81b69a772c9418d8b3e878b251c55a80b3078932c669d8b6289c3365c3168d97101209c4a82933b1b2202ac4e883ed25be13846ad4c4d989a307c18d8cb09b3b31b4b968c3c9b2f20243394d95970e2e645c98ab924e22e2a6c9d33b0ff1364640496a4993f327c4804d8985f241ea6c1c207240535fe9fb84ba9afb150425d4d7b92da49ca6bbd5051a472e1c5cb8b7917322c540578b8c901320243188737241226d4134880902de1284003800106ce1544a8280c901ae03647b48169040e22fe5c384832c69202613485512a0a1cdc90488bf1a461624404949b1495348e134855107f635dc5ab8ac2917f09a4a82873724125ffcae188bf0cd6162433683ed10123f5469148bf84d2541439b920910da49cc45f4d77aa0a21b41fd927316ae42fa333c0a10ccd350e2a392530c31349600a96128a2b10046a183fa80f314545ed87a500f200dcabc87f1111a505c69283a281ab03540638f689ae31be42bb825295f74a3c15383c10036065a555caab15f613c45814a6188da1d2c5304d6b83ea5bb26b3d28324a9175624585d49acb038c9e7495992b22b7a1ccc7b5276e0e626b1c5e719b5298653083a69ac33c240848faa9abf2da478b45c1aeb619746af85c09433001c0008a192129357e87490791c2643da2e0c5c11ec934462f38d108fe71fcc6214b9ba4620e8a2e0ce7d1eba00dc797859b1eca17047ae4abb97462e245cf8abb24e22e6a5b0cb612e5a2d9a530d23114c126de4db90e89ab72e4458a8b871a6e2e6266dc58119b6089a6acc5290879355e06b804a9aab193c54f4d4f98860c7c6444d4da5f220226a4cae718da108c62d4d478bca4ba2033c06709f5350e1eb851680d3007403446f7a2d61bdc8b74947928e42fa6a0c55116c5144e1938513044934f62e28a67140134ee55c80b3162934e65ca860d1731262623b89889a17600468547f98ff22e4a697c15928d651c41254d258b060d5a67cc21b19f1348ea4d88ac957f0144a754ab5956a2afa39fc73f0c0134868018f230546415a4d0c9a103d5347620e80fb274d346680b8edd04ba43ba68bd2bf21dd33ee67d8fb908d6458a687c51f0ae134364b683149a17189c1de95cf0b5e0c52169c65901fa0b4a683c5a91aed01a600d819700d133e667c80929a0b16341824d03802647a2680cee71d4e0a9473c43579e520d5c8054cfd8af215fc8c14cfb88ce11a47e04cf98bf217f41ca46b782660bc20dbc197036d1ac635b85490d6133b630687b327a533ae1ec83f699cb01a49d34499a43e476424b84990b6258a266ac63f26c9333e2c696809997478c20b4c59ae6a0e1462c8cca999b4b2420d4b438aca2d0a664cc470b7a3112655ccab0785331e6248c4309d231020bfc43302fd2d6e27384f3190929ce5398b5a998b06844354cc38f6a382264ecf972efd2c3612a822095ef2c3457b8b0b084a327257bc421084e2bda4abd23f12ad32f62248454995f10848db4b7b96f6089a655d2ad0b5506c60d881ad03d532a658c8b96994f063c2714c9f8eba147a0d7c6611f6906ae0d781ab03d52c365868ccd0846327a4dbd3db201d257602093228267) (ReplayFast.packedGroup 6 0x5a74af49527022e12840038355097239b42ac80c301a25a7410195e92a4e0d5473684b9022e1b9e2508a6e86ab045c4d588b30dce030c0688203023e03b4b4e811709421d5c1aa87192fba4f947278d228e330344b4e8007020212ec38c894d0f46354a1aac8b301860344101811f01da047408b8e632d9a122425a8b8d129a4ad4104850906a922ce06180d10406047c076811d010a24ca373c1171356030c08b80d1023a080c08f808501da24ccb4e84a10eae1b9cbee93e51a46080c72746e781861d5c003811701a20474101811f116603b4042808109764a3c4a68441003e5d9c3cd86e7194e394c1ee8a1e929b0d9c7284933875656cc5d848b38bb6398cb6684891f5644b42a991271b960eac6ee479986de1f04b4543558c6e0d541ff4569981a0c6461e455996a65cbc5c6930d172506461df83bd00225c3208dcb15167e16f459e4117822e078497e41178236030e00396c30102021404480c30972045c0c880dd01da03c45f18e6d16c62eec5e68bcb175249bc5da43e1a56a112417a41d79f32094464e411781865b0c0c88e6d02ca080c0f3811701e603c425c8089010a0204250800703ae2c843878bb92cde473cbb8896527cd075e07889f904890646101811f0156030cb6181650322545c38a82170a6a0bd410e813323750646b6180891bda5b0c101811f0156030c0eb821711fa05d40b285351cda12e40428081032246ec2ac82cf213a390a0ebce6d010a02041f9951b07e212b44a787992f8a156c12b88fc81875b0c0b28089010a080c00385db12660e240eb8ca1134e030c8d480f121ee393c4a341d7926612d4b6180850102030c08b8389000e536c1b681d704360de62b491ce83af46a407880ed03b6080c2b682e7003e0bd44c68ecd03ad030e4998e610156080c061821727460de410e88b305e90de610189332d8602149d188fd07120f82061c9331cc25b0c1c482032a3612b406193a30ab646ec1bc813305e924ce00396c30112176c0b284bb12962f5c4998ca11d920d745e2909d163e2dac5878b6716be2db40f986d12975252e0448085040608644a580f12352226ca8996f91c99252e0449515043202048f0894b049647642af85b1129a127a4a5c0892a2a0864101922b19be04cc4a5933e9413176c0f48b8d1bae43da499d6c3000e02242ed84a1213a33341ae893301e632ba499d6c3199a0d741bb80070112176c84e84a1126623f4055817514113336b61808917ae3334a4d8dac999b001cb6180890bb642742508ccd01e6395a769d5b323d2473c766c5552cdd333600396c30112176c84e81650406047c47e80ab02ea390a169cccd05a5253610191e112993b260038ca117ae251c87b4cdf99be48aa590d09d1cad281e5038272963f2c7c27a84f316410de61bc836c9d8f30f46068b352e7a31c2761cc3d181a0c6c6384c9b9922312418d8c1897bf2f145da8bbb179e2c740578bd094132e4c5cc8c9b162905ce5048172963f2f7c27c8b1e9a7342f481a82a122fd32be69c8cae9d8359fcb0c91e2995f2c545ca8b8b172607cc6574ea5adaa5ab2738d16111e63efa735cc452e5a321a734c2290f42480c96f85249ccf1c542ed4bd78c4e35cc25d498f85e6263a5decbd72e5a2ef262bcb3b2e5a2caa598cc571661390e04489ab162a2e4c5c391e11c864f62066c0c3019a3da272ecd3916c522be0038101115e427438c4c1daaa630742b182da9caf5e945374e558ac236ca727c2e31c9927e64fc8e4d861e0c4c2d8932893f308744fc4e49852a1574b0f4c95a13a2d8a5a3cb4707fd29963cd879119292936a1e826e934f29344d34a11942241842be9062942315ec2bb857520c91cf6a7292c905321cf426d451b9f06299428d8f82868307ac0998340859f0224a8992d9059e1c8c2ae8a109c872e442758b149c83078409e8da49c7f0a847a14e21a202388489448c7918e40442bd91089c7b581480f4e358f96376a717c23728c9357e6af8f48959300040168ac901b538a69f0901a9c4f441c9f0901c859b4d644e382cc9bb7376c33b4e23813203fa5a5c7a11696370a710c4691f55380e7a7911d1f56380c8954df988b2457257bcaf70d560252586cb0d1af532d6896901704be43ba64cc4770499113e2278f8e955b13b4556424384862962271c2092a86138a086c1f529b204325e9cdf922552c364a98a3095ff1b6c4f4442188420252567c7ef001601f2566cc991602109465a4827a34e3be4827882723612b26944813c956313a497241e58f660792524c57b16190d060528340931b11244c646cb94861b2a4e4c1db139101ae2b1806a858f17e416349678436259a4cec001000e292244ec89f113915b62b6899c8a3b147497b4019803219ca4a5c2031295257e4af96ca837b13c40de4953843a254a0f2c42503c929165228626931b04e44c64987999610641758da4812b2bfc04a8986955f2b3c5648acd084a2f4a210c42109f22bda210cab1155e109c5588421155d38767888f8108be3dea04ac4270129386680b8b6922011b5611b86d49c2b1be49734e139eba4f8478d42c7858e59ba0afc55f0dca057a708d17b24091e9e3c987a696a3532c9768550964f2c9c5a8831b1659381e0ab896d92da487237bc6f722d11eae0f387ab2401381690084190caa0f0a5a6c0610fa922ee5a688bb2286)) (q (ReplayFast.packedGroup 6 0x19ac33681dd01560fcc10b8a2e83bb0a3400380010b8e16242b8866b0cda07ec0da81dd145d0ec6043804a851b001c00085c70b120a342e8866b0cda062425d932f0762268c513428d8cda1502067c28d019d1a1691589530c4d0ece2c7806d0b660f0c24783c12ac6086438985dd0ae21a3c3498d6d0cb21a120e4c88f0fb6014c20281c907652cbe3488084938f078418989c6941f1f2c38e472da03a3d54152914685b31cb416c943a93f708fc6bd423d8b125efc11e85d2939f5b8c2c586912129262e3e8932a88c311842378469227911867d784611f61113e2278e389213000406a487195fa525a379c417058e106230dc9ad10e108f638b870f141d06565ff8cb3196e33cc5814193832a064c11e418f831e112a2e0d0370cc240c20f3d38f000618343dc863f0e52079c379898a83cf1ca43dc950f121224ac33286f90e9d057e172815e837f128c21984e7037e3f1a05ec6811b0900ee91688330ff620ac447803b0bca02441e99397017a12f4adb4189831219ac33681e705df28bc44841898c62001c0f3861f08fe19b43358001031249442948e4a8313001c0b7813d03ce187c23f862d06fa19b43358589000235a47ea833d05de4b44296879b0312083c7cd8bc5067e42b20c4c20f008a51dc045818903f61412253caf115d2129c576452d98ee3fea23fc66d0b12001c00083930a3e363c2ec447dafea1704683437daa2e05ba0f3c631165e370c33681d50c363734335800706fa17140f3847d0f56273c29683e91ba511f6b01816e83cf370ca9b81e7083a1fe423f847d0a5a374a23ec3e916950df6597866d03aa186c6e687a103c60dec1be930113f65d8423e847e965f19b40ea861b1b9a174431895371b1a25e45978d5d053e085a597cdcd12f20fcc3654b218b2612b258fc25d02892c3e2c59594960b176c97c80789553161401a825d044929a609d869d09124b42508c01f2f0127e612895f293bb099c4e2c0611357011404549a780c2022a4c6c7fb249125fe2bf8a6892af554caaa8dce814f029c47e494d808a587410788dd0a45252e3948e648eb7162c38a875b087908f6016823d05e11d6e3b3875b0a52343a467c9a5049601e2380c7bd0e011de63bc88cf0e661cc46694933810a07aa467c94f0ef1184e68586128d5f00ecaa482ce835316143578224820b070408281a8916737dc37e86fb20c5113e4598469089d22ce81e84531f1522be2c5834725060cf244ad4652fed208e4118ade8f2f08a4a324021938a1cc43998cd300410a0e2f382828eaf167c1fc4753a6f657b2391d71f16f91c6615795b08e0f16146ea462fa02e4f8488045ab85f208ba2add03527b645822acc58b0c5d152e88693db2045141ea8f8a4c88774794087442f8036004c045c01f01150f56968813502d90de62e8831d9ff6128463b42cf8076088a146caf101662cfa105c5eb098a10ec8f883d484075584554824c83fb2f3456384271795071e5b4910882a7316c2128ae6827b005400e808a81ff017407f411f83b6390208ec37306de301a08bcf171cf209847ab40f397322e342768b9081e32cbc59840cf967e311c6418d371921030e8d98f75054a413a044c6ab1b790216246897a81031de49758956803f020406788950102033c10191d10102001cb62801f13ba04748d780850bb62ee4243820302ca23f425b870f0ea61c8ca9391a91d4a39b42ce8763153a04f419d83650a95007e04080cf2d86080c040808506d20d6c1b28089000e5a74af480c302da07f4079811705e6007c0788507096a4eba078d6c30102080c1a7969d06ca022408f80f106b605b4079811705e63934167856f06d2001c0a986c30e1a1c4c64a89f3239d054e0038e0b239e3b22079c4a1000e0224101811f01e203cc04280811da6071c02f8b6516c1045e101969d000e5b0c0448081010a0d9408f8369018646a41a782f505c604ec16780cda56a42745c640c384360de44d340818102045c003808913ba030c101816d019a030c82840c182a605b2040c20b0406045c040808501860adc10a879700460304044943101e2318c08f8e45051a493a060c2b7042a0304951420b822e030c101816d04160eac2ad80cd2d39082e08b80890406030ca18951302da05640a981e10e0e0204003820b2862544c0b6815902a60c7421795a10b5615642a1835d1ff6382c7f98e5d119d10be07782f4863b2e346388c0d063a10ba105c20b1c5a047c60e88ae8e0f045c04480850186080c6f68797011237b401187568b5705b4a1881592a26526cad0842f0ab325fc660442f971a2fbc6e58f6d18190d561878be1278d08ae6b99656822f030c0b741018b560f0a076c5811421034697887068187030c10180d12546225406180d1022e080c003811d2d3a57a408f8081010a549c0768355020212e40e3894d085e08ac84e87152eee3a942ce8b05256908ae101811f01da04740428081045510be2178ce50f5110bebd6822b97c6544a0e3d517116504061aa80c301a2080cb4e811d022e128400385db0ab21c6429597dd1166040472682e3043a1d5a080c0070bb6047408095131412434c87490f71f4a3d1c83c8579085e046c6648473033e071c11548b384060eac84e855326511c6600381170bb6030c068811d2d3a12ec4a5909c8ab3001c08b85db19690d5606180d10406) (q (ReplayFast.packedGroup 6 0x81c02b93fd09ca31dc25a87d12de6007c178800303c602c63db80b083c7054c61e40b182f64de45e240038e4e02c40018b0115aa2be45658ae10f621b3c0f895ed1a6e4fd443e88750546180c439928b11de4e74a08863b078e2bd40f1866e85e3054c05881c3040e015c9fe84e518ee12d432e96f3003e000c14e8d4b0c760dd45808ae103e20bc21bac00303de30f463882f18f621c9caf693f510fa21d443b887311de245c9ce97190d9e1b344cd8a6d0fbd08b632681e380ce457a0e1c05f1669054ea828057803e070c75f805718de21c40a941c380be2cd4a6d8c73038657b461e41c38292015c1168c6f0386078a116c877122e21f4439881f10ea5bcc00f800302f61c9c278939b2e325fb41e3841b159a1ec40f18a7b189e325c1b7899b080e51bc47786cd0fbd078e00f815280af015c0a440b186de0dd45f54057ade6536c02f801f18e62fbc59a8c71147231bc071863f03de1ec40a9842528b235fc635817b19da2f141ac8c3d045a4e1c69b8e59150621f443a80b1024e21cc945939b127e015c0f14149803e2b9a039cf4f1f5644ac0d085851a0e2234af8910107a644bc2c883e5223a380c1c8809100e6049409590db0d3a1f8c14e89ad12ce0cdc32d82f10cae09044b44073807e08446c581491b02203c03987f687a71d2c35a4393a02e3eac35083f32b660fbc7a783e50022004c00a912b16ee447470180911a0e22941c9854f0cf60f4c25e844a8727246c2c2803f04221acc37683930bbe17b485482af05320ca419b8de921b50e4e0ea88a5072220a41e883d30b2e100c25e83c108962a1434c8695072635e2683c1a1102a001235ac5850d4248b49cb88310a9e179448386b5223a0f8c5bb4b7988be5672584c00720012a168968599222115ee2c0857b22950b1e0ea829d239e0b1c51188fc8e4b093c392909c8f432a2c41889070df211c43a586b08d971be47db437b9062241c05e40ad815a1f6210bc585159d078e1c880912b5107566d6837b1bb2085c0f181d52a2e05a21bdc21703c60754542837b1b5234acaa08dc71bc615dc37c80bd123620d45458d5c86f70b54ac482f52a36085e6d782170f4236b412c85b704520dec6ae826b1a5605146e395411b520be45bc43b18106021c01642179bb2085c0558d2b1b5e3574365962f2aae55346f183b1161255146e94ce58256050a666c4892b4133063e5931e996f369420c4caf9eb204248974c9f83423c0a64ad13102123d6a631c661229d240e4358902833b109c3df819c961336bc2348dcc88f70e3c23d4ab395562acc2778b08858318fc1604c5b95460b4262cc55f20b6092a60ecdc52a15269e02389a6981b0eac2a9955497ff007400a808a959f00fc4239523159e20ca5f1c25d2a452f86a91800b00ed2f7e0958683262924560c4891496cf27945b349d993b2381a372c6e52df52f663e8920c912f001c00082290f421f1c44b4bd78496157c10c85531c22091257dc55f15f529ce50d8a729763470c62c4987843a261a5a8c24f16a12db60228dd08bab17544ed47b58ed2327a28ec7b50a3928663268a1880cf169c0334ad784362b5a5b5c57107ba26c25b3c6e1240d278e3e687211946278a4a5c4f72806252c94c88e10c0609d440c92a505692d9633b8b6183ba19d25afc5d10f1d2d5e2db827296a70d3c6144b4b8cce0a5a598c88d1bd220d480690e51aa23d1252ac0ff0d5928be70e8a2f1f6e11647be4a2f88ae11c478747bb88ae3a723d5c48f15f91d5ebde82728b3f2d5c1fd45639fc647a229bcee5021244b2288c1fb27790eee1dd87bb0f7a310a1ddcc890f86311a0dbcc43084e3112090c655082e0eec2d385b314aa048413587d4824306dc598859f0caa480407b81db082e0edc2d783bb0b4e16cc52a87ab0ac6157c2ae855316961d5c31b8a2f07f22d4c38f895b0a6e253c1fc85170a2204825a9c1b72de62d4a116cc6b18e630f41168b3496a7195490081e103a605b40db8b311696154c2ae86550f56295420b85af240203dc2cf87570c6e16cc2d383bb145e0fe428b86a109421c4c933826b213a2f623abd4770eae18e25a5c1b70caa105c1db83bb0b4e38d22cfc655082e0eec59881b724020edc2d785a70b661eac71a8a2f03a6076c2ae8553036a167c1b286389663195420b83bb0b4e16cc517855307560fea0dbc1b70caa48040f081d3082e0edc25d816c836f195420b83bb0b4e16cc2a983ab036e28bc1fd41b78aa6195420b83bb0756169c2d981b707f228be022826b011506de32a920103c2074c0db853702d906de2af8655082e0edca2c84450aa648040e993a30d8e15742d981e10ac629541d581b71a1a18c42d3927b0a2237fc04392b514111446135813c836f154c32a8a55082e0eac90080f7145e074c1db85af0f5615741fd945907f24e8c288863904121f441a381b714870cec17a4a2f80be51da513c2f52c5654fa4d1c047011525ce2ce816e916b2544045489197ce0a5a274c26b08ee5c12177c3c30839077617783f503b90ec66848d2a86ef5fcca9642ef83ba0fbc1d8889103ba0fa4335866d000e000417792010f56076c0f089731b490bbe3168631031212842e884e927ee0bbc1bb837b14862f7a274c631000e0bbc521884d1b850bbe336866b05dd0a3639384e91169077630f8631000e00042e385890ae2) (ReplayFast.packedGroup 6 0x10f43468e0f0b16550c94981dd0b8e001ca8293c71d86472456a82671cbe020cbb3808719f20b1c4988a17056933e60b2821b07d60264516829d15912b56327864d00f22b54c0082072ecd32ee807858121ea20fc2008f47059e0eac4198fa51a2e1fec9074ae38e2a2b8c65d8d790eb5338e04e947699930f6466548d191a24e049c244e189c22a9a124c4770491329e7fd9732993f20a49694c97800e000484a4c4f856e08548bd4c0fa8c20a4a5fecca103fa44b2543c0d502d90c1e543830697d72a1c98d4bb3950e5a3a49bca872a1d073654381cc8fcf2a1c3f348f1950e24da477ca8711e11da654388ee8ebb1da43ae8346947f2ecc51f90109767010c01f8fa6931307ec0da95cd03b620a496f47798f8a1de20b5d5cd03f605ac0da81db10510b261648988974318b4a85489987fe4b248e740b189be076496f80b1010e2262584cb0910992d9e0388af896bb4f3c0e09378969700946458b3b09f231b2012cba1004a31ca00cc2b100321c540c44019800e000400c86bb05612cbe0d5836c85630ac4379d65102950ac60c4866b0f961c3c2ee8007000217143c689ad056217441f98fd7059a347c3798078960304b422c952295f7277c6044af9894205ba1cad1d50b165f9c1ca85708133026404d88fc95eb271484e492f90fe57b21cac5f1072923d6268892e910b160caf192f3110a153447a40a783ba11fa051c0a3014d25ce1e1841112e52b567348078959b07d488d439b83f60e6a414c01f0002021c0418828959707bc0de4ac5808a05ba55dc15910212abe09982f49327264c4a246b78c1a4d721c6c5810719115e6f986b71f5a115c7db4a9f91fe48f2546d2eb0d512a0e44e8faa94f700447024a759d42327c74547bb9e0a3edc3dd8e9e94db2c740f881ef15892996ab7803519c51ade6f9845908e244ea129cedd22623eac80b91270b0a094a0eac1d50d6d28e60ea8b2e847b075411e40a783aa029a333c1d50ccd1d6e0ea875a88ff075423f48af83aa22ba4a6c1d5129904060ea8100810b07540424a0783aa281a1a0c1d5068126860ea89a0902f075440b45d583aa1752505c1d515f51ed60ea87b4940707546ac498983aa26224edc1d513b501a60ea806893e7075467c413383aa04ca0d8c1d5036127a60ea89f2939b0754532497b83aa25ea0d5c1d5035517de0ea85f6935b0754505496583aa259219ec1d506791d8e0ea8762931f07544e648fd83aa23f22a2c1d50a8925260ea8948928b07544a242a783aa0a9a307c1d50c1d18160ea86048bdf07542f745dd83aa17722dfc1d50b7d16760ea859c8adf07542b7453583aa14d2299c1d50a6514a60ea85288a4f0754293452583aa1492291c1d50a4526060ea921a92e707548fc451f83aa147a28cc1d50a3114360ea850c8a0b075428244c183aa13021cac1d507290d1e0ea834683d707540f5496983aa26024b3c4272e59257e285967892a71f44281854092672b9c5e280b3166924be0ea89328e6b07543e387350a3d1f8e03189aa8c2f075416286168ca735a421e45f986362c922b5d6f30a2d0f2e28b83eb194d086e156809d0436383c14b924f003e15acb6794b528ee194c36392932a860d141e582730bf10f2e82d87e318b201e41e547e383aa05bc2db868d09421cdc50185291af21f44bb397f72622556c3f14887aebe389a3f1cec70ac25d7a329c01f013a15aca3b821b1c1e493c2c58273068a0cdc2c5801f296a17e6a65816f094208242fc824b0f02360c25d45f9a5ea348a2b5c21b1c1e0d3c927421b83aa027410d856b03f603541a7895f02da2ff414c456b803e0274a3b816f0e261c340ea856b0bf229d22b5c09d04360a5c049802b0ad5194602981b8881b10345e6461b83aa199c14d440d81662cf204ace6d03aa3f5c37082f320b6007c0008095151a2314628840d09824942206cd731fae0bcc3708095151a23143e2931302de12dc2248c510942416c013801f081a341495a87e31b3910360ea87c5003e00042e78cd3081a17742fc86512a16221a04ac1d51fae1b840ab82f305c604640138d73003e0004030809509861aa44f4871f06da128425b8167089215bc329808710522d9c6d280992a16186a329c06127562d344d597bf256a473c5ae8bbc812b3f5c37082f30232009c6b9801f2c1e194c35489e90e3e128425b8449169a2bf495a8bf11576025465a46538ca635cc12086e12c1e0adc0308119004e007c5dc89ab041e5dbc14c91cf26ae007c5578bb91356083cbb78299125e44ba329c6e12c1e35cc1208fd702ae1f2c46485cb0a42254cb9445b18ca62eca121c5b10485246e6648b8691f707544b943718f360dc2452c013004614ba42bc7d316c9210696f82ad00962182414c1d503f623ea183c1f106de1ca4a3684f9060e4c2417e95be8a5f14bc54f480f875a5c723fbc15710211f8e6368ae71a92109c637862d0f8e48323efc3e330111bce0ea82b312991b368118c0f22991ae60238a108d6b075400f81670a451a5625c86c68cb72a8c904440783aa1624388870b0b92177435c89f287a7263c1b64375a92e4db437942f18c9a525c68e41e38afe210442b41c3854234520a9c1d5169502c604181688007536c63981c302a6081c02b93fd0a06139400f800325562b9c61e80b118d5000e103805727fa140c63581c302a6)))) (q (q (ReplayFast.packedGroup 6 0xde618b81c303ba080464a820306f23d641278f511e2e160458040778b9a47a400885d103ba21b403b8675259a1f44bb3437989ca0804101831703860774127810929fe2a0a1bbc7d10a810c5e18b85cd09590c5e0c081dd1dce19740c083171cf207741278d011dd238ac1bb890509fe3a3a1bbc65d030239e40d081dd1a0211c44818e2a862f06040ee824f0cba2c84acf8203005e340418b83771ce63a1473a8459025a16041118d4319b6362c415854f09e235d21bbce9303423b7c22c812d1a623a9a18bc4e514ea3bfc7508e8b1d761164435885c860f0ff41ed81308387070c2e685d1040247a40088013060e1e4c3e88131259a5d9a183c4e5038617348f4801116c20ba62e887a30f2a1934ae385412ecd070e27285cd0ba207742e380070002080c10091e91ace004c00a81c3060e0ba41fe8a191af90c1e27285cd0ba207742e3800700021f441fe84bb0ac20f7421f857085d317544ed85bf0fc2122c26c42038b9a47a400a85d1000e0004ad089cf2a86122c3ae41c389ca001c9fb939304b504c60ee8bd90c9a06042e881310976122439b841c826307740c085cd0b8e01dc0e193570c9a5ca4003800102620ff41ec85710dca080c134413187c60b1a03bc1dd241a1f1c5ec864d2e5221b41ce81810ba212ecbb3873702b2327c09893110ac201dc80e41c383ba48343e387d317b25ca443681810b9a17442e38007038638bc9c8841b25c60f8c34f82e928c20d942b08bd3060e115c4ca4307894215844b78998838707740c085cd0b8e5ca443681c3058f1cdc37141c3a6da4b8c2ff81c28303545c0c041c3943e1a7a0c0c5cd011a021c041816702ca07740e182c7056a199c1838b650fa20604133831728ca0ad420083fb0e0a0f5cb6f8516862f173404680870106059c0b281dd03860b1c15a8667060e2d943e8818110da1744b06870514e65d9a163c1670106021c04685cd0132545c1838b650fa20b1a183c007000219343278a54858f070c0ee808d0ba2171c0c080870106001c0008099005a21b4b9480d9058e12ec28b844107950b1e0438083005a0fdc0b28167010612ec11c849f2c0625cc09b82f483870774436826724e6077404684a104ce545c0b995050106021c12780070002070c16383071f1240448118439024a00b46aa80990b3d0c1e51f822524320c1a163d2b52ba2289c16391ce860f4f847d38a3714be00140cc8ce285fb43a480790fb0d463e920e1c5d1049e001c2db82fd1146070a17ecbb5179e35ac5dd42c78132588211cc13b05e9070e7d2900f21d258bc4db90fb011a30da0a2d017028a3eaa0d6d2890bdd05d63e88b6482a703fc47e40b1956a2b7c18c831f15b5023638a808d0f6a194a046c715011a1f440588161140502c60ee886d0b8e001c00087150b161af4307408d8b8e001c00087150b1612ec0468159010e02c494981611406550c3c987912ece580c09881ad1c8206c2098ccd70a2d023604680b1838608e2046d5df0e2a54140b38083010e12ec0ac862703ba171c127951b000e000432e84a10b164a4c0b08a032a8610f470781c30f5e1e44bb380b1112a04c414e834d06ca186c2b082b502a602ac04c886102ea0b1c593808d18990b1e7c986a70c32337441585e7024642e483983172195054e738855a8263059c000813104ae054c28883d28473171c00380010e2a162c3e3860f115e1a4472f976683870774436413181322b2203bc5d1087a1a3403b8a3f0536001c0008161115e1f4433d858b2a864a4c0ee824f221643647d385812e9a04c4415812305ba0b7c17b8329038608e41338d8921d108e67d3824f04724414229952284735d9c11c807880ef0a6c2e8858b2a8610f434680070002058445787d106f21f4c0ee86a10b6e545c10080771f6a3b9c7ac810915e62bc456f8ae715da07e4229845907321e0c93a4077aa2e0804783829b0ba2162caa1843d0cf61a34003800102c222bc1bc87d30f5e4a4c0ee824f0cba5d344158833024601dc3fd8fa31d263c2451a813105ba0b7c0848a5d1a86301456f8ae70bc20c1a14dc5d10b16550c21e867b000e0de494981dd049e1a8489c90dd1f5a1604095803f044a20ac41981230ff60b7c14d951704023b7c7a88109054a24a45798af1241e0dda14dc24f058d08e610d8c08838700fc2e8824f03ba10f4346910b2e9a20bc47f8833102616042c5929321b2001c0008161115e1f44707865d146e070c91d90a321fe02a414c829b21d20be46c3907b220a099c11c84bb02b2210203bc58b23d2004c1008123025a10f433d8e0f252601dc14e91cf054a0a6442c8f4480ef160441788ff10661fec091812d087a19ec2c59293049e151c30a923b0bc222a42c082012a2e04b4127845905fa0f8c76d8f4d24920424004807685fb093c2c586a121c232ec16e82df05fa2eca1bcc1dd049e19748938fab225e00fc2c0974d105e23fc0a291010402227c91d911d07c644ac22c889c858f2da4881416182c2125c1349517058d058624b864d0ba210f4346858b2a864a4c2e3824f02c23f641bc91132266420c86f883921e5125e32685d1087a1a342c5954303ba093c133980115aa125c1bc91412226406c770858100a600d41129753106656bc44582012536441256ac5d10b16193c70789d9058e5b1c008959e858f093c52587150c9a) (q (ReplayFast.packedGroup 6 0x15742aa859e8a3f4ab428f46178892189ca9f4613ab9a4b4a308c59d0a3e167a307d1cb0bb517fe029957c815b00e409f80ac8beb558430b8c088bdf13746cf84da827304e4b3d45e58c9a5ed22f0cfd322e246b477c91b11ae246d22efc01d25a1176682c82a1219917563e892da8ba30a846b142cf854a0b3a2e6caab156613e455645c7a56a22b45c683191836307c56c8cc3184916fe39b82d08b3f176401b85d28b37525c540455b8b0a2c022a3c01f1b2114e600f950a8a23097487d44ffa87a09a2271c76b082d0b3641b81231b3251d20ecc329147e314c51b8a3529622cc41d2406989fe0b343e88793006e01a4327865b0b52368c27187f702de144402281d88a5b408caab910c83b3545c0c4852d03b2126a288c64f006e22d227fc2cd0f8e1f4c3c9816f0cb625f427f87f70ebd13fe551864f02de2544003803726b20a2c00085a9053a545c62c85710b162552271c16f12fa196a166c18924ad01a627185c500d21b8450789f315464d62034c4e30b96171401b864f000e000416689f31c96270c145806912fa316a271c7cb263e187c00380011229136625b92d0899b269c84e44978b4e10ea230c765068d114e00f80010aa615744fd4441a89e269221dcb0f006e24021b8cb7f080a27dc44940698f96172c2e288fb059a0dc42fe806887a711541e9818687b7158480e42cf82121604167925b106600244c643d3aa42122400e89db0e2e12ea1e5c627047e1a121c6c63107190f068a786f922950e662398884871b00dc3394379a4fa167219cc1cf27710956846825522a90c5e319862313250c1e3e4853a85d315dc1308ace85bf17941c885770b36084c476882b14910a9e2f2839104460e34b1b882a84c744b41318edc85372edcbc342478bea267c14c4203a1de3b747d59101163e449a0eec43b1b6d01ae00c89d3000e000400c806b0f96299c33840f58e36253c370824680d303d414c40378b9a00dc0378069006e093c80d8faf220a38a479b845d08c21dd414d41d9880219d43e3897480df0eac0b7406980de545c034406f806e31dc2e685c7006e07742e8824f00de0564034808302da074c0fd81d9078221b4a3441d9a41a4c443c987c72572550c28b85611e6e389a0c0c0070002275203dc793241901de3f3887480df17447fd406982de00de0ee807710da00dc034806f049e472403d93e103023e2201bc0370ba2001c00089cf05d1060603781dd204215fcbcc403780d201dc12780372ba2389a0b0d14f054242d201bc037304a01ba01bc1dd00de060432e8ea72042408c01b8a610a9e003a037c07703ba442c0348077030217342e885c7049e197488390111dae160401a816103b2080c97482230bce428c156806e8407093c0ee807700d2441c80881811dae00d40b081d90b0217342e885c7053a297c112806f800e3e9c8088581220e000432e882b105e048c45b88ff040618443a2954305e6472488190d922ae53a4278806e84073e9c2a785df0ae2493c3498691065243648ab82de83b340442c0865d221a1d2c7d38847106220bc48388ff1ab649020b0c07700d2077420041319062153c917409b806a3a52044d43d00f101ee88193e1203101be6c5895d202101a62e681dd0b8e001c000807b0fa22f6429c8b6510da5ca484a850327ee143c0b08069077a12241538a0b06721a7a034c24f03ba174403b807b17b21f4492b8b650a06143c0b0808901564fdc0348b3518e631ac69b891d187901a603d85d10fa2060403b824f0b8e07745ec853924ae2d94281850f02c2022405593f70b9a001c000813103b2076c04d8203123a1d4406b86ad00de0d340344203853a5a4452f8b691bbe070e239902282631f441278bd90a72495c5b2850f01120fac0b98131053a5a44bbe8a5f0ca22142098c7d116ca19244ec852514f228b2044c59f142e0ad45e28bcf01122f4203dc1dd00f648343e385d1097605640c092d30e6e4c4428b407b8ba2541425d8077030217340ee85c7000e000403d86130dd648ac6858cdf17ba110421f84d12b72513c39c850b1532138c5b58705013a00b46ab88c480f701ec2e884bb02b201dc0c085cd03ba171c003800100f2600496985170e7221b4bb39543099a10fc51389b080f7174403b818103ba142403c980110da5d9cba7974a80ef173403b807b07e2340c098407b8b9a12b403b81dd060d01de2e684ad00f601dc0c08ee3030201dc03d81dd0386173410192cd002247a2101c72d17a6093c80e91150b025baa03dc1c3030217340ee824f0cba0fc41f191e900224b3403d82031ac20c5c44f81091e2e3d2c2c080532afa345a18bc317021244746a39016862f3d346a38f1684073b6c2f28e7914ba3a9a03dc1811e0e0774127865d00f6340418b85e504063abc52e8e7e862f060476d4203907a39d43d68eb280f70604783824f0cba01ec8098f4b221e0a942c089ea80f7014c03d90151e9a0a944f7407b8bca01ec7a78a5d202d070e03b81810b9a0774127865d03860c5c1f883e323d23c1c00892cd1dce4464101912e862f077403b91468387451c1f881c285d317342e88007000222bc3e39542840701ec89141c3995e3b9a03bc5cd095a01dc101847103ba001c00084e50d42359c18b81c3195e1d2c6394203862e070c1008d6080ef13941bc8fb72b3e080c00882e900ed) (ReplayFast.packedGroup 6 0xa1601f8b48807300e478b427b8b261a4c64b426d98e630f459a8d3718d5098e0fa820284a71c5421e42358036004446e801f2c3a1412117c7bd0f722efa101c7b718ba4e7a0e6c4432f5210720aecaa3240105161bd88468253023473341278e261d9caa141038b16167a03bc63f01c647749ea82be80e701dc89881030b260eac0394103a02e01dc89885490b16040c7d59101008200ec7108127242e0a9a093c831269a093c34f87a8820700ec76e8e212202405c9bf90ee80ef01dc7d5803b225211ac3178fab21de405c01d912908d61bec03b910126fe3b742a486a10f5225f46f087f704f622344448835120e243c358829d0e8a231203bc0770206545c65a41039f56405c01f803b225243bc2c286fb0376449c35082f505aa11ac6e088470a26548c415883310620034094812723f6204c4838865000a1ac435983250ea607c4af6854f0cfa0bdc43c887d144e217c0e690a906160ae414240779f5600ec89490ef0df6405c2c2803f08d6370476e8d19028a2f845548be30a2644b441988310252049c0fa82011026241c7a780050d62040c03b95ec828b11ac174407382de00ee01d8edd02463eac01490ef045e1124244911100a6405c0399259220101ce01d802904e609a42d49017024601cc7d590ef045e112424491111dba0fbc21d8a3d0bfd01ce014803b00e644c4056c273006e0512039c0ad202e0574129912b1f5611c401d80731db90576056912b1f5611c480b8029024600ec76e897104da01ce1008072828b1c5409ac58b2fa102b6880912b08da0512014c03b1dba048c101823504c64444029838f005200cc898813504023eac5bb83931e9e37ec1f19017225e227c6a8911d042212bc4158833012202b4aa341358246080c11a8029006644c488084731f5500ce38a843b0ca638cc39a85da8053048c09a848d040608d41318015024a00a400e813b02ba3eac019861b2a56440465284732262273c3ad41358076048c11a844907be0054092801d026a116422280330976254c2ed403380763b747d5803321b608d438a8c39226243bcbfa90171a3216ac84044598abe15942ab848723d2233a1efc12305bf1124ad082f484c7169c2449521077a007496885570d3235a43b5859c846b080c091912d1f56094c244844921b6405c11a913116ee11cc341910112e20fbc1f883e3210244bc44f82df223908d601d8edd225a405c091956f1066333400a93f90469094e01d8edd225a405cab788330fde00d46dd825284073eac01d8edd202e1164898820305d244b2101c203024600ec76e803304c6485c0a3812b21b61a7410e812509420f7c224848d1a32275caf784b517124be431381e887bf169c24496810ae2113427d83df0459080e22c9131202e00ec76e82e9225a1634101910088b3098c90b803b1dba00cc153c14702560bcc86d4263911220c4091803b1dba405c13191310d220a9c2c9956f225a1c54acf85db0d8e005421d87351c650a9e13d910084c7405c418803b1a32211a091d12700763b740919131202e00d47d582631066204c5bc4263a02e048c898803b1dba2aa487742039a324f820a2c03b1a3218ba091cfab00763b7480b80351a3243bc0a2912708b2080c89580bd225a09cc545882b1066048c3f7957905e6444486d868b07c60be499f9080828b051401d90ef017a098a0a2cfab224e04b401d8edd0066051c40692170fda20c40a2912d2ade405a0a2c03b092e094c76e40bd8e2a10ec2d385a50412536cbb3403b828a545c0a2951b2262405c2c28fab007e0844877912d196a2a2c37c8831120e02f489383ab181a1644542912f0f4244ac1f883e31e9e227c88e803b054e140c322974f21b505167d59101028a32d45b490168a9332d470c44658df22212166c5a70b3d05161669127028a44c469f9100828b440438a808d0bb6093c0a242cd859a0b762c5843b0e2a168c2d2875d2a850b36880913108e6160c877801f0082405c166824f2a661ea409e90db138a16a434e84d90cca227cb1742cda02e44043519130846b44b444591012bca3b72117c2352102436c095824f04e6405c01b85a9045e44042c395231c4211cc587913084a755e4888422f846a420413985a9006e405c76e858d045e5f4421d86ed2262094c2c289710bfe4442117c2730b1a08d484085a9006e405c76e80330432436c095824f225208bc17b82cd2be6548c419846b0fde44c4abc91110bea5f42166d0db046a420410c8edd04e616a4894858d006e405c019812b049e16042c2912f22620b34419821f053a101c2e942cda02e204c694846507de44aa117c037202e00cc095824f045e44c41668225043e5d342a4829d225e0b743af885b2256204c2328d28859b163401b824f10622194ac88324846b436c095824f05f208d476e803300a20b347f24235a1b608a4127826b202e545c17c812b22024d344158833106e048c4098dfd0d160b7488891270a9a366c11a8e2126591d7e3b884071c1511863ac84608ea31e4cb5b471b96962b9c6368c3d279231ba372d09d183a36ea332c5890b3d14c63df853126b6199235ec1890cd60de2165c13d05951a7e030869f06091ab6b79950a8c1f183cbf346a79ce223cc6fc469f80d24e9a346c5a90b3d1a1612782fc8663403c874833127c1196e0218dc88ca3010401f8eac8c37))) (q (ReplayFast.packedGroup 6 0x1aec1ca46b7803e000227fc41309fd1a8eb7985da8d3f049461045c7a01e171c83c469995462c4a34bc3e7082d1a5631392730d271e4c3708d7c85d30ba40394687af1a3b92262c29d240a33d4afa440b88161a1c26287e48d1f000c039468b89ca4dca344c4270f8226fc5b389668d0750a44dd88050dfa2394a57462f806e262a131c87d07be201ca2b414f8712053c61a8c492de632445a0801f15e61ef4277817b26f20d345e8414f8cfa5bcc00f84ed029e5b646d0862f15d231ec35582628c5f4d7c49788d2829f1c9c3178b3f166e1b3c0a783348c5f007c317935f14e2234c6238af110fe309a33ec4b52c361e4c214462f987e31ec0f886ab040517fe63c8c8114e232322f9c5550aca17cc66545fb8c0a1b1a2f2c9c52f59177e66c957329fa3f2a197c4f9065d174e01b84430455171e87585fb21d102b6a8d80ac8b8b0d5c1528e3e8a1b1984646418f83d614340c745c19b4e17943fc45b5944e30221dec3bd077e157c2ef45ab8b4e19922d1c5a50cc9165e3e286c10d1113662ae8da288f757b4b1c939c885b035464f43b3803e07ec0008a86835b00040d6439380be310a1aac1f515d90cfe30d92f908590c3e84e8ca885e31e7c1c982a1054a3cf2123d505071d09066248af31916259c647416182c2408a0c0c64d030108ae01b82f08137084c23d40438086026a042c1e10109087605981ef2081064e10e819284170dfc5d8410583de04120f4c6870415058e0ab8354824726844b440cd83c228e205fc01f129902160e8808480af0b84187402994860db200bc0bf014e00a41238057002e5edc066949b16a90336066801f03d22f14513894d282903366cb92b503d23e94874979921e102fe0538029003e04f400b84b72ca2253cbdb80bf0f96276c20f80cc817f029c00b894f2ca2007c00082a700ae007cbdb80a7005204f400b97bf16864b6426c80cc814f015c00b801f00021624053870f0e2e177411582b0814f015c2ed861b014e00a44be801f041e02fc19f929e817f176c31693010b4e186c053866d1ad216240148017003e083c05f84e307ae290c28f40bf803e03fc05f402980ae025401485891a9900a600f800102ca091c0b1861f0c5234344e2862d11925f3402b8095041e059c01489d10766157c12085b31096048c6e28b1307d2076c52841238ff21fcca3f812310990ece0308c5901cd058e0b28163003e0ecc030800113c218cc62c8c2312c90ece00f800113c249ca0b1c01f02c642741d9824700ae005c2cb416380ae5efc1238017003e083c0b393ab02c6165e02f88c482c70e3c9ab80fd2b6a058c438424780ae005ca828389265e007c3b687932f7e2d0c107838f0b2e49cc9d5824726ad165e00f813d2cb111fe67388bf04be3272223c3d71b8909667d2844704be09647c344479f2a09447ce42b18a8a5dc411e870f12c9015e1ac97b70c62015a115c2b100762bfa02bc01700ae08ac2238165003e0bd41a682af00522a546d38443123212e430b89f484571bc415786972139015e00f813d002e015cbb784870bb616a4115405788fe111c00f813d02ce005c014909d00c218dc2cb838f096a015c95a8c5925a1165e84e89c5292e3714ae0841d07d20f5c0ed95d1036a015c2b08b4e88ff005c00f829d005236f46d3863709722e6402b86ab172d111ebdb8fa5053a005c52b408d888e339a00bc08d0b2e11fc09480170b1e12840b284b900be1a54a0d8359213a348a2cbc08d002e163c250812908fe059425c805f0d2a382ca0d909d1aed11fe3b887650a810236094808d002e007c84e83b39b4e00a2046c08d000e0ecc32687250ff200a21d9c08d0296163c316954307660fa400b808d2a3611fa1d9c0070002187c2c780171af60234a8d859713560fe42d180e72b0604841d945a38d221a3c29486050fa64274a4d83308b2f001c316808d002e128403188d7135e14a43e9909d1b2911fe84e91c917190ece43184b7077d005e030858f0ee6005c38985a282470c7ca0a401782461dcc030808b0b1e168c3868095002e27a2091c6310b1e01842da847f0b821c4c38684612bbe181410c85dd0ae2165c00f813d09b212e41d986ed2a3616ac1f4801f1b8a542c09145ab803e271414e806106ca0fe42e2950b196a120c2d545c587ae525c3a181190489170631b858f00c2168a2dac2190abe092c2b28693146116ae8c5904f2362010c64945a398b21b1a2c1c5c1207112be900879d27410226aa98088834f5c640d3845f133507ce0f984f70c1a1adc3c28e64892f02cc154448d840a5a6223fcc4f2f2111b67a68f5706e23d2a235cdf11ea51166681833e88772a7c417440996b243ca063c0c711610f7e07181f50f825bfc39188750b6e4a2c204826e87273dfc14f90ce871f542c039437b93be0c4203ac03704e5005e00b80110e8201d4bfa42e99b4e508c3fc422d8026186c14c415399f643ca05fc11511f900ee05f803b05d102fe17484b70e2a1f2c05f920d045a17cc4d682f4817f00dc73685c5003e0ba425b955309721c54250820f2a2e172c3e5800100e21fcc1a99251017e11fcbb88b0d0c621af439d88d50d3225f4bfd93fb0b8d02fe3e583532fd602fc0a942e9803e06243e580011a7a19d215fc6dd0b8a16d215cd6ef000232da153c7c5016a0d1a142ca1f03f900e614280391f11) (q (ReplayFast.packedGroup 6 0x58ac096c0bd02dd024629d87510a79016e724856e80b3522451440558b220eac1f783e507e60f34783805b00aa3ba42c28225106601640968ecb053e0242096cf070b0a089441987fb1056223c0cd812d053e3b440d084710666552c7678a691d89066e74f8e912ada17b42018ce1077a3a72096c6af104a2f4c0d08e9281233bd474c847119890166157805b079a015477483ef07ca01641de82311dc609bc749405987ca106cb15829280ab3ba41f780551d2611c4771405587e63c1c02d8585044a20ac44783cd07de0f9410982310122015474f8e9d1d363a5c25f86c680ab02441c88585044a20cc409882b111e08440cd826f1dd633bc7778ef91dfa10140969223028a07a41e887d900aa067c37786f50bd201645f5426f86663b7a118cef51d32156c779421387e6016c1e683ef07ca128476d8ed9012210c47838585044a20c44838833102620ac44782131dd633bc74f8ef9033610141e883cf0a9e17a42f584c70d6621cc37786f511dd084e74980911e0e1614112883311b21fec409882b111e068405b82f52e9e12f41e7850109fa1d24704405b87e63c1c1e683ef07ca16447588e8f1d7a3adc04881a1066611c475a82311d7254ac00895211d5e016c2d486650e2e1c3c2ee885280b73ac41c88ea30426016c6c0812b1d525d3c9c4861684630fbc75b8e8f08e20f947588eb30aee3aac37c85b704de3abc2cc823111ee170a137c97104de2e32118c599080a132c11843cdab660fcc7468e750b0a39f478382251062241c415888f07de3a1c2a18e7308e20f947408e8300221ad474495211cfe1014ab68e77079a1bb433285a90d2a289a1e6c5850c8a1acc73d854f2e9e12f41e646b58b0a089441889070df233a42a695688d4f0bd41a2953e85031f141404669993200b4023826e8a3f147c2eb46518da21c044928e3081735e2c7c44009801202e216ec6a71f4902f616e80bc8bb331142128ade8af319447c5452da0b602c21d7cc89188e4c3459f436f8c7e1ee4334430d860a1542165c50f05950bee9298226859720743b14287850e0e3a140ca010e3a392c15392ea83c7173c7f141c9abda21d40f8836f0ea605e417d87e681af1dec3c28668812f025c15982ad01ae072432e820102e60a74ae88a3f161614b42bc82272c5e20bc883883b22150726261801f000201140648f69027a176c24383af2cad035e02280d701920c3206bc045003e0b2a04bc3eb0192035c159820102e60ab414e80730502176404b82b7061a196caa790211fee078c80a409780e6130c221865b2a9e3a9c7fb901520260e8c04b81c9110517662ec8a111459176603981730cb6553c75390211fee40547f6892d1ffe0144441897f111e55b42128d6e85030acc1008173055a0a74808910b214643fc2ec90c11ac6025c113882b23f6223c140956d056e100c212840521fa58342218ed724ba41ea186c97d00c2296418682f48bb3080451f4579853a40847fb8d112021150e7398e851d1a156c73a452f8b1e0eaa1dec489077914865dd8bd11cb22f22288cb2b1682396459c426d926609b21dac06302010d563fa8c12859b1fe403942c98b1a0b3214dc7330e62334c4a7404b914a14bc1d88ac5009509565c58ab9084a2e52129d2f923fa1f2c0af8c970a41091637187f8839b1fcc72c8ab106a9019612280650399050e37884e2825335e42d58cca810b0d740948085040a49ec3ca81850286091e551841c8287554c95b898e8273110c8ec943d148a487a094c3592a0a5efa093c01f071d021600f8543048d00ce00f800d8e3e01cc58c9492800b010440a800519ca11a400690df0066205400284730082339400690e7076a050c092845d0d7a20d404290dd0252005cad08ccd08ea01041ce86bf024e4d3412a89f9195a423a093c39d0d7e3fbc812896324bd0216094812502721a44ad08e33010a122c093902922b632b43c54127899e13440b388fd0592271c2a98126827304a48ac9027195a4542019c815000a0104672800d08ba43743f8883500822054672800508d211740a1800b024a0ed4006847321ce437c09c8033053504e640a80050082050c092847319ca003487395a1106a11a41da86910fe21af422e800b21c238cc26790df091604e412987150b16225c9764139a99604e214dd33b02734d342bc400d85e60ed4020881502860034002845d08e61af441a87fd073a0a6c2888017229e04e464e91bd2ae648b42ec8983008a070e00f8976827311cc14d8017229e1b840e1922d08e6005c8a782a1053a5d3c34e801f0d6a134409c8f8119c626f235ac017229e1ad402291cc8dc35d3c14d84732ae6502c4dc8f2909a2011435a46c7880a0f3a288c815000a11cc8118835102a0014239934d0a223ba21dac041102a050c005800508e6339441a839d049e4d3436387250dc2439c95a8473089211d42448a9320c60ed482546e1906a093c9a686e1102a379c00246e18e4a1b1c41a824f269a010440a8143024a002c67295a1199a11d4179902b0dc2409239ac1670cce0ec2392c835049e4d3440a800508d2406a2bcc04100fa3ae475a85792b42333423a83b51d5d1b862bc83b58b320ed43ed88831c2d1b1e40a86bd000a11a441a824f269a007c80d8001006e11cc8118ae320391af62378004872b00dc35b83950b921dcc10443958cca) (ReplayFast.packedGroup 6 0x5cb0682308187030c031801703be00dca1e81e10c56188454d814283c3018c061801703be16ccb0f943d000e0004314861f1536558460480fd28c2063439a41df80c6030c00b803704d506360c688fc80ab005c127807100a906a61a3848f0769030e03a864d0186018c2c4866d0c2216ac2f889ad06f6476403780788187030c221807907ca0b1a061c0630f562bf4a328491076e476418986d728c20bb4073406383121b5c0d4816f00c606240038df500e6380463b95050186427493981df041e1f8c5b1949b1c3650520efc00728ca1fe2061c16f0b6628cc96c40638352062400380010f8e18743b9816f00c6376c33b8e5b0186315439541a98312077ca1e81a91bea4ae20efc18904d506a624984950312001c00085b300da6004326896510ae06a455186e315760e7c0ef41a98c56050c3108440828709ac1578c08825343ac87b894321d1030e135830e80cf019ca6d8ba107de0f94311863703fa030c0008591028604a4669867b072a1bb4127841b07e61d1403780390d3a59a41808a4708ae06a445040c380ce536c1f28591075602c613986e51b4d019e0f083e50b220fbc8f483ab00de0044058950b00ce1894061879d0caa513c26d82851b9e1cdc70242858c1e1d5c09940c3897e542a033c0b100ce07f2058c59100de0fbc0f083e5127a02c4b4a975501860a142f79389118a54fa142c3ef0162164403781e12e9e5a54baa80c3127a115c13640c39c16181469a40b187de16448f4806f075607841f983e5127a0054008800302de12e410384b51b061cdc96f9293089238141df9657059a1c6451787bb1af2030cb8b8109016107861b283ef0b225a541f983e506be480402f950a81871eec4b780c30b99019e1f28591053a0fbc03383f32d2a10d4a854067853a000403782852a160fbc5a185912eaa5a541f28ccb2402514c03385ab03c25d3c11e8e24850b0a741f785912eaa5a541f282850ac2514c2104285ab660fbc0238db304e6369a13dc3010df238f2061c1091eca3d7c7b083711e6901be17a80c3000e01bc1c480852a3602f405694cb05d101be03787730186001c1f783f30b22546c05e80ad29960f9403982450e8202ecaa18ad10a5a2f4c1bb8482848b001c9fb835f0489030e2c883ab0ee6030c4e696951c1618140b740c38ee616441d5801f07de09ec1b280c3017a176c1828d350aa20b9a061c01f06ca16441d5827b0ee60f949fc8015002600441f783f329960b9c1788e33050a030c10442f18bde10acaa184b32b410b9e6d3848322550a16000886f01e62f4c55c427b872a09ca118d80104d5064684e827100f2369a0b4caa715be2bcc23d8aea828b2dbc5ba8b7325822fba099ce551b4d04060998249028a004400980150092011c0b495cd04620bd4061cfd702de1cdc96f80c3096e09248ca801f2b42040420e91d7287a141c99d86c11b4e1584895410182de1c4c29486050b261c3425b92df0492465400f86ed03221ab40808e3b09ba0f9413d829d08b23dda13dcb4b104d040640583fd08c228941a689cc818712dc1249195003e1bb43d187950f3a594408085932b42137c06186ad2b960ff435489e90ac20a7441340c3aca21e743ca80010dda1064a4b926307ca5b1c3348561168a369c061882684630514023816f0266055605e82f4828b04cc9fc82f482670bcc1e884b7089209248ca801f00021bb409997b7008e0eaca8b8a8d0aa61554b28894f2aa6055411888fd0a46137c1278561028a14e407e80f71bd61a5c173801f049246543768449049e545c5468561028a14e42cd82f1050908c6a8b9651003e076c20e848a82ab0f4409983ab0aae0bcc25b8449069e05540ed81d506ca02520aad517049212dc1d585532aa659442509195003e06d434b86ad1bde39b46ce41338492007c000816925be32ac12483d1096e112439b92df24060b340b4815505e6465400f84bd026609ec26582310676131a265c5e11b66369a263c58d0e2e5ab4308427b8e6e480c0b4815504920f4425b844925be0b3425e82f3003e1bb41278507028a1ab4a4b8a06826705a40aa87370266480c17983d1096e1124124801f00021bb43e2827b261e0f9415380b50202106435497710d5a093c0a244bd82660bcc1e884b7089212841249195003e15843e2827b261e0f9408084190d5a39b46f78c4b2e5a31b2166c4df29ca1a6c0ea41459fa646d482791ad0b0a051213dd7c524064c3a037c59300dd09261e8801f096e12e413d952b2a2e1c5c008873707c6381425e879d024e193c01b82490aa20b3225ec4b704f6545c39b952b00220f8c70283ef097a12e409344bdae52167213dc4b704f612f439b84c72ca24fe41f18a7a897b546cb2884bc84f70fbc03984b9003e000435687cb1982232cba494ed0de609ec32484d327f2164c518801100260054b6386691b25131e1f184bf8e6e480225ec3ab07c65de2245c6ad00e50f460b795172a361c7a02ad51b00a90f3e2e48cd305d625aa1e6c03701ce08ec13543bd985230cc18d8c0287233fec25d90f2866738bc5fa41b18ec606c428b43118f26122c4ed429f97562edc70f42938c4e1124188426f8df22e5a010c9e5004108c62c685db0e2e147a117d46517cd089647a844a84271f041178bc08423163434641e98b1a167a0d0c581044d067e95685fa8337))))) (q (q (q (ReplayFast.packedGroup 6 0x526c27b884525ca4dcc60a84a1071a041449891d300df01c40b74059807a007c455949b00be07ec45e806f00b2262421384e5182a4b942508185063901bea4d801f000210b4055803d0f6e007c45580dd0e6e01c49d24063807a1edc00f88ab293601bc60a80a700be22f421380590156018c06f881125a6327c250807101fa382463240df814e00f400f88ab00de305402f88bd084e242402c40a7807a01bc60a801f115607d40398427084a22f400180a706361aac5928c0b09f251641018c10814f527459f841b28b20f1c23d8c8280df039ca4d403da93603ac01e8c9b00de2fa4623801f1156197405381df1656037c62180730bb230eca2c80030836310435584f9078e05ec39384c9119a24aca5040df8cba14ac21381f31776252c1438c28814f00f40538392807b0da40378be9293600f462280d5803200dc6d8403d86ce24c400f806f17d203546238c070da222ac869811d0cba1ee401e810b28ca08a408788bd036e26cc59581df0da228745108db703ba238c47088e510be206440281110382071406f80e1020e0c2c8cd82d7025630a40d2938b2f1d043e3e485408217197459581df143a288400f838f1876081c29f863d0bb2039425084b50222517461f88030ffe201c303860b02a22304453876912221f9c24280d702ee102a06ac95906ce2eea01ec50f117a007c62388ab06ce24c401e84e51656109c94e88e111ca2064402821d003e22ac8f38a1d1442434c76189b3033a050409f80df01c2466a053c01f115607dc6238c9b00de2fa4a4d80d5014e310206ac01f0002142c9c9834f01ce0d9405580d5165e311434180fd187501bea4d806f01d73114073c037015f006433940a78e4e5c54761406f8c7e01bc1c9805f014e0da4620801f115607dc6238c070da2047464d8cc70a3a1bf49ca40a7803e22ac21381f70a164e4c1a7836501560ef49eb893080df01bc61480a7069a2eea053cb2b003e22ac0ef8c47007a029c64d81e519da4f2c61d8c4128b2310a053c01f1156536c45e89b319e501be595801f1156077c31f8c470f72197460386d1023a05e403787291892029c4988cf129b606da053c11d003e22ac6038c470da21ee431f81df165605e4037872901470d9c624406f81c623c45f5885505fe24fa031c31b13da27c43de801f115607d48698387278621f40e080df01c2239c40f8807021e01c4083919b00c622f457c8aa080c7017c5928ec3027e068a02cd49b00be262434588bc807b256405985f88053536c1c7401980c600a48af83ed07d200640c480730052018c326841d2f9e0e6c8af86310cee1f1c1e393f3000e180c1eb856102d2042c7aa4029803231dc00c818900e637d470080070002187ca3f862916320bcc5188029049e001c0398019031237d4700947f16321a845d080850fe61fa43d880630cba180c1aa831b070621dc48b874f0eaa1c9c39484e52bb220049c483e507da00f2014c073000e18c44268019031237d4700947f010a1fcc031816f0ff202fca34820f063e43cc7a39415094e02ccada834f09c1006631886290052029c00c801700f2039c003862d00c601641f6915f2a0a00a425080191b2a005ca654019aa0a01cc031805907da457c1fa8019015600a431684a1000e180c03a809928ee4fdc051966d00dd028e003862d008a00043278951079a095c2b6406f909a1fa41dd87f300de07d4b7f887510ee4a2c42482a91b56108c1468c5f17da4e2413b880080df2bb457280eb15a501660148073014e12840038059002e028c05783890fa6349c03740af80f2018c316862913a2039c057864d292e10741ba806503b6191a073c00700021f444c5874d02be347a057c073000e138442687e90ff21fccaf6887d11ce2a4457680b3022d028e25080af06b6028a057c059002e184a02cc4a1015e0162051d3f70c5a01cc03180070c06028a057c35b27ee01cc031862d000e180c4c480a389ca0fa4285915f2bb207343f4403d9e8e43a401e812880b300a43148007000202bc3e880e727fa073c02c89d102ea1d3426f8691087e59446be4059815e039c9fe81cf014e0fe431780590fa2018cc01862d00520e24668801b014601e44e886471931039e316807300c602bc1c480070c0613941f485030296042c07341df83de07d4595414b954e2b7c5798aeb03e23962073d15f1e9a001c1c4826d1e960db42028329029e317a057c02900e6018c31684a1000e180c05784e507d2457c270884d0fd254143f98567280e4b9443e887718c22bb4403884901ca02cc8e9846d092d02bea82800701ce00045af80ae81cf00a442b814b015f029c01484a1015e114c82d80e6815f18b403183f9049e1974057856103bd042e0858511016614820efd1071eaa45144a09114815f18b4039800707ae13841aa884d0fd21fcca3f80af0636593c57680b31c25050e6428c41167202bc60840a780e6018c1f2915f07de01540148007014e1e54139854100dd029e014807300c60f948af8055000e5f34139806fa9961fe2014c61f0c5a18a40398063000e00dc335866d017a1844053814307e60f941f7806f09c626b497c85510ff209141c4802882871e6c01b866b0c52001c0008079160a1e3404a847c81871d6423b406381866004031807907de001c2a8814300e60ddc3fc4143806e09c2031c0c300c6) (q (ReplayFast.packedGroup 6 0x2ca402b822906a256143068b4081d701dc02f834f01d630ba03bcb531655016603a80cf00b2028c03b8c47188a2cac0f38369189101de03a80cf003e00f402c80a304ee007407580f91b06017c0388b3d154e07d403b40f9803a033c07c8aed190e0f7c0fa807100ed03ae00f81f92e5a520c250887d02de50c4403807103f6477455340a397d22fe4591831f00be2dc40708bf480b3007c067803d00b22fdc5f48ad3003a5b6c4df868900e2360c5fa4059803e033c02c8c4515de0074b6d8d6480b3007c0678059188e2b7c0f38cf1036e536c62440598c7e09dc00e81f1270e1c8c67888750b6e0164945826b04520af2044caf117f2359459f4081972e2ae45c38cb116e21ef400e93c480eb00f403a8d83020a01d400f80cf0bb605bca6384a11b4e29ba03ac105003e033c03880750102017c1c74081803e033c0408c47170e2b7c6228c3b03be2612040c01f019e007402c96db03ea0e1c43e8807259e29fa03ac03d00ea103c49a949680eb196407e8105003e083c01e8081138a033c2ed80eb245603e408380751236311c56f8c45136630f426297a7014e1aac051407581f200740858abb011201d4bae9373063e13d4638410b803a128447e818b00e9041e08280f9007a020400f8b4d01d603f40678cdf020e2aec250848902160074b96410b8bb6246c6238adf188a30f41e297a6820f00f4b30801f027a083c82d819711fa112c90f40f99a9e2e4a075c65901fa00f449a841c8103007c06780eb019e041400f803d24e61e8c3cd87930d92242c97a8627027a416c2ed82b7042a017c96882d105e62a8c07c80fd002e1f542ca8d7b01022314145860107ba041c0eb868e820f2e545c38b8d171e2c545c58b99172218f43cc4081802e176c16880f90faa165415b821505960202082c03d046e007c15b80cf01d600f410a823702b6055cb0782070f46041400986670da9041611b815b0762360a070c0e1007a08dc29580cf01f7007c075d465071d03865f48bf9003a5cb42548bee81bf00dca20931e819f039c03d407580ea0c7c5374089962a0c7c59f407b8cba267400c8007007a01cc00e8c47015e0cfc04480cf0fe6174c03d9272819f01cc00e80cf188d022604480cf840e017c63b84b5165630f461f8953274631045388c488113193c2a9858d0b16001c0ab87f3292e03f420d808907ae1bac0d883d3187902ce58a8b8117321d4c5c340a7ad662d8a03ac3af18e1018ebb08a6e803b00f4031801f000201d404880b3191251fc32680a7002200741dc80fb1bd631ec98883ad190606fc63840a7803e51fc32680a7002a008c09e815b05c6090c39b922b05dd029e00f947f0c9a322405380cf083a12ec55140cfa87a0f0c2d79272814f029c619905b02ae189c37584471b8a320c1e38c710896139c24d93ad0942233446f8fc68167018c00f8075012200f482d805902ae0eec18f8b930ff2029c059922b0c4e0ee417184470302337c6e283d9078e111c5c88b810032007c00083b70ae20ea40678045080213949d688d310fe5bfa067c01f25a6355c0b78b151962346a059c019171e02cc49a943d00f249cc16494ec8167029c5c0915f07ae2e449488b8c814f00640ab81192cc2015ca76943d04550246a49831f1b4d01d601e8157003e018c22980e72a1601d408c966105c2015c3cd87a3287a08dcb23841d069a4db4b60407580c6007c0739493007a0eec03a809115ba029c579838b15cd029e00f8aef06d22a9c9c3887d11ce060c5734091884e30c4b7f842710fa239c0488c8f071631ba048c42718de060c1b48b3c80eb007ca8583bb15da30bc64380751c5e2fd431f809110ea4a2c49f822924e61b2449b83671915024600f8aed270e309c59d8369191501d66438c2f15da542c0fe96ff10ea4a2ca31833280c7007ca6d807500c62bc203ac03d29b601d4001809103ea1ef402f838710fa21cc0538b41016632140bd84ef26f22f441a6840f186a47b463e40b3803e254ca2c8d90814f000c02f8207003e029c27284f909da4ff459c94591665029e00186ab0f7a07d41c38877122e21d49458879123e017c53b833504061d543c187850c06029c3c986eb0a8210a428184a10dfe16dc3308b3929da17fa053c1572c1e0c54114893f02322f92048c05f003e2bcc55395ed09f21aac0f888770406245c5758a770a062b742a08793023101d600f94db007a0164031831f1732017c58a95ed10ee245c00184f90db229dc3938b8117220464b3082e10a061a4c048406383ea017c6488b3f0f6e0e1c43e8877103e21cc48b800309f2018c0d38c8280c7007c4a994592939016655c831f15e100f6a4d801f115600f402c807300c6536c45e4063884e108c60a8809003200dc3e392da80b300f464d80591a76018c27c8ec280c7326c03a801f115600f403180df01c6029c45e80591a76526c00180e10166305400c803712a631dcba487d1071a175425084b51262149c067814f028502ce01e80591a76007c455806301be038c05388bd00ea000c07083bd2bda21dc48b8875251621f440387b703ea0b041a6893101661834a5b91d3157e0aaa070d5ed10ee245c0e48a77182d01d600f88ab007a018c06f80e300b234ecaf6887d100e07d4a4d811300e201d41ef8c1481bf28145fc40a7807a016469d95ed10fa201c40f801f1156) (ReplayFast.packedGroup 6 0x5de00f8aec82eb007c5744169803e2c0a0afc01f15c1056e00f8abc82a3007c553414b85420bec19641439cb22e420a0c21104d104fe874901104ba3b5a07ad1fd01e904f60008b2e81b7007c04c80da826f104ca1e826a825f039c03b410d8cc201da01bc0af1729001e1ab85c5025d00061b380af00320da4003810d00e614241f5850f296a13940558001006e26ac09b864f151e106c3f984e12bb205ec13c83bb24fa23ea09bc00706d252d401b89ab021a0fc49d38078821b043400c925500325ca2086c6c5095a001c00092210d82039c1b38019021a2c144f3410d800e016c107947680f72bcc00c800700f61f2c03996f3241a1fa203dc1f506fe039c03d838510fa239c086813d026e2d0209ec0730032001c9fb850b0fd2515490641379922254c645818318e504360fa80e706fe01ec1c2887d11ce32446428137191604349308c72821b321409b810d191504de3e8813709ca150209bd3f700e607d4073837f00f60e1443e887310f22304648800318ee128425a8c7d23da10cc407814e82531aac36784a51c8d02261c1838103ea2bc2040c1f70726077a03bc0812de601da040cc8718de02041b48c8f09e6022462292e50942128c1cd8339129231e2040c0771cda0202044ce6d00ed02066438c6f167a13d400f8aef03ee01dc62287c30112542c97283870942128c43e8c7910e6267403b8dcf154610c42cb817d191e475cb8c8c8080ef31bc6468129167a02046228077190e12a4986407782522cf40408c45191a31bc09b805729b6323caf68877122e0d3403b413782522cf40408c45191a31bc2078c790d9e129449d94db191d02060948b3d026e0d6400f8aef081a07bc1bf8c8d18de0d741a28c8f010230c4355832e826f31bc6468129167a321c254835d191e1aac32f8345186104a6646813718de017c643801f15de265c094413798de323402f8c87095204dc6478363188a0074735413798de323402f8c870952007c57784f326964b943948c45069230c203bc077186104a61b48c8e823b452c8a6874b228904663e2895b0ef20a6cc028533132103c60788c4a822f546c1fd410fa56a3b0a086cb5b173503fe55384271679002e00581b880cf006403340c797262e1c2419372817f54fcbb340a3a45627f409b88fc80b701cc1b28007013e0054426864d01fe028c20e890b00b5028e00a80bf06ca027c4bc810d00e6001c426835b0032028c01b83692e924fac5e48bcb177620845e840a380e60d94003809f002a213402e81db017e07ec4bc810d21e603fc326840300322d8c4d587d5036a0fec05185c7018e427202dc015017e07ec1b2809f12f20434879816500e6001c426864d00321974414841d0b425ed4169805b005e403c87c85d12141043605f835b019d02fe3e580070002006405f803716be19ba05fc365017e001c0008019007629aa07fc01506ca0d3c04f800700e602bc4269461098503be551943117ad037e0878294813f027c05740dd853a473c51b8a3529620a6423981d8818f05942098411091e06c204fc09f018e00ec06ad505019d031e01b829d017d027e14e80ef013e00dc05f409f853a03bc02280072c3a045c04180010032027c3e380d51a4e388c47e80c719c650aa04fc29d01de0114003961d022e54140558015003201c404f811911fa026406e80df01b60a5c07f81b325b634e4a2a87af198e043412d4119853a03bc02280070002031c67180192855027ea8280ef008a0a7400380010032192408c80c728ee338c1b6809f0e7d04662aa829d01de0114003961d022e020c0b2816711fa026406d81b301be06b4256811881bf0a7400c80df285627241354119803233aa08bc29d017e03ba087c4c106d903be00c883e802b03bc04b8073000e02bc01b813d18ee02f400a40ef87125bcc0674097808e47a42c69662811b023437980970075023605780072a0a01cc3f987f928fe0c7c6b483912c1a001c09e808d0dd6595a046c00702b204f44d49469093e043c17a401592a6000c207808c801b007c17a811700c2022c00a89c50432176c039800d002e05942ca840107f603bc08c80030a72111c1ec82652e9e12ecbb384ab113606c208cc11d08fd03be2ed8119172d00360068003081e03ba08bc5db022e01ca08ec69d021d04665ca8da70006103c0778449002e339c45f86f918c5045e84e8b97003e2c6409e8da7096a000c088d5d118564ad2087d74f02ce005c08783f708020b6c26b8504821f005c112884300ba26ac1fd410b9cde116c2398fd0820f066434f40f9956e4dcc55e40eb8b1a11648f4859d0459029e00c86748147142c1eb895f03a612ba044c01f0002022459e8c8706fe39ac9b984a109ca13dc64786c10501022664381fb207631e49608c6e810302043d88389188d02061c48c4880ef1ca436c405780ea033c00f8057014e2ea45e68ac71776084c00e805983ea038c131838680af00f400f8075019e016402b819900ee311c5f48c4515be256461487b90c7e038c0ef82e105ea0d443508c49037a517c0f28c41036e30ec281938a80ef015c0cc8059007a007c03a80cf003a5b6c044831f0102114c03b8be51aca2b7203bd6db03e20e1c43d890d05c20bd41a8810304e601c44df8aef15a6492c579405780b200f40ab801f00ea033c0518077003a5b6c0758b3d154e))) (q (ReplayFast.packedGroup 6 0x1cc02a80330e3e04e400c80b1032225c495a808580ee05242138c6c80ab00cc38f803900ca006405897bf12ad00ce00c807305b600e400c80b101460194bdf96cd01fa00cc0e981db131e02d413585250f0201cc0fe813912e203dc425824f048a0cc4139804504f500ce051803900320194bdf80b12d9a03f405a8415010a1f5c02a858f0065028e058803900ca04841359801014605742c780c2814702c4090826b12e26004127803900ca006409c807303fa05742aa858f01460fd41f48a3f05fa4ad420d82f52cd238f440d84650601057600c86392d2a28ea051c03900ca04e4058812104d650f424780192f7e587c4b8824f168609cc0998887105223f42b08115010e0c4c05181928267006470541218072019400c8b432f7e02d438481c10187006401940b5803202c422182ca8163030c01c80650032049c039837505a607f431c858f01620fb41f483011c7a505437c82db2ca20d7c20e40b18072019409c8019024e0b4c31c858f0066128403b949700e6105c4e080b12ca202d400b801d0d09030e01c80650032049c09c80c307da07c410983f500e631a411b82730265030e00c80c3024e00e4032807306ea0b4c31c85730b1e0c0440d8e3d282a2c4437c83a305b62234b288835082e23a41eb83e907b5029605288fc818700e458e8039003207f45e680650c062f440c18bcb024e07dc27b949726ba18fc5d44065818600e400c854500ca00640938121292e1dcc3118633018600e43b0876d09d204e40ae81d10485057693d824f00ae0bf209cc06700e50486311863300ca09aca1e82190032049c4b2826b00da50f454d81f8818701943e2812104d618cc31182850186096a090c06500720064136829b054e049c32c8777050218ec25085b706d2180c03b812124fe0d2c0f681cf273204e4331853101fe109c2758180827305dc5fa8c7f185e296c5e54121816a5c8405fc1d92e622cea05acbbb17d206746798c42812306dc0ce4065807200643bb8065016a1dcc62882b10501019600c85db00ca427401c812706d201dc03982791b8a0b6c1f685bd21ee3d5c048835d041d019600c8246807301940ae803902720d3410e826b0b4616ac1ca80bf05e901960ae806503ca075c11d85ad0072006431a875700c218dc312815d069a0d643eb8c99144a049c1eb812083cb00e400c86350eae01840ae855f049a0abc9ab812682bb057410e823f0c4a18d40eb82e503c9087601c81390032176c0e0c0172996091a0aed27320b61ba40eb405584d60cbcab04039803200e431a8139002e01cc10a8019061a532a01cc1390032049c3128635007209ac14a827300aa04841eb83e906ca0872090c41b0242591c20b8a9b2ac100e631281cd0cf60e542e48635049e1bb414e807300ce4b2c159803905ea513c95a854b2a3a1acc98c9010827304e4312816f02ba0c741ca80870106280400c812705da08c20aec16f02721c7c29781391c5a006409381c107d205720e0c139003218d431281c10e42049ca2a821d01b2083210ec637053a2d2c6dc914508c643d209cc139003208742ed801900ca0b2e84e8247842a01ca032c01923b2049ca4b8064843b18d410e826b0b5600646bc82cb0651087609c80190c6e02143eb821d0652525c123879d2d1213a2123c0190c6e02143eb8139048e08763129801287a01b42d9821d03f214cc0eb41f98cb25b1a09cc6250c6a276400c86350c4a07e4093816f0c6a189409c94972b82091a197c26b079650f2196c4370a710ca600c8126863b162400c86f1090e0b2c09342ef8cae0bba0d7c1af1f650c6e0cb84d1168d042e0858a2a862f093c2f243158d963e92187d17d230a3e948bc855b206d0c2ea8d83fe85ff0a7444c41af835e01ca17dc2c3152d010e32d80430af10bc6113882b111e0bc43a584f1216a554489242f1844e20bc47f955d23ee429a00fc01f104500a600f802885df1adc2d8407b803e01ea044c01f0111046635b811881ff007c07f4067803e019a099c01f02650bb635b83ce85d3007c35640f9803e03e2173c01f0e35024600f80908323007c0c840b1803e02c216dc01f29250b5e35b873485a71adc2f942d18d6e0ec2166c01f06a9012e35b804a85971adc34c4255803e0952140c6b705010a6e35b829a8483007c120418f8d6e063a163c01f0b810af600f89328557007ca3f42a78d6e0a9a154c6b719910a5635b8ec0851b007c372428b803e338a143c6b706f10a1635b831684f3007c5fe4277803e29b2138c6b70ef109b635b840683fb007c0fe42658d6e4262131c01f0fe5065600f819484b71adc60040b58d6e02d212bc01f15ed047e35b811e848b1adc4ff42438d6e25b211bc6b716d908c635b89d4845b1adc6d2421d8d6e205a10cc6b70f4d085600f8da68427007c692420f803e2562101c01f1a9107e635b8d7a83e7007c3fc41f1803e52d20f7c6b71625079e35b878e83cb1adc51841e18d6e22c20eec6b71289024e35b809282fb1adc0be41d9803e159a0ebc6b71ca5073635b8cd283931adc39c41c18d6e1b6a0dfc01f0a4506f600f97b482e31adc0b841b98d6e478a0dac01f28ed06c600f949c835b007c33c41a78d6e3da2016c6b70059069635b85708347007c560419d803e2b7a0c5c01f15e5062600f8ab88307007c5634181803e2baa0bcc01f15a5) (q (ReplayFast.packedGroup 6 0x93c844842f1772277406e4019a0423ed48a58a8b21f100568858fb50082489c8a780bd229629041d14001815e027c0108551007600040358359019e029a000c0e7002a00ec04f802100f207a42d285510592023432580690002006414e91cf297258ac075402181a200840008069003252c441f809f0076039ca65826f2be900860688019000200ec108809f053a473c0cd802081a303441ac803b019e02bc01d80d281a35414073809f007603445b194cb01a7084456140d18076033a04fd5050076033c04f807101a101a601d80150002039c00c80af0c36040c05e85a70b52169403480d3085e027ca82927328d22f9c3c3894721e5034e09680ae8163164c19e40a780f215441ce80c30002039c0c480ed1e8d023625094692ec101ae0738b6280771f2c01d806b039d01ee0038cfe80d7079c01dc06b00f6039c00a807303e6193c3ce80010076172c129855080f71f2c053406b8f96075a00ac7d103ae1f442a084e512a6039cb7980af1ad231dc25a844509f60054a6d865300e6000ca8293f70002035403d806b011a02c43558c470112320a058cf0102123df203dcc9118921ef403d4089829e1df4469887f011102360468c41086630fa046c06b03be02346418c7502523212046c14f08661cbc63d877f18f901ae0ce8151031606040bf817480b7102406140018002005403580b100e60004073807101ea541406980c3073a023400080e700d601cc058950501a6016c05f82630556011416389c50d4206dc07492730ca20b32035c0e700021f8c4e287cb057e0d4c04980010162039cb79807300d603d4a8b808c81630004073804501160174058400180021f2c05380010232172c073879d0c9e094c1008078823301ac00040d3855604640f940c5a5a6031406981a682330c7c131400181ce5414000816f023201e422180af017a47f46c180730456033c5aa820282330804b5440018c9e576ca82800101ce16fc39b935904360ab4b15813d09b20a6208bd51b02ce2aba076c10900e5019609c829d00ca16240c880a30b3d01960768055053a00ccaea871f00ae054c03240ed80660fd4c0440d1954a030e03e90e8812f2f345e18425030501f676a80c300fa01cc07680d1012d03d604f8b08812f03d41f8809730120f9c02381158116235c29c40f5812e03d435c90f3008e1f7c08a8159093a1e8c0de8538822b1bb47fd40f581ea04e408b40f5a1e6545c459846b197e1bda076c0c301da3b52068c0d1018503b607680f1849e545c26640ed808e4fe4a8b871f172e0346a8b80f121ed01f6068807301da545c07a903707ce0f8c7b2917d1f4a1d2c03e40f5aa2e04e4330867300ed03c6330812e81db546ca8b918522e61984a8d80472a2e04bc03b89a7002a1b3416340d1aa3643ec06880730756155c606951b008e545c07680f1015e14e411c82b881e3150433e8791139503b61f88c0d01e23e9407a824f108e20bc47f951b04720eac2ab8553181a545ca8d80ed008e04e410782b903b64b4485d8a63250e185432e853881eb0eac2ab8bff1346059c02e822481e3545c09c85831e3640bc8168479025e269c7f840d19f4a545c023813901a20fc40b2824900e603c42c1903308be000c63783911bea127c0738a1081e303c48b38cbf1ec503c641f893881bf0bd4170811481a3546c06880472a2e04e41fe80df049e0c5c35c8bff00060ae410140dfaa36011ca8b8073061e1984637801501ce0b1a068c76f1f49030e09c90f8811f15d421d822280fb11c406140518cc200de13994cb006d00c602885e7011e00c403e919b0fd647ec47682d9050502d667b94e70f120342042cc6f12ce31b2003c00709420d741b3815b094202141438e0c810b0d741b3815b0c9a2c240394007810a0d9c1a880330d8202d413888b9000e037c8e793e301f65ad206fc0330d821f141f883612e965d3c95a4021a5920fea003c085016a1b0414d87c5068e1b742ce803304e20924ba281dd300a008445c80f101be249c00340f183522932003c085016a1b0414d859d006609c41249745004222e412786ed01be04645ed80070a361e9422d957b1a41037e1b3835104d6557c5f88126816b0d9c1a8835d094200cc36087c50b2e025406f812706c202d407a80f1090e111422b8249256903c63e280330d820d84546909d09ca2e5410a80f101f233cc0a240df80661f1410e80de810b00cc042815f046e037e000836706a20d741b487410e1e037c8e74237810a1f1410ec64f050e4caa0afc367178902161b4835d06ce128401986c10f8a0d84042415b83fa1f3a078c15b174a2e1452d8b74810b31bc636821d01e20214b9640f1965a057c07880ca843b07f45de42198cc22e5206dc04501b500761bf801c841f059416b41f18032176a0f6c0190479079600c8544810307d404041db8f460c42076c60301d904862aa812083b3006438c41d7803248320e7c0190ce103360e880cc838300644e641b7803221b20c9c01904fd064600c97be82ef093c146415d80661452098c5db04f104862b282a881ef098453240c38b0248b40989396816b2bf45f840b18fc64bfa051d6f30065019663882bd08d501561c4803280733c5c80f901111f2404a019c03900320194019823d0b12028a019c0330072006403280550b1e5a544e686050147049c551815c80ab) (ReplayFast.packedGroup 6 0x12c2037c0250712322a018d35700a500962958025169600c2012c0252fca01bc250852b024d01be0378031804a39b4018406f8a562d2c27283b3041900c603b818b084e4dcc62440259922009403780ca804b00c4012803c80633064648818b00ee109c0fb80310b7a02d4037c4a918e500c664880770316109c0fb852b00622fec0378c4900a603f410280cf1b6e064447281c5029a201408981eb00e24b7a067c4a1030a09f2037c03117f63244368818b03ee14ac067887910be01bc0e280e506121e5c633406f831601dc21381ff09421efc03797d28063324403b87bf0316109c0fb852b14a6293c31f80e301c2312406797d3072e2b34489947d10ea16e42dd82a3251621a401882c081c3324407084a104fa056491b40e180ee18fc36883730f7e062c21381f714a6293c6db80b519e6335447188df0b7216ec48f87690e06178c33f92428197062c03b8427192236dc475887f11be4a2c0fb80cb238602d462485b70b7a2e644908bfb01c659b416040cb831601dc2138c911b6e23ac43f80e11a263124012c35917a20094065835b168103860c58077084e32446db88e5121a237c9458b9901c2038c160818f06dd03865fd892101c10646368818b00ee109c6db88e310be14ac184822901f500961ad80248197062c0658076831f16dcb36418d823a068c2138bac804309cc079801500e604b43308021203d050e25c803281e7532c079813900660e240c68a4a81e709cca65829d0c6e00cc1c4860301e62e1c0c48b9909ca140c0fa814281e700cc03981391b6a04c4a2c80f2831b028c02b41818dda4b9a0bfcee91d26489c76b417780e6041c0298033002a02f410082f51a8a0cdc6074175820e01ca07fc0d100e5025e07f8b3a8003000404b411580020452048c0010121057e000832c810b00040424029800200a200fc001003d03fe00080fe826b000409a415b8002397203bc00100ed054e000860e8203000408041518002131a0a7c00105d1052e00082e681f7000407d400d800200320a2c0010d4504f60008c6e8263000412a412d80022e52093c001048104760008bcc823700040bb411980025f4208bc001026104360008cce820f00040fe41038002065207bc0010ab103d60008d7881db000408d40eb8002372a074c00104ad039e000891a81bb000465040d580022d42069c001060903460008214819f000410540b78002121a057c0011771027e000845081370004afd4099800214e2047c0010bad023600087d680f336fc80940498002151a01fc01916320124078807100fa01e401f8139147a57cc4188865064a0bdc38f8b97010609ac551800101e204e451e804700e606c40fc82312402072c1f188ba807f000400c8b190e3e04e400a8fb30a1a01ca00cc001009204e400a807901e2059c080808d007e3edc18a8b9705ea023c51a8f092b5a20bc47f80b71f620f8c00c8fa8811f000409c83f1013206bc1688c6f0276115a01fc001011a01240788139002a00fc047809900e60b4410c408f800200fc046804901e2023c10780ce811f000409c808d239e02ba01fc00100f200fc046804901e204e451e8015024a008c5ff8c2104d606641d585550136027c04780af856a02bc5e6408f87ce0fc403982f1011e447a04fc04917fe09ac1d58555013e0ab40248bff04d604e41d58555013e008c06882c317cd034608b8048813f008c14b82990586063204dc139002a0a7415282a1036a3cc414b8a23058623f2046c079009203c409c8a3d1f66023404d829d2bea5d0c06d8107041d026e03c8049011a020c8a68fb302ce05940238939226e0eac2a98557031e08e4000822d03b64b449438126811b000402480f1229a01e47d98847105620dc0b3810102ca04e451e801500e201f44d189a70d722e5c02e9087222e37f411982f905ee0adc87183412e8642c449c85e7226e026c35386a51411012603c80d121ee027c8a68ee5155220cc40980350b0a180c0468f5700920f9c1f89121023a45140a5955d21623ecc14e81ad08e20caa046d14d00e63b9455488330ff6204c29b8cbf011a44841f1914481a30004a658273019f2e54057c0af00e502de152874b2452153c38340af80ce029e330801480f300040398079203d027e09c8014811b45347d98471016d01e6033810d002901ae000810d00e501a600085da80a70004093404d8cc201ca020c57f24660e9a01bc0010b1200ccb4084ff0c1e122446d402180e600dc33081c6803332fc0394015803245047da80151dce43e4810825d004201048a58273151603dc418911910ca110c8ec82f7064a0c84376837f00e9010600a8ee704ba3ed405e914f29d6085c22f804d00a644e4a909118804340847739089079215ec0968a3c80332be400ac021002a00648a040158002005412790210042442c7da846921f2533412885db211225f4aab829d01290056810802122163ed400a8e3722810056010910b2042161c7da95f3002a20ca010c0011f6a545c8a59021007e15ec07890f9151620c443280212282546c0b383c10202144c192837f00770bdc01e4021a042545c8a58fb521f22a2c41687dd10622194419881301e215ec01f86fd1b0e2c6c192913922320bdca8d86b90b6a09aa00ac88b002900660008015111a20d47da910b2042161c00c80bd229e43e4b17884713f2)))) (q (q (ReplayFast.packedGroup 6 0x1ca01bc2b72ae100461b3802480030df4008804b017a00042c6951705ea04641348551021a054409c833b056a166c09880728027001c0ba40118002545c00382691a8100061088001287a0df425981770b1a0004108837d23d2004ca8b8037017a0bd402580d30b52019c50680650c861672000c58d01a60844003837d017a0bd404b80110002019e025813905690046039858d0422034c1be80bd05ea025c0258717000e019c15a8121020e0734a6d83892a562c1c28c8011118a07e204bc0bd0b520cdc2cd806501361672000c00100e501b657d806d0b660dec17d824c811316dc07980a68103001c1b2805f022d01be0198400803f007c048807280a3074c060822c803f5bcc039819d187a536c01280770f66017c59584f900d2039c00f8c41188e1aac02881091595007e2819459003e46c2028d6f3188e039c0348077170e001c04b8bff00de0e74040805128b230f414f8e332a9e113a028c05f1656536c01280770f72039c25084b5187a30fc35584f90d9e1bfc49188c310e60144044409781ce01a47724089a8b23102040c19d0102311c4c28c3a80df01bc10396d3170e03c40738069221101be5c3806f02ce12e425a806901ce4424034805f17fe10bc1d5951b1346269c347855700ba141412c86cd12f6037c0cb845f08e2140c8dc406f80de12e4073406f828a3b92035c09718ad019614d85fd0392258202cc0a1014901561eb809880a31b3c2528640809b1b04138402d85e632f2015d74f1c660bd2014c0c319fa3e9402d932480470474003c00700560a74011804d002a473c01694b1019e00fc164837500520222016c04d01960134015802d017a57d451a8015000e008c3ba872d08de28dca8d805100e50136003829d009a1dcc099404d80660e2414e80070272008c02b8b54800f00ac0168143000d008e0328055027a0054011804d00b1008e09e80150c1a01941ae816919720e24659802b239e00b4250829d0d4202f470797a7068a16f414c8ba30046083c1394065853a0194035804d005657d401682f500de5d2c1a882ff015a03aa037c29d00ca01ac015883f1d86055c18987a30f260bd451a8015016a04ac09e860b0162426c51b406baf7604cc17a4065809a04f41798059002a1a3c0194059807e00ac301860d297e52f451a94b11c2a28da026c02b053a07948e7804d1a66016403495170281016601583fa809b0554016402b80b2014c0358059009a0274055802d053a01bc07e94650cb221c420e84b702b225c40d5828b0056186c05c80650e7900ae0ac81ab051600ac2478347096e493c2468351011902e613a8555051e186c13980d517062c5c5cf941f173901be14e80e9002a01ac09e860d00b2013401684a12a520d44081406b80b20134025802d053a01acae892b503860194008952100dd01ae02c804d009600b414e80bd00ca4724035848900df0dd4029406b809a0a74ad0821306d2086a032c059009a012c1f581c3008a043a02cc04b053a03a400a802d00be12d4109868f022256848e4877501110136025829d01d2005401680b914be15fc026805900be12d410995a12f3201ba02cc02d009a02f414e80e90096297c00a80b900b21174237806f109e03341f581b3021e06d40b3853480b300b4250813d006205246368cf317dd013614e80e900b25d0c00a80b90096297c0b08473009a04f202cc29d01d2058414e80e9002a02e40258a5f08e601642bf8a3f005a04f4070860d0302489c4468835110622dc447806900a612ec127840308ea211c3698ff7201a4064ab6974f07ae405202cc5b7053a00b4250820700be12e406d920307123b1a025cb2100b100b614e806501d200540b78045046a044c016809d0096545c035974280970a7403280e9002a05bc0228235022600b404e80b928564dbc51f8a5f08d215fc1d2888d102a561c08d8745024e0584179804a824f1bec973411b853a019407480ca8227008c0f08212821f046c01040e98066017c1fa980929b6036c072c1ed01e5038609e860d17bd035e1c4816f096a12e46c18449021d001e03280cb0972001a032c0d701c2019400a80e10111038e07482aa81c303840718a3701ae0df401f40e381c2005406b94b10afa52e43a2846716220e9444489070d62038400a80d7296252e437d94bc81c300cc3bb830681af0bcc0b7829d01ae473c07083512e964b2418540e1853a032c06bc03300aa1dcc0e0819305e6017c1b683390685033e51a8473146d032e0448014816b40341528f4481130094306807680df406415090aa80b3080401f404baf364032024c38900ad009e080804a804b01dc0c580251916017c1038b4100de31243e08049011202d401384b9232a040460c84e506322d745cc8bd1018201645fd804b85de012a00dc0110036020c0b840b5804a322c0378c490092022403b87c10316324418f8b9900ea01645fd4089ade60072024c06f18920094645805f1682062c03b8a8910f2230405a80492de632440019459190a13bc2078c7d094a10cc3678481075a022205ac06f1892062c03b8a8910f6243443e8873004a322c02f8b41016a4fbc5be80d718ce2feca2c841b190a0f1c639817b09de132205ac025191602d4b798c90816b16dc03b85bd173202d40388272816b01bc624818b00ee1f040128c8b00be2d0406189bf073a) (q (ReplayFast.packedGroup 6 0x1a1c0048f56805b00341398001000e00b41278043043e20cc445800d282e3b5a016c03b005a00cca6d858903b2000401a824f000e011c10f400982120024c08404790661fbc0068269006a093c00b8afb2af201e201dc035049e003400b82f504d2001c10f88330fde012401d9579008e2da48c3804d2341012600b82f5001a09a4024803b0b0200d41278007043e20cc44587ef2af2385c01690fd009b005ca1e922b001a17d409a4049849e001cac6803b1f4d011e0068b56802f0bcc00b8001007d00ee000802c806300cc25c8028805b003413940298066536c05d401785e6005a011c58b011d005e00c8017001a008c01994db05660392011c023000e553c0144023805a008c016801705aa0034062834d06b20d9c059402d800e56340068269008605cc003822310661fbc0068fa7221a3b5c970821721fa25c495a4029801a04fa00cc00d02dd005e00c80170066003406b90e8802f05cc003800d16f620cc4458017027e555c0bf825d16a9005e00b8019800e553a00bc017002a357c1678072802f3b5c006c01900e2005c03e800d005200ac0244019802e0034014802d040e011c0df833927f20062016c00d040e005c09c80290756154c2ab859305ea0d3401681d500960ad413582c32e0900b600680170756164c17a8207027250c4171804b041e0ad2013c2070972030401389e2802f00341c480310052001c00b85df10622194016854880635bcc006402d802e2b0c016803b064100be08387ce801b001c0ba8029009a0d9c02a802f001a086c018405586ce00341ac80d9002e01940148055005e001c00b82092e0a1e0425d8ca680ab00440178029001a0d6406c801700e201ec17980551fae09ac04197052d8e00a40068071002e03641ac803300f600bc1a6805504d61aec5ea82f300da275c0228053083a014408f8605033e2a7426a8c68805f0d9c17a802900661afc00680d906b2032400b802f05a20192017c125027600ba02ac0bf01a2120c02e400d80520034026d51b007d0036019836706b2015415a8365000e00a400b806105120034026805b2eba5cca02dc0d10dcd0136003802900e209ac043964d05a20b1416181a7009a01bc082805a80df02340b381231302556c08282dc801b00cc15a859505ea0034144826b05a20bac17d4061806626d202ec12d003e234407c4055805200ac1b28367006610041fd807300aa145a026d5571d86030a016c01700e22da400e80c28057011c2b18167020100a60008017005200ac05185c9005a1c2c05e87110d82024c55185f7009a01cc1fd814f076615ac0be91d6809b028c00083f6805b005c014802b2de639b4051800100c20134016818700ba07ec0a5402d8146001c00b800102e60884418886505ea1bb425084b7005a555c8748327010a0522030c2f5010e099cb7985cf0146001c03084b7026e01cc0a7810728ca0484af0898707d62f9a030d6f3000e2a8c500805d03f601cc0a7810723ae0d9c28b405dade640ec13281372bc2014a015c0f500ba536c030843d0055018620794db0002000c07b83e080bb005c000807300ba001c08383590122007417e405d817a162c551815e805f4ad404b402b881e0bd4000844902161a3a014c0692de603fa00bc0b100ba0274127809900a610bc05280f1010207ec0b3801700d221c436f815c802f02040b381d101320184127808b005e026c003809d002e017400a81a11066222c0588c59085e02945ff963f01e201c40148499212e34bc015849300de14242678347011a02545ea8ad680530b7c014408181320184127808b005e001c04e801700ba00540d08833111602c40298c59085e02941618bff01e201c4055808102ca05641ea80298152097c01440ab80d240ec438408182da07ac12780070d7e53345bd8833111602ac25b80b504be02040549641063502d694d80c2815725ec05540b1849e2ffc00380f1028a103c16f80ab8152097c56140a9aee65daa052c24f002e4eac2ae8890802f018401994db002e081ca18824b0aa6076204ec09900c2093c04e8033002e081c077409d81320184127800701e2017415a80a5013a0254a898bd7006212e4551409d813a553c88440a5849e0ad44be809500d10266127800701e2017484e87a90142026415a80692de6041a050c0a303e1026638287a908020fec054889128ca285404c409d849e037204dc24f06b2001c7368389022d025e51f8007044e4acc585405d80ba093c3f189c5213a03c4034809700e501761278af5049e00044e28a13008a284403489d71356017405b8bff000e0004b798073029e04541eb81ef07d611342c584552aad025e0a784030b8d01965c9812d0312109c0634023800e2d8a008c02307120042011c06517e900465f480970142001c0bc802300222c8a011c097000e2ea41b58022812f025c5fa40678e52019a04bc097069a028404d802529b62fd204dcbe5012e001c0398179084a2fb4a2c8bf301360d94591409b8e5234b46f2847a80cf415435092ba80470d94295809b00ce2dc40118baf03460634052896726e6027425084e5163a0ecc0b540a5800e2e9a050c067025e2dc204ec007023a21145d34067849e019c04dc359012f001c5d4406780ca2fd4b79801f16e201dc0348bf90b7a0c7c87b406580ca01da008c84500222ea2032c179084e) (ReplayFast.packedGroup 5 0xd941b3834d06b21be416a80ed004a007c3a98c32800700640008003017a0bcc0264003803200040018f37049e01cc1b383650002005c02180090d1e0574071400380060064127800980020acc0b982ad00b6018451f804300e6002401d8473074a220c447800f0092002c21c400f802e027c1f5802f004655b453e84032c1a00b2001c0190002093c00b800302a605cc0308035009201fc039400380e6005c04f834d0c36000402d8061008611cc00780030065003e15a83fb00b200dc1178a1b0021002614e806100860054ae880550012003c2a780408033093c00c8047002e0d6401e905b00ee01bc01480a700e50066023806f00b6010c01f86f900c228fc1cc40178056009c05b80390b1602bc0d285a7017a005c00086ed00b60184023802f00ba00b423482bb0032009c01c801706b22e3414985688057009c736803100ba016c01c816f17fe00ac0238061118e5e642348019171a15a43c095a08063009c01c84b900a612dc360802500ee1b0c35d8031002a18240dc8605008a00ac025824929960d9403e8b14808b016c0308a3f2f32385c00c888d2b422a7440a8005024a015427c814680730d9c012802706b2007c02d804305ea00e41a682d500020184965847306061d4c616403985ea010c02d86ed0e3e00fc46384b7147e06ec2248018804f0d9c0128027000201841ac80770dda016c51f803900ba11a461e814906ca2cd442283a08073016c1b38025004e0004030804706b2093c37684a10e1e1c5c05e836500860bd41a69751244e19ec340888d039a006443385dd2a7e005417b800906465d3c2818066804f009c02781e3075609ca013c04f049e1bb41358e2d04e601b401c8045004e014c028841c80db013c38f86bb04d6078c179806c809f013c056803e809f01bc02d824f0dda01844638a3f2bf2385cb0a854d0b32220c017802d116e50f44b88475009e0062035c4b900f5009e10384b90036009a033c0bf00ee00945a5806b270a4b9443a8877185e21a448b8066809b016c02e804d11020182004c009264d00e60048038802303ec008407580ea004203ec0092f4101ee15b89e280f30adc0b1407185220042037c009203d019611d801080c30024808405d8012406a02dc0091f110156004901c809b0024806404980123a9a023c009201d010e0049022807700247fb403580123c5a017c0091fd900b600490128047002480a4021a40a004200cc00920310036003802e801300b400480a10012003407940178b52008a004c00d002e0bd400c80bd299600840168017002a003417a8019017a532c003861910661fec3f7812d00963c1c00380730112))) (q (ReplayFast.packedGroup 3 0x6c135871f00d638b45518065004201c4049400f808e0024005805d000e33fc0098017003a128c0138abb001d005e003802b002e006400988450049000e001815a8057000c08e40298006041a013c0031639008e00180dc803f000c5e7401d80062f1200cc0030305005e0018bba8027000c5e5400f80062f1a006c0030025002e003800b29b612e425a805f001d002e005800c801f000c13b805717762f3c0128bc502522f1a006c003000e041c25080570e8d002e00184b909420032004c0570007002400b800300d20bcc1ac8047003e01d401e801d00f21e04a658d8300c5002600b800300d201bc021804705ea) (q (ReplayFast.packedGroup 2 0x328c3e692bd002a107c84e80028003000402396f300110006005816f008e0024003802b0026099c008863f005200cc00a800100c215fc376801300020184005805d008e001c01585b7049e016c51f8469074a2234433800526620c9a009c00b02de001c007800b040e0304168804700de017437e801f040e) (ReplayFast.packedGroup 1 0xd0712000c00080692de60032001c00f00160004003806f004600040b794db0146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37478 : (runProg 6 (evenMask 217) (s37478,get4 s37478 0) p37478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h88 h90 h92 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R (R Z7195 u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4456,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5495,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2750,(R Z6478 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u76 Z172 76),Z3620,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u76 Z172 76)⟩,⟨Z1046,(R Z4670 u106 106),Z1046,Z1046⟩,⟨Z2210,(R (R Z5780 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u49 Z2920 49),Z6723,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3814,(R (R (R Z7524 u24 24) u88 88) u104 104),Z353⟩,⟨Z1355,(R Z4887 u106 106),Z1355,Z1355⟩,⟨(R Z2373 u38 38),Z6043,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3093,Z6873,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z632 15),Z4138,(R Z7684 u92 92),(R u15 Z632 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5248 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3235 63),Z7033,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z27 65)⟩,⟨(R Z886 u26 26),(R (R Z4515 u36 36) u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2038,(R Z5635 u106 106),Z2038,Z2038⟩,⟨Z2783,Z6566,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),Z3666,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1083,Z4724,Z1083,Z1083⟩,⟨Z2242,(R Z5838 u106 106),Z2242,Z2242⟩,⟨Z2965,(R Z6746 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,(R (R Z7543 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5087,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6091,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3122 u92 92),(R (R Z6910 u82 82) u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z689,Z4182,Z7766,Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5296 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6335,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R Z7253 u82 82),(R u1 Z44 1)⟩,⟨Z961,(R (R Z4570 u36 36) u100 100),Z961,Z961⟩,⟨Z2122,(R (R Z5712 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u63 Z2820 63),(R Z6632 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z276,Z3719,Z7445,Z276⟩,⟨(R Z1154 u24 24),Z4784,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2303,Z5857,Z2303,Z2303⟩,⟨(R u90 Z3004 90),Z6777,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z477,Z3886,(R (R Z7559 u24 24) u88 88),Z477⟩,⟨Z1490,(R (R Z5156 u36 36) u100 100),Z1490,Z1490⟩,⟨(R Z2504 u104 104),(R (R Z6144 u74 74) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3166 127),Z6944,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4276 u36 36) u100 100),Z7847,(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z5371,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2670 u36 36),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u63 Z3273 63),(R (R Z7117 u74 74) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7290 u82 82),(R u65 Z117 65)⟩,⟨Z986,Z4632,Z986,Z986⟩,⟨Z2147,(R (R Z5764 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2871,Z6688,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z305 15),Z3759,(R (R Z7497 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R u90 Z1262 90),(R Z4852 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨(R u127 Z3051 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4010 u36 36) u100 100),(R Z7648 u92 92),(R u79 Z556 79)⟩,⟨(R u94 Z1541 94),Z5197,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2532 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u94 Z3212 94),(R Z6974 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4348,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z5433 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2701 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3324,(R Z7164 u74 74),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7200 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R (R Z4474 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,(R Z5601 u106 106),Z1989,Z1989⟩,⟨Z2764,Z6536,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z184 76),Z3637,(R (R Z7318 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1052,Z4682,Z1052,Z1052⟩,⟨Z2217,(R (R Z5784 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u49 Z2930 49),Z6728,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z366,Z3826,(R (R Z7528 u24 24) u88 88),Z366⟩,⟨Z1366,Z4897,Z1366,Z1366⟩,⟨(R u102 Z2382 102),(R Z6054 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3097,(R (R (R Z6887 u24 24) u74 74) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4150 u36 36) u100 100),(R Z7748 u104 104),(R u79 Z647 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5261 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2568 113),Z6272,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7223 u82 82),(R u65 Z31 65)⟩,⟨Z917,Z4530,Z917,Z917⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5653 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6580,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4760,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2254,(R Z5844 u106 106),Z2254,Z2254⟩,⟨Z2976,(R Z6751 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u1 Z411 1)⟩,⟨Z1447,(R (R Z5128 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6108 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3128 63),(R Z6916 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4210,Z7786,(R Z695 u30 30)⟩,⟨(R u102 Z1757 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2624 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R Z7263 u82 82),(R u65 Z68 65)⟩,⟨Z966,(R (R Z4578 u36 36) u100 100),Z966,Z966⟩,⟨(R Z2133 u106 106),(R (R Z5716 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2834 127),(R Z6652 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3727,(R Z7472 u104 104),(R u102 Z283 102)⟩,⟨Z1174,Z4791,Z1174,Z1174⟩,⟨Z2319,Z5865,Z2319,Z2319⟩,⟨Z3018,Z6784,Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),Z3931,(R (R Z7563 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R u94 Z1529 94),Z5169,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2511 49),(R Z6150 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3189,(R (R Z6949 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z738 15),Z4294,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1885,(R (R Z5377 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2682,(R (R Z6379 u24 24) u88 88),Z2682,Z2682⟩,⟨(R u127 Z3293 127),(R Z7133 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z7294,(R u65 Z128 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4640,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2151,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2151,Z2151⟩,⟨(R Z2884 u24 24),Z6695,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),Z3763,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u15 Z317 15)⟩,⟨(R u90 Z1268 90),(R (R Z4862 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2351,(R Z6002 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3062 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z4022 u106 106),(R Z7662 u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5205,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2536 113),(R Z6199 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u94 Z3216 94),(R Z6994 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z755 79),Z4422,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1958 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2712 49),(R Z6402 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3328,(R Z7171 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4490,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R (R Z5612 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2774 u38 38),(R Z6544 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,(R Z7340 u92 92),(R u1 Z201 1)⟩,⟨Z1065,Z4698,Z1065,Z1065⟩,⟨Z2224,(R (R Z5788 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u113 Z2946 113),(R Z6733 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3831,(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z377 u24 24)⟩,⟨(R Z1389 u92 92),Z5060,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2389 102),Z6066,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3108,(R Z6897 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),(R Z4162 u106 106),Z7755,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5272 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6299,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3248 127),(R (R Z7048 u74 74) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u1 Z36 1)⟩,⟨Z937,Z4546,Z937,Z937⟩,⟨Z2083,(R (R Z5669 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u102 Z2795 102),(R Z6602 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z258,Z3691,(R (R Z7408 u24 24) u88 88),Z258⟩,⟨Z1112,Z4765,Z1112,Z1112⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5848 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z2988 u26 26),(R Z6756 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R Z1469 u30 30),Z5144,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2477,(R Z6118 u74 74),Z2477,Z2477⟩,⟨(R u127 Z3151 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4234,(R Z7827 u104 104),(R u94 Z713 94)⟩,⟨(R Z1787 u36 36),Z5340,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R (R Z7276 u82 82) u104 104),(R u1 Z91 1)⟩,⟨Z972,(R (R Z4586 u36 36) u100 100),Z972,Z972⟩,⟨Z2139,(R Z5736 u106 106),Z2139,Z2139⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3739,Z7485,(R u102 Z289 102)⟩,⟨(R Z1180 u88 88),Z4797,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,Z5939,Z2328,Z2328⟩,⟨(R u63 Z3025 63),Z6789,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3955,(R Z7572 u92 92),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5176 u106 106),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2524 49),(R Z6162 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3200 u30 30),(R (R Z6953 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),Z4306,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z5381 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2691,(R (R Z6384 u24 24) u88 88),Z2691,Z2691⟩,⟨(R u127 Z3298 127),(R (R Z7152 u74 74) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7300 u104 104),Z141⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4652 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2155,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2155,Z2155⟩,⟨(R Z2907 u88 88),Z6712,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3773,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u79 Z334 79)⟩,⟨Z1287,(R (R Z4866 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2358,Z6015,Z2358,Z2358⟩,⟨Z3079,Z6854,Z3079,Z3079⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4032,(R (R Z7669 u92 92) u104 104),(R (R u76 Z616 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5212 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6212 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3220,Z7007,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4431 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1968 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2731 113),(R Z6424 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3359,(R (R Z7176 u82 82) u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4506,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),(R (R Z5616 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2778 u38 38),Z6552,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R Z7381 u104 104),(R u65 Z221 65)⟩,⟨Z1074,Z4712,Z1074,Z1074⟩,⟨Z2237,(R Z5821 u106 106),Z2237,Z2237⟩,⟨(R u113 Z2955 113),(R Z6740 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z390,Z3848,(R (R Z7537 u24 24) u88 88),Z390⟩,⟨Z1399,Z5071,Z1399,Z1399⟩,⟨Z2401,(R Z6076 u104 104),Z2401,Z2401⟩,⟨Z3118,(R Z6904 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z671,Z4174,Z7760,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5276 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6314,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3252 127),(R Z7058 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R Z7236 u82 82) u92 92),(R u1 Z40 1)⟩,⟨Z949,(R (R (R Z4561 u36 36) u100 100) u106 106),Z949,Z949⟩,⟨Z2107,Z5694,Z2107,Z2107⟩,⟨Z2801,Z6615,Z2801,Z2801⟩⟩,⟨⟨(R Z270 u38 38),Z3699,Z7419,(R Z270 u38 38)⟩,⟨Z1141,(R (R Z4774 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u76 Z2287 76),(R Z5852 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z2992,(R Z6761 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R (R Z7555 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u94 Z1479 94),(R (R Z5152 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2493,(R Z6132 u74 74),Z2493,Z2493⟩,⟨(R u127 Z3162 127),Z6937,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4266,Z7837,(R u15 Z727 15)⟩,⟨Z1809,Z5350,Z1809,Z1809⟩,⟨Z2652,(R (R Z6368 u24 24) u88 88),Z2652,Z2652⟩,⟨(R u63 Z3269 63),(R (R Z7108 u74 74) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,(R Z7282 u82 82),(R u1 Z103 1)⟩,⟨Z979,(R Z4624 u106 106),Z979,Z979⟩,⟨Z2143,Z5747,Z2143,Z2143⟩,⟨(R u127 Z2852 127),Z6674,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3747,(R (R Z7491 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1254,(R Z4831 u106 106),Z1254,Z1254⟩,⟨Z2340,(R Z5963 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3037 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3986,Z7620,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5186,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2528 113),(R Z6172 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3208,(R (R Z6957 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4330 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R Z5400 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2697 u100 100),(R (R Z6390 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3317,(R Z7159 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3616,(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z163 u12 12) u36 36)⟩,⟨Z1031,(R Z4660 u106 106),Z1031,Z1031⟩,⟨Z2197,(R (R Z5776 u36 36) u100 100),Z2197,Z2197⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6717 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u79 Z343 79)⟩,⟨Z1343,(R Z4883 u106 106),Z1343,Z1343⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨Z3086,(R Z6865 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4122,(R Z7675 u92 92),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5237 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6227 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3224,(R Z7021 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z768 15),(R Z4444 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5471 u36 36) u100 100),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2739 113),Z6444,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3376,(R (R Z7190 u82 82) u92 92),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R Z7196 u82 82),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4458,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1977,(R (R Z5588 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2753,(R Z6486 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u76 Z175 76),Z3632,(R (R Z7315 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1048,Z4676,Z1048,Z1048⟩,⟨Z2211,(R (R Z5781 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u49 Z2921 49),(R Z6724 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z3816,(R (R Z7525 u24 24) u88 88),Z354⟩,⟨Z1356,(R Z4888 u106 106),Z1356,Z1356⟩,⟨(R u102 Z2376 102),(R (R Z6046 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3094,Z6879,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),Z4142,(R Z7685 u92 92),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5251 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3237 63),Z7034,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z887,(R (R Z4516 u36 36) u100 100),Z887,Z887⟩,⟨Z2039,(R Z5636 u106 106),Z2039,Z2039⟩,⟨(R u102 Z2787 102),Z6568,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R (R Z7401 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1086,Z4726,Z1086,Z1086⟩,⟨Z2243,(R Z5839 u106 106),Z2243,Z2243⟩,⟨Z2966,(R Z6748 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3863,(R (R Z7544 u24 24) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1416 u26 26),(R (R Z5092 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6095,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3123 u92 92),(R Z6911 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z692 u30 30),Z4186,Z7767,(R Z692 u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5297 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6339,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7254 u82 82),(R u1 Z45 1)⟩,⟨Z963,(R (R Z4572 u36 36) u100 100),Z963,Z963⟩,⟨Z2125,(R (R Z5713 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u63 Z2823 63),(R Z6636 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3722,Z7451,(R u102 Z277 102)⟩,⟨Z1167,Z4786,Z1167,Z1167⟩,⟨Z2304,Z5858,Z2304,Z2304⟩,⟨(R u90 Z3006 90),(R (R Z6779 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3895,(R (R Z7560 u24 24) u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1499,(R Z5165 u106 106),Z1499,Z1499⟩,⟨(R Z2505 u104 104),(R Z6146 u74 74),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3175,Z6945,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),Z4282,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R (R Z5374 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2671 u36 36),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u63 Z3274 63),(R (R Z7130 u74 74) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,(R Z7291 u82 82),(R u65 Z118 65)⟩,⟨Z990,Z4634,Z990,Z990⟩,⟨Z2148,(R (R Z5765 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2880,Z6690,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z308 15),Z3760,(R (R Z7498 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z4855,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨(R u127 Z3056 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4012 u36 36) u100 100),(R Z7651 u92 92),(R u79 Z557 79)⟩,⟨(R u94 Z1542 94),(R (R Z5198 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2533 113),(R Z6184 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u94 Z3213 94),(R Z6976 u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4352,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1955 102),(R Z5436 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2705 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3325,(R Z7165 u74 74),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z7201 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R (R Z4476 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R (R Z5609 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2766,Z6538,Z2766,Z2766⟩⟩,⟨⟨(R Z190 u100 100),Z3639,(R (R Z7319 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1053,Z4690,Z1053,Z1053⟩,⟨Z2218,(R (R Z5785 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u49 Z2932 49),Z6729,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z368,Z3827,(R (R Z7529 u24 24) u88 88),Z368⟩,⟨Z1367,Z4900,Z1367,Z1367⟩,⟨(R u102 Z2383 102),(R Z6056 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3099,(R Z6891 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4152 u36 36) u100 100),(R Z7750 u104 104),(R u79 Z648 79)⟩,⟨Z1659,(R (R Z5269 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z6292,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3242 63),(R (R Z7043 u74 74) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7224 u82 82),(R u65 Z32 65)⟩,⟨Z922,Z4534,Z922,Z922⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5664 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2792,Z6591,Z2792,Z2792⟩⟩,⟨⟨Z247,Z3688,(R (R Z7405 u24 24) u88 88),Z247⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4761 u106 106),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2263 u36 36),(R Z5845 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2977,(R (R Z6752 u82 82) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z414 1)⟩,⟨Z1464,(R (R Z5138 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2454,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3136 63),Z6917,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4214 u36 36) u100 100),Z7807,(R u94 Z705 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5320 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3531,(R Z7264 u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z967,(R (R Z4580 u36 36) u100 100),Z967,Z967⟩,⟨(R Z2134 u106 106),(R Z5733 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2837 127),Z6655,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z285,Z3729,Z7475,Z285⟩,⟨(R Z1176 u88 88),(R Z4792 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2321,Z5869,Z2321,Z2321⟩,⟨(R u63 Z3019 63),Z6785,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z3935 u36 36) u100 100),(R (R Z7564 u24 24) u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨(R u94 Z1530 94),(R Z5173 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2514 49),(R Z6155 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3194,(R (R Z6950 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z739 15),Z4298,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1886,(R (R Z5378 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2684,(R (R Z6380 u24 24) u88 88),Z2684,Z2684⟩,⟨(R u127 Z3295 127),(R Z7134 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R Z7295 u92 92),(R u65 Z129 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4646,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2152,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2152,Z2152⟩,⟨Z2886,Z6698,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u15 Z320 15)⟩,⟨(R u90 Z1271 90),(R (R Z4863 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2352,Z6008,Z2352,Z2352⟩,⟨(R u127 Z3063 127),(R Z6825 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4024 u106 106),(R Z7664 u92 92),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u94 Z1546 94),Z5206,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2537 113),(R Z6200 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3217,Z6995,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z757 79),Z4426,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1959 102),(R Z5457 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2717 49),(R Z6404 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3351,(R Z7173 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4494,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,(R (R Z5613 u36 36) u100 100),Z2019,Z2019⟩,⟨Z2775,Z6547,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R Z7341 u92 92),(R u1 Z207 1)⟩,⟨Z1070,Z4700,Z1070,Z1070⟩,⟨Z2229,(R Z5818 u106 106),Z2229,Z2229⟩,⟨(R u113 Z2947 113),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3832,(R (R Z7534 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1390 u92 92),Z5062,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2390,Z6067,Z2390,Z2390⟩,⟨Z3109,(R Z6901 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z659 79),(R Z4164 u106 106),Z7756,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5273 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6300,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3249 127),(R (R Z7049 u74 74) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R (R Z7232 u82 82) u92 92),(R u1 Z37 1)⟩,⟨Z940,Z4550,Z940,Z940⟩,⟨Z2084,(R (R Z5670 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u102 Z2796 102),Z6607,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3692,(R (R Z7409 u24 24) u88 88),Z261⟩,⟨(R u94 Z1122 94),Z4767,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2274,(R Z5849 u106 106),Z2274,Z2274⟩,⟨(R Z2989 u26 26),(R (R Z6757 u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R (R Z7552 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),(R (R Z5149 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2478,(R (R Z6122 u74 74) u92 92),Z2478,Z2478⟩,⟨(R u127 Z3152 127),Z6933,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4238,(R Z7828 u104 104),(R u94 Z717 94)⟩,⟨(R Z1788 u36 36),Z5341,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R Z7278 u82 82),(R u1 Z92 1)⟩,⟨Z973,(R (R Z4587 u36 36) u100 100),Z973,Z973⟩,⟨Z2140,Z5738,Z2140,Z2140⟩,⟨(R u127 Z2847 127),Z6667,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,Z3741,Z7486,Z290⟩,⟨Z1181,(R (R Z4803 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2330,Z5954,Z2330,Z2330⟩,⟨(R u63 Z3030 63),Z6791,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3971,(R Z7574 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1534 94),(R Z5177 u106 106),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2525 113),(R Z6163 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3201 u30 30),(R (R Z6954 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z744 79),Z4308,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z5393,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2694 u100 100),(R (R Z6386 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨(R u127 Z3299 127),(R (R Z7154 u74 74) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z147,Z3613,Z7303,Z147⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4654 u106 106),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2156,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2156,Z2156⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6713 u74 74),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4867 u36 36) u100 100),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2360,Z6019,Z2360,Z2360⟩,⟨Z3080,Z6857,Z3080,Z3080⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4034,(R (R Z7672 u92 92) u104 104),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5216,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6215 u82 82),Z2541,Z2541⟩,⟨(R u94 Z3221 94),(R Z7016 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4432 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1969 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2732 113),Z6428,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3372,(R Z7183 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4510,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5625 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2779 u38 38),Z6555,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,Z7387,(R u65 Z225 65)⟩,⟨Z1075,Z4714,Z1075,Z1075⟩,⟨Z2238,Z5824,Z2238,Z2238⟩,⟨(R u113 Z2956 113),(R (R Z6741 u74 74) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3849,(R (R Z7538 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1401,Z5075,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6080,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3119 u92 92),(R (R Z6905 u82 82) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z676,Z4176,Z7761,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5285 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6322 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3253 127),(R Z7062 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R (R Z7237 u82 82) u92 92),(R u1 Z41 1)⟩,⟨Z950,(R (R (R Z4562 u36 36) u100 100) u106 106),Z950,Z950⟩,⟨Z2108,(R (R Z5709 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2806,Z6619,Z2806,Z2806⟩⟩,⟨⟨(R Z271 u38 38),Z3701,(R Z7426 u92 92),(R Z271 u38 38)⟩,⟨(R Z1150 u24 24),(R Z4777 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5853,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u90 Z2995 90),(R Z6762 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R (R Z7556 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R u94 Z1480 94),(R (R Z5153 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2501 u104 104),(R Z6136 u74 74),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3163 127),(R Z6939 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4268,Z7838,(R u15 Z728 15)⟩,⟨Z1810,(R (R Z5363 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2658,(R (R Z6370 u24 24) u88 88),Z2658,Z2658⟩,⟨(R u63 Z3270 63),(R (R Z7112 u74 74) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,(R Z7284 u82 82),(R u1 Z104 1)⟩,⟨Z980,Z4626,Z980,Z980⟩,⟨Z2144,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2144,Z2144⟩,⟨Z2855,Z6675,Z2855,Z2855⟩⟩,⟨⟨Z294,Z3749,(R (R (R Z7494 u24 24) u88 88) u104 104),Z294⟩,⟨(R Z1256 u26 26),Z4836,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,⟨(R u127 Z3045 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3998,Z7627,(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5187,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2529 113),(R Z6176 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3209,(R (R Z6958 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4332 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),Z5404,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2698 u100 100),(R (R Z6391 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3318,(R Z7160 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3617,(R (R Z7310 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1032,(R Z4661 u106 106),Z1032,Z1032⟩,⟨Z2198,(R (R Z5777 u36 36) u100 100),Z2198,Z2198⟩,⟨Z2912,Z6718,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u79 Z344 79)⟩,⟨Z1344,(R Z4884 u106 106),Z1344,Z1344⟩,⟨(R Z2369 u38 38),(R Z6031 u74 74),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3087,(R Z6867 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z622 15),Z4126,(R Z7677 u92 92),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5240 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6228 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3232 63),Z7023,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4446,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5472 u36 36) u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3378,(R Z7192 u82 82),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R Z7198 u82 82),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4466,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1978,(R Z5591 u106 106),Z1978,Z1978⟩,⟨Z2755,(R Z6488 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z178 76),Z3633,(R (R Z7316 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1049,Z4678,Z1049,Z1049⟩,⟨Z2212,(R (R Z5782 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u49 Z2927 49),Z6725,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z357,Z3817,(R (R Z7526 u24 24) u88 88),Z357⟩,⟨Z1357,Z4890,Z1357,Z1357⟩,⟨Z2377,(R (R Z6047 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3095,Z6880,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z645 79),Z4144,(R Z7686 u92 92),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),Z5254,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2550 49),Z6256,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R Z7218 u82 82),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z4522,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2040,(R Z5637 u106 106),Z2040,Z2040⟩,⟨(R u102 Z2789 102),Z6571,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3670,(R (R Z7402 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨Z2245,(R Z5840 u106 106),Z2245,Z2245⟩,⟨Z2968,(R Z6749 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z406,Z3864,(R (R Z7545 u24 24) u88 88),Z406⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5117 u36 36) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3124,(R Z6913 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z693,Z4188,Z7768,Z693⟩,⟨(R Z1736 u36 36),Z5303,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6343,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R Z7255 u82 82),(R u65 Z62 65)⟩,⟨Z964,(R (R Z4574 u36 36) u100 100),Z964,Z964⟩,⟨(R Z2130 u106 106),(R (R Z5714 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z2824 63),(R Z6638 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z281,Z3725,Z7459,Z281⟩,⟨Z1168,Z4788,Z1168,Z1168⟩,⟨Z2312,Z5859,Z2312,Z2312⟩,⟨(R u90 Z3009 90),Z6780,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3907,(R (R Z7561 u24 24) u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5167,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2509 49),(R Z6147 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3177,(R (R Z6946 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),(R Z4286 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1817,Z1817⟩,⟨Z2678,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2678,Z2678⟩,⟨(R u127 Z3291 127),(R Z7131 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z7292 u82 82),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),Z4636,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2149,(R (R Z5766 u36 36) u100 100),Z2149,Z2149⟩,⟨(R Z2881 u24 24),Z6691,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R (R Z7499 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),(R (R Z4860 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨(R u127 Z3057 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4018,(R Z7658 u92 92),(R u76 Z600 76)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5200,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2534 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3214,(R Z6979 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z753 79),Z4356,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1956 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2706 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3326,(R Z7168 u74 74),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4482,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2002,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2002,Z2002⟩,⟨Z2768,Z6539,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3641,(R Z7320 u92 92),Z194⟩,⟨Z1063,Z4694,Z1063,Z1063⟩,⟨Z2219,(R (R Z5786 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u113 Z2940 113),Z6730,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R (R Z7530 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1382,Z4902,Z1382,Z1382⟩,⟨Z2384,Z6062,Z2384,Z2384⟩,⟨Z3100,(R (R Z6894 u74 74) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z656 79),Z4158,(R Z7753 u104 104),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z7046 u74 74) u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R (R Z7229 u82 82) u92 92),(R u65 Z34 65)⟩,⟨Z925,Z4538,Z925,Z925⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6595,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z249,Z3689,(R (R Z7406 u24 24) u88 88),Z249⟩,⟨(R u94 Z1110 94),Z4763,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5846 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2986,(R Z6754 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z415 1)⟩,⟨Z1465,(R Z5141 u106 106),Z1465,Z1465⟩,⟨Z2465,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2465,Z2465⟩,⟨(R u63 Z3137 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4216 u36 36) u100 100),(R Z7819 u104 104),(R u94 Z707 94)⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R Z7270 u82 82),Z88⟩,⟨Z969,(R (R Z4584 u36 36) u100 100),Z969,Z969⟩,⟨Z2135,(R Z5734 u106 106),Z2135,Z2135⟩,⟨(R u127 Z2840 127),Z6658,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3733,Z7478,(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),Z4795,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,Z5870,Z2326,Z2326⟩,⟨(R u63 Z3023 63),(R Z6786 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R Z3946 u106 106),(R (R Z7565 u24 24) u88 88),Z512⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5174 u106 106),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2515 49),(R Z6158 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3198,(R (R Z6951 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z741 15),Z4300,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R Z5379 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2686,(R (R Z6382 u24 24) u88 88),Z2686,Z2686⟩,⟨(R u127 Z3296 127),(R Z7135 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,Z7298,(R u65 Z130 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4649 u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2153,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2153,Z2153⟩,⟨Z2896,Z6700,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u79 Z328 79)⟩,⟨Z1274,(R (R Z4864 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2354,Z6011,Z2354,Z2354⟩,⟨Z3071,(R Z6827 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4026,(R Z7665 u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u94 Z1550 94),Z5207,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2538 113),(R Z6203 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u94 Z3218 94),Z6999,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z758,(R (R Z4429 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z1960 102),(R (R Z5465 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2719 49),Z6416,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3352,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4498,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2022,(R (R Z5614 u36 36) u100 100),Z2022,Z2022⟩,⟨(R Z2776 u38 38),Z6548,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3647,Z7356,(R u1 Z211 1)⟩,⟨Z1071,Z4706,Z1071,Z1071⟩,⟨Z2230,(R Z5819 u106 106),Z2230,Z2230⟩,⟨(R u113 Z2952 113),(R Z6738 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3843,(R (R Z7535 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R Z1392 u92 92),(R (R Z5063 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2394 102),Z6070,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3111,(R Z6902 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z660 79),Z4166,Z7757,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5274 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),(R Z6303 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3250 127),(R (R Z7050 u74 74) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z7234 u82 82) u92 92),(R u1 Z38 1)⟩,⟨Z941,(R (R Z4558 u36 36) u100 100),Z941,Z941⟩,⟨Z2099,(R (R Z5671 u36 36) u100 100),Z2099,Z2099⟩,⟨(R u102 Z2798 102),Z6608,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z264,Z3696,(R (R Z7410 u24 24) u88 88),Z264⟩,⟨(R (R Z1125 u82 82) u88 88),Z4771,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u76 Z2275 76),(R Z5850 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2990 u26 26),(R Z6758 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R (R Z7553 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5150 u36 36) u100 100) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2479,(R (R Z6123 u74 74) u92 92),Z2479,Z2479⟩,⟨(R u127 Z3153 127),(R Z6934 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4250,(R Z7829 u104 104),(R Z719 u74 74)⟩,⟨(R Z1789 u36 36),(R (R Z5342 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,(R (R Z6366 u24 24) u88 88),Z2645,Z2645⟩,⟨(R u63 Z3267 63),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,(R Z7279 u82 82),(R u1 Z101 1)⟩,⟨Z974,(R (R Z4588 u36 36) u100 100),Z974,Z974⟩,⟨Z2141,Z5739,Z2141,Z2141⟩,⟨(R u127 Z2849 127),Z6668,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3742,Z7488,(R u102 Z291 102)⟩,⟨Z1235,(R Z4806 u106 106),Z1235,Z1235⟩,⟨Z2338,Z5955,Z2338,Z2338⟩,⟨(R u63 Z3031 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3978,(R Z7575 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1535 94),Z5179,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2526 113),(R Z6166 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3202 u30 30),(R (R Z6955 u24 24) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z745 79),Z4310,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,Z5394,Z1897,Z1897⟩,⟨Z2695,(R (R Z6387 u24 24) u88 88),Z2695,Z2695⟩,⟨(R u127 Z3300 127),(R (R Z7157 u74 74) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z153,Z3614,Z7305,Z153⟩,⟨Z1023,(R Z4656 u106 106),Z1023,Z1023⟩,⟨Z2189,(R (R Z5774 u36 36) u100 100),Z2189,Z2189⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6714 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u79 Z340 79)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R Z4876 u106 106),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92)⟩,⟨Z2361,Z6022,Z2361,Z2361⟩,⟨Z3084,Z6859,Z3084,Z3084⟩⟩,⟨⟨Z618,Z4038,(R Z7673 u92 92),Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5218,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6219 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u94 Z3222 94),(R Z7018 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z766 15),Z4438,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1970 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2733 113),Z6439,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3373,(R Z7186 u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4513 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5633 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2781,Z6559,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z3663,Z7389,(R u65 Z226 65)⟩,⟨Z1076,Z4716,Z1076,Z1076⟩,⟨Z2240,Z5834,Z2240,Z2240⟩,⟨(R u113 Z2958 113),(R Z6742 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3854,(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1403,(R (R Z5078 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6083,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3120 u92 92),(R Z6907 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z680,Z4178,Z7764,Z680⟩,⟨Z1712,(R Z5293 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2608 49),(R Z6323 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3254 127),(R Z7065 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z7251 u82 82),(R u1 Z42 1)⟩,⟨Z951,(R (R (R Z4564 u36 36) u100 100) u106 106),Z951,Z951⟩,⟨Z2109,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2109,Z2109⟩,⟨(R u63 Z2814 63),Z6623,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3703,(R Z7430 u92 92),(R Z272 u38 38)⟩,⟨(R Z1151 u24 24),Z4780,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨(R u90 Z2998 90),(R Z6763 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z455 u74 74),Z3884,(R (R Z7557 u24 24) u88 88),(R Z455 u74 74)⟩,⟨(R u94 Z1481 94),(R (R Z5154 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2502 u104 104),(R Z6139 u74 74),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3164 127),Z6942,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4270,Z7839,(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R Z5366 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,(R (R Z6371 u24 24) u88 88),Z2665,Z2665⟩,⟨(R u63 Z3271 63),(R (R Z7113 u74 74) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,(R Z7288 u82 82),(R u65 Z115 65)⟩,⟨Z984,Z4628,Z984,Z984⟩,⟨Z2145,(R (R Z5762 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2859,Z6679,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3756,(R (R Z7495 u24 24) u88 88),Z300⟩,⟨(R Z1259 u26 26),(R (R Z4839 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,(R (R Z5974 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3049 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4002,(R Z7646 u92 92),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5189,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2530 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3210 94),(R Z6972 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4340,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),Z5412,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2699 u100 100),(R (R Z6392 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3320,(R Z7161 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3618,(R (R Z7311 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1037,(R Z4662 u106 106),Z1037,Z1037⟩,⟨Z2203,(R (R Z5778 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u49 Z2914 49),(R Z6719 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R (R Z7522 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1345,(R Z4885 u106 106),Z1345,Z1345⟩,⟨(R Z2370 u38 38),(R Z6035 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3091,Z6870,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z630 15),Z4128,(R Z7682 u92 92),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5241,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3233 63),Z7026,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4450,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5490 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2744 113),(R Z6456 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3380,(R Z7193 u82 82),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R Z7199 u82 82),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4470,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1980,(R (R Z5598 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2757,Z6534,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z181 76),Z3635,(R (R Z7317 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1051,Z4680,Z1051,Z1051⟩,⟨Z2214,(R (R Z5783 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u49 Z2929 49),Z6727,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z360,Z3823,(R (R Z7527 u24 24) u88 88),Z360⟩,⟨Z1361,Z4894,Z1361,Z1361⟩,⟨Z2378,Z6052,Z2378,Z2378⟩,⟨Z3096,(R (R Z6884 u74 74) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z646 79),Z4146,Z7739,(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5258 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2551 49),Z6260,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3239 63),(R (R Z7037 u74 74) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R Z7221 u82 82),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),(R Z4526 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2050,Z5638,Z2050,Z2050⟩,⟨Z2790,(R Z6576 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z238 65),Z3680,(R (R Z7403 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4758 u36 36) u100 100),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2248,(R Z5843 u106 106),Z2248,Z2248⟩,⟨Z2971,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z408 1)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5120 u106 106),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6103 u74 74) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3127 63),(R Z6914 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4190,(R Z7778 u104 104),(R Z694 u30 30)⟩,⟨(R Z1737 u38 38),Z5316,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),Z6348,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R Z7256 u82 82),(R u65 Z65 65)⟩,⟨Z965,(R (R Z4576 u36 36) u100 100),Z965,Z965⟩,⟨(R Z2131 u106 106),(R (R Z5715 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z2826 63),(R Z6650 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3726,Z7466,(R u102 Z282 102)⟩,⟨Z1171,(R (R Z4789 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R Z3012 u106 106),(R Z6781 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3911,(R (R Z7562 u24 24) u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨(R u94 Z1528 94),Z5168,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2510 49),(R Z6148 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3185,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z737 15),Z4290,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R (R Z5376 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2680,(R (R Z6378 u24 24) u88 88),Z2680,Z2680⟩,⟨(R u127 Z3292 127),(R Z7132 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3587,(R (R Z7293 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1006,Z4638,Z1006,Z1006⟩,⟨Z2150,(R (R Z5767 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2883 u24 24),Z6694,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z3762,(R (R Z7500 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R u90 Z1267 90),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,Z5999,Z2349,Z2349⟩,⟨(R u127 Z3061 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4020,(R Z7661 u92 92),(R u76 Z609 76)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5204,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2535 113),(R Z6196 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3215,(R Z6980 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),Z4360,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1957 102),(R Z5447 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2707 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3327,(R Z7169 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z811,(R Z4486 u106 106),Z811,Z811⟩,⟨Z2015,(R (R Z5611 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2771,(R Z6542 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),Z3642,Z7329,(R u1 Z200 1)⟩,⟨Z1064,Z4696,Z1064,Z1064⟩,⟨Z2223,(R (R Z5787 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u113 Z2943 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3830,(R (R Z7531 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R Z1388 u92 92),Z5057,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2388 102),Z6063,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3105,(R Z6895 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z657 79),Z4160,Z7754,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5271 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3247 63),(R (R Z7047 u74 74) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R (R Z7230 u82 82) u92 92),Z35⟩,⟨Z926,Z4542,Z926,Z926⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5668 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2794,Z6600,Z2794,Z2794⟩⟩,⟨⟨Z250,Z3690,(R (R Z7407 u24 24) u88 88),Z250⟩,⟨(R u94 Z1111 94),Z4764,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5847 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z2987 u26 26),(R Z6755 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z420 1)⟩,⟨(R Z1468 u30 30),Z5143,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2475,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2475,Z2475⟩,⟨(R u63 Z3140 63),(R Z6920 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4228 u106 106),(R Z7822 u104 104),(R u94 Z711 94)⟩,⟨(R Z1786 u36 36),Z5326,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3264,(R (R (R Z7090 u24 24) u74 74) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3538,(R (R Z7274 u82 82) u104 104),(R u1 Z90 1)⟩,⟨Z970,(R (R Z4585 u36 36) u100 100),Z970,Z970⟩,⟨Z2138,(R Z5735 u106 106),Z2138,Z2138⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3735,Z7484,(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),Z4796,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2327,Z5922,Z2327,Z2327⟩,⟨(R u63 Z3024 63),Z6787,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z529 15),Z3951,(R (R Z7566 u24 24) u88 88),(R u15 Z529 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5175 u106 106),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2518 49),(R Z6159 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3199 u30 30),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),Z4302,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R Z5380 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2688,(R (R Z6383 u24 24) u88 88),Z2688,Z2688⟩,⟨(R u127 Z3297 127),(R Z7136 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7299,Z139⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4650 u106 106),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2154,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2154,Z2154⟩,⟨(R Z2906 u104 104),Z6703,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3769,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u79 Z331 79)⟩,⟨Z1280,(R (R Z4865 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2355,Z6013,Z2355,Z2355⟩,⟨Z3075,Z6852,Z3075,Z3075⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4030,(R Z7666 u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5211,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6211 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u94 Z3219 94),Z7000,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4430 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1967 102),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2727 113),Z6420,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3357,(R Z7175 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4502,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),(R (R Z5615 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2777 u38 38),Z6551,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,Z7361,(R u1 Z213 1)⟩,⟨Z1072,Z4710,Z1072,Z1072⟩,⟨Z2236,(R Z5820 u106 106),Z2236,Z2236⟩,⟨(R u113 Z2953 113),(R Z6739 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z380,Z3847,(R (R Z7536 u24 24) u88 88),Z380⟩,⟨Z1393,(R Z5066 u106 106),Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R Z6074 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3114,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z669,Z4170,Z7758,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5275 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6304 u92 92),Z2594,Z2594⟩,⟨(R u127 Z3251 127),(R (R Z7052 u74 74) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R (R Z7235 u82 82) u92 92),(R u1 Z39 1)⟩,⟨Z948,(R (R Z4560 u36 36) u100 100),Z948,Z948⟩,⟨Z2104,(R Z5689 u106 106),Z2104,Z2104⟩,⟨(R u102 Z2799 102),Z6611,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3697,(R Z7411 u92 92),(R Z269 u38 38)⟩,⟨Z1129,Z4773,Z1129,Z1129⟩,⟨(R u76 Z2278 76),(R Z5851 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z2991 u26 26),(R Z6760 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R (R Z7554 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R u94 Z1478 94),(R (R Z5151 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2492,(R Z6131 u74 74),Z2492,Z2492⟩,⟨(R u127 Z3154 127),Z6936,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4262,Z7835,(R u15 Z726 15)⟩,⟨Z1808,(R Z5345 u106 106),Z1808,Z1808⟩,⟨Z2647,(R (R Z6367 u24 24) u88 88),Z2647,Z2647⟩,⟨(R u63 Z3268 63),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,(R Z7281 u82 82),(R u1 Z102 1)⟩,⟨Z978,(R Z4622 u106 106),Z978,Z978⟩,⟨Z2142,Z5743,Z2142,Z2142⟩,⟨(R u127 Z2850 127),Z6672,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3746,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u102 Z292 102)⟩,⟨Z1247,(R (R Z4828 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2339,(R Z5959 u74 74),Z2339,Z2339⟩,⟨(R u63 Z3036 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3982,Z7591,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1536 94),Z5183,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2527 113),(R Z6168 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3203 u30 30),(R (R Z6956 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z746 79),Z4320,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R Z5399 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),(R (R Z6388 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3316,(R Z7158 u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3615,(R (R Z7307 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1025,(R Z4658 u106 106),Z1025,Z1025⟩,⟨Z2191,(R (R Z5775 u36 36) u100 100),Z2191,Z2191⟩,⟨(R (R Z2910 u88 88) u104 104),Z6716,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3795,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u79 Z341 79)⟩,⟨Z1341,Z4882,Z1341,Z1341⟩,⟨Z2364,Z6023,Z2364,Z2364⟩,⟨Z3085,Z6861,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z620 15),Z4046,(R Z7674 u92 92),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5236,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6223 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u94 Z3223 94),(R Z7020 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4442 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5470 u36 36) u100 100),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2738 113),Z6443,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3375,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),(R (R Z4514 u36 36) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2029,(R Z5634 u106 106),Z2029,Z2029⟩,⟨(R u102 Z2782 102),Z6563,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R (R Z7398 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1082,Z4718,Z1082,Z1082⟩,⟨Z2241,Z5836,Z2241,Z2241⟩,⟨Z2961,(R Z6744 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3860,(R (R Z7542 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1412,Z5084,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3121 u92 92),(R Z6908 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z682,Z4180,Z7765,Z682⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5294 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6328,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3255 127),(R Z7067 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R Z7252 u82 82),(R u1 Z43 1)⟩,⟨Z952,(R (R Z4568 u36 36) u100 100),Z952,Z952⟩,⟨Z2121,(R (R Z5711 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3718,(R Z7432 u92 92),(R Z273 u38 38)⟩,⟨(R Z1153 u24 24),Z4782,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,Z5856,Z2300,Z2300⟩,⟨Z3002,(R (R Z6765 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z466,Z3885,(R (R Z7558 u24 24) u88 88),Z466⟩,⟨(R u94 Z1482 94),(R (R Z5155 u36 36) u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2503,(R (R Z6142 u74 74) u104 104),Z2503,Z2503⟩,⟨(R u127 Z3165 127),Z6943,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4274 u36 36) u100 100),Z7841,(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z5370,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2668 u36 36),(R (R Z6372 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3272 63),(R (R Z7114 u74 74) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z7289 u82 82),(R u65 Z116 65)⟩,⟨Z985,Z4630,Z985,Z985⟩,⟨Z2146,(R (R Z5763 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2870,Z6683,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z302 15),Z3758,(R (R Z7496 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1260 u26 26),(R (R Z4849 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,(R (R Z5975 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u127 Z3050 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4006,(R Z7647 u92 92),(R u79 Z555 79)⟩,⟨(R u94 Z1540 94),Z5195,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3211,(R Z6973 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),(R Z4344 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z5414,Z1911,Z1911⟩,⟨Z2700,(R (R Z6394 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3321,(R Z7162 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3619,(R (R Z7312 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨Z1038,(R Z4664 u106 106),Z1038,Z1038⟩,⟨Z2209,(R (R Z5779 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u49 Z2917 49),Z6722,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z349,Z3813,(R (R Z7523 u24 24) u88 88),Z349⟩,⟨Z1349,(R Z4886 u106 106),Z1349,Z1349⟩,⟨(R Z2372 u38 38),Z6042,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3092,Z6872,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z631 15),Z4132,(R Z7683 u92 92),(R u15 Z631 15)⟩,⟨Z1606,Z5244,Z1606,Z1606⟩,⟨(R u49 Z2547 49),Z6235,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3234 63),Z7032,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4454,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),(R Z5493 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2745 113),(R Z6472 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3392,(R Z7194 u82 82),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37478 ok37478)
