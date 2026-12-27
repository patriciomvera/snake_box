import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s22086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105557948629008) (lf 90117) (lf 90117)) (node (lf 4094107669) (lf 8855401031261475225664) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357961242) (lf 972880879511109640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309867)) (node (node (lf 3154255887) (lf 9150404801462079504412) (lf 3154255887) (lf 3154255887)) (node (lf 864795044787617948) (lf 1080987063388209236) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 942187) (lf 7231970434992514236436) (lf 942187) (lf 942187)) (lf 3490145)) (node (node (lf 12550627475) (lf 1008900880974118956) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 122605479067668) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 972888576092618808) (lf 16577880275) (lf 16577880275)) (lf 878307491996762156)) (node (node (lf 1409156) (lf 8855274924974350483510) (lf 1409156) (lf 1409156)) (node (lf 1728595) (lf 972885278027612228) (lf 1728595) (lf 1728595)) (lf 2105591) (lf 136352529055828))) (node (node (node (lf 1409359877) (lf 138546787188752) (lf 1409359877) (lf 1409359877)) (node (lf 8120639543) (lf 1117005965339246664) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 118754504278024) (lf 53332555816989) (lf 53332555816989)) (lf 3350935)) (node (node (lf 1543675923) (lf 1080949679992668188) (lf 1543675923) (lf 1543675923)) (node (lf 4362543137) (lf 9150666044325327929434) (lf 4362543137) (lf 4362543137)) (node (lf 16040911047) (lf 7969939277134040809492) (lf 16040911047) (lf 16040911047)) (lf 3252619)) (node (node (lf 103914386137229) (lf 819750795330633774) (lf 103914386137229) (lf 103914386137229)) (node (lf 14832722117) (lf 107758515421222) (lf 14832722117) (lf 14832722117)) (node (lf 7986798647) (lf 891816087560699964) (lf 7986798647) (lf 7986798647)) (lf 1116999921649516590)) (node (node (lf 1053937981860438154) (lf 1008906378532257846) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5704933445) (lf 990902975072010314) (lf 5704933445) (lf 5704933445)) (lf 8658067553) (lf 774704900767711248))) (node (node (node (lf 108861718642823) (lf 1135024762163740688) (lf 108861718642823) (lf 108861718642823)) (node (lf 7010609527555859234970) (lf 1080987063388209224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 972854491232010252) (lf 139103053766813) (lf 139103053766813)) (lf 3457353)) (node (node (lf 10537312389) (lf 7084333445201925619756) (lf 10537312389) (lf 10537312389)) (node (lf 55530236715013) (lf 105015977410568) (lf 55530236715013) (lf 55530236715013)) (node (lf 16846250155) (lf 7674692304856976687146) (lf 16846250155) (lf 16846250155)) (lf 107215269134371)) (node (node (lf 1319067) (lf 7896071250339426730030) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 990896933328093234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140754200477912) (lf 7969939303522319876164) (lf 140754200477912) (lf 140754200477912)) (lf 981891933633462330)) (node (node (lf 1433647) (lf 1080966172667084858) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 122610311331932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248952513) (lf 94562832187408))) (node (node (node (lf 7453250302387237781643) (lf 9150359765465805717532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389140541) (lf 8265123242996786741326) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537232) (lf 8117513225325939146764) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3490135)) (node (node (lf 14563942549) (lf 7896071249239915102252) (lf 14563942549) (lf 14563942549)) (node (lf 963883583311200390) (lf 105012756004876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 891816085010481208) (lf 16175194343) (lf 16175194343)) (lf 878296495806578716)) (node (node (lf 2214830097) (lf 1008901980485746734) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412361) (lf 936852082962071612) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501021) (lf 8117540284307098763344) (lf 8389501021) (lf 8389501021)) (lf 117660831105096)) (node (node (lf 1369155863667130412) (lf 1008911876090298432) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 66526426882133) (lf 846774590507466760) (lf 66526426882133) (lf 66526426882133)) (lf 3326221) (lf 1080959575597105168)))) (node (node (node (node (lf 1138821) (lf 981890277923356688) (lf 1138821) (lf 1138821)) (node (lf 1387141674337452052) (lf 9150566950839874437184) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 121510733439131) (lf 936856480001851400) (lf 121510733439131) (lf 121510733439131)) (lf 3326257)) (node (node (lf 13892706443) (lf 8264979100320919928860) (lf 13892706443) (lf 13892706443)) (node (lf 1135011022429847708) (lf 1135039055815114836) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892547) (lf 7969840197942238478356) (lf 1892547) (lf 1892547)) (lf 3309923)) (node (node (lf 1286173) (lf 8043744281021662281772) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 891794096455729172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 972892974139195448) (lf 16309182643) (lf 16309182643)) (lf 981891932693938220)) (node (node (lf 1400875) (lf 864791189650931766) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 107764958199876) (lf 133605361377491) (lf 133605361377491)) (lf 2056439) (lf 1117010368419266646))) (node (node (node (lf 10000375941) (lf 1080977167783411728) (lf 10000375941) (lf 10000375941)) (node (lf 33539064487979) (lf 123151745450056) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 7674512144379207122956) (lf 68725987057749) (lf 68725987057749)) (lf 3506497)) (node (node (lf 10403094675) (lf 1008892084881096732) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151776) (lf 9298276029010826690656) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2040039) (lf 114354578456614) (lf 2040039) (lf 2040039)) (lf 3539321)) (node (node (lf 6936696433977169445004) (lf 9297978763947629002798) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14027366541) (lf 860285396771553322) (lf 14027366541) (lf 14027366541)) (node (lf 16712130775) (lf 8117540273311982485564) (lf 16712130775) (lf 16712130775)) (lf 927848737836482614)) (node (node (lf 4094009387) (lf 9150548930943806783542) (lf 4094009387) (lf 4094009387)) (node (lf 5973385285) (lf 1004418179583852624) (lf 5973385285) (lf 5973385285)) (lf 8658034753) (lf 864776894657298448))) (node (node (node (lf 9740205138888510980100) (lf 1080987063388209168) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9224227823600260169882) (lf 1135039055815114824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 7674692288364302270476) (lf 16980353181) (lf 16980353181)) (lf 3359055)) (node (node (lf 5838659603) (lf 8855220876281263800364) (lf 5838659603) (lf 5838659603)) (node (lf 11953940565910645915652) (lf 108858027065352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 7969885246033140170794) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107214597963792)) (node (node (lf 1826977) (lf 9298023799943902789678) (lf 1826977) (lf 1826977)) (node (lf 114912858300559) (lf 107764957872184) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255332443) (lf 990899677409542212) (lf 8255332443) (lf 8255332443)) (lf 1135014320964337722)) (node (node (lf 1071961176664260750) (lf 1008908577555513402) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 76973061799944) (lf 135804250415315) (lf 135804250415315)) (lf 3285391) (lf 1008900880973791248))) (node (node (node (lf 24740957921293) (lf 7084333436405832597532) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 9150593980134220103758) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471083827036192) (lf 801722101290909716) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3359067)) (node (node (lf 14496743572) (lf 9150449846254446313516) (lf 14496743572) (lf 14496743572)) (node (lf 48933166964805) (lf 122604942196748) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 891820483057057848) (lf 16040943791) (lf 16040943791)) (lf 878307490923020316)) (node (node (lf 6509830161) (lf 8855401021365870575662) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412305) (lf 972880879981101116) (lf 53331750412305) (lf 53331750412305)) (lf 139105067049149) (lf 136352529055816)) (node (node (lf 3691405331) (lf 927847081992372288) (lf 3691405331) (lf 3691405331)) (node (lf 53332287332425) (lf 103358120001544) (lf 53332287332425) (lf 53332287332425)) (lf 3490077) (lf 100060390408208)))) (node (node (node (node (lf 1204359) (lf 1135012667535654928) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855654) (lf 9298167925027583557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 936857579513495560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424567)) (node (node (lf 927837190347636870) (lf 864776895194464284) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 516151) (lf 9150566962934502342742) (lf 516151) (lf 516151)) (node (lf 133056612319426) (lf 7748515297854340235284) (lf 133056612319426) (lf 133056612319426)) (lf 3244397)) (node (node (lf 85837127537679366701088780) (lf 9298140892434703007788) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15772278987) (lf 972858889748545556) (lf 15772278987) (lf 15772278987)) (node (lf 8121000021) (lf 7674728343549600366652) (lf 8121000021) (lf 8121000021)) (lf 1135014320024813612)) (node (node (lf 96218878664843) (lf 8855301946572114755638) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089988771729391762) (lf 945864779774967878) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023663) (lf 1117012567442522202))) (node (node (node (lf 13221666949) (lf 123151745450000) (lf 13221666949) (lf 13221666949)) (node (lf 94905178124558541550600218) (lf 981902372551442504) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 765688906225369100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3195205)) (node (node (lf 14161207443) (lf 8265123215508996046876) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 105012755791880) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 972885277557686310) (lf 7449976939) (lf 7449976939)) (lf 3416479)) (node (node (lf 270359) (lf 7896044228741662457902) (lf 270359) (lf 270359)) (node (lf 114362766885004) (lf 882798991828877354) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577781975) (lf 7969885260326791331908) (lf 16577781975) (lf 16577781975)) (lf 1008913531129298998)) (node (node (lf 4094009357) (lf 9298167919530025418806) (lf 4094009357) (lf 4094009357)) (node (lf 6241820693) (lf 114356457824336) (lf 6241820693) (lf 6241820693)) (lf 17249050873) (lf 1008892084880637968))) (node (node (node (lf 5033271307) (lf 1135039055815114768) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026781) (lf 1008919572671791182) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 7748515293456293724172) (lf 778331) (lf 778331)) (lf 3244369)) (node (node (lf 1499287) (lf 8043600165833586163756) (lf 1499287) (lf 1499287)) (node (lf 56630151028807) (lf 115455096930312) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314358828) (lf 891810587452309554) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 113262784528400)) (node (node (lf 1826971) (lf 1080959575597318190) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 122609640030264) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980599003) (lf 8117504250012521594950) (lf 16980599003) (lf 16980599003)) (lf 963877535526600768)) (node (node (lf 7583686701) (lf 8043744288718243676218) (lf 7583686701) (lf 7583686701)) (node (lf 9076798002144061571270) (lf 945837291111350280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529) (lf 819750793317302288))) (node (node (node (lf 9887652997286160605188) (lf 8264925057125391384604) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 139101174472891) (lf 1008923970718318676) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345441489) (lf 882786895388934164) (lf 141302345441489) (lf 141302345441489)) (lf 3178845)) (node (node (lf 1946378259) (lf 1008900880974020652) (lf 1946378259) (lf 1946378259)) (node (lf 48933166964745) (lf 882782499154460684) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 972885277557686328) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 963877533110681628)) (node (node (lf 15100813469) (lf 9298140893534214635566) (lf 15100813469) (lf 15100813469)) (node (lf 62127843385361) (lf 891820484734795844) (lf 62127843385361) (lf 62127843385361)) (lf 1153060609606779068) (lf 1008919579315667022)) (node (node (lf 133053390700723) (lf 9298086860234290741312) (lf 133053390700723) (lf 133053390700723)) (node (lf 12691792317210438565960) (lf 114354578456584) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3490079) (lf 1116992771199516688)))) (node (node (node (node (lf 1597587) (lf 119852807815184) (lf 1597587) (lf 1597587)) (node (lf 135252682399922) (lf 113255335444552) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956382669815962) (lf 972891874627551240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391803)) (node (node (lf 5435957261) (lf 8265006121918684200988) (lf 5435957261) (lf 5435957261)) (node (lf 1564855) (lf 9298167937122211463254) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 8117459186528457113620) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 86322065875085) (lf 9298239971626505338924) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058124478159274122) (lf 105015306240038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 7674737350748855124028) (lf 2023543) (lf 2023543)) (lf 107214061338670)) (node (node (lf 102816082649227) (lf 1116992771199664182) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973385299) (lf 108858899685446) (lf 5973385299) (lf 5973385299)) (lf 9445859000902036996286) (lf 1135030264486920288))) (node (node (node (lf 4764803079) (lf 981902372551442448) (lf 4764803079) (lf 4764803079)) (node (lf 103916399583387) (lf 1008926169741606984) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 846753699786588172) (lf 15101305051) (lf 15101305051)) (lf 3342661)) (node (node (lf 1220629) (lf 9298239962830412316700) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 105015306240008) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 936842186350592042) (lf 7181262891) (lf 7181262891)) (lf 3441023)) (node (node (lf 778267) (lf 9297996778346138517550) (lf 778267) (lf 778267)) (node (lf 1695823) (lf 860290894866645042) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 8117477227315245695044) (lf 2039929) (lf 2039929)) (lf 878307492936286266)) (node (node (lf 12684992683) (lf 8265006138411358617658) (lf 12684992683) (lf 12684992683)) (node (lf 48934106587207) (lf 122609640243282) (lf 48934106587207) (lf 48934106587207)) (lf 17249018097) (lf 783720896249823248))) (node (node (node (lf 13624270987) (lf 774704902646890524) (lf 13624270987) (lf 13624270987)) (node (lf 33539064438813) (lf 8043744299713359953998) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 7453376395475658784780) (lf 1827035) (lf 1827035)) (lf 3359063)) (node (node (lf 12282159239) (lf 7084387488397454164012) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 122610311200776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 7305793456577180106802) (lf 7449960527) (lf 7449960527)) (lf 123158389325840)) (node (node (lf 1564815) (lf 9150512897748741242926) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297806) (lf 882810542942093372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250203) (lf 972886378411655238) (lf 16846250203) (lf 16846250203)) (lf 1116999922857476160)) (node (node (lf 4362444817) (lf 927847081589669952) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 93462246801416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765) (lf 927837185984806928))) (node (node (node (lf 10537246853) (lf 7084369465202851627036) (lf 10537246853) (lf 10537246853)) (node (lf 106115557073053) (lf 1008926169741606996) (lf 106115557073053) (lf 106115557073053)) (node (lf 9445746397716005191840) (lf 945837291111645204) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375457)) (node (node (lf 10537361555) (lf 8043708252224643252268) (lf 10537361555) (lf 10537361555)) (node (lf 48933703852041) (lf 990896930777956364) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248952529) (lf 945864778902454328) (lf 17248952529) (lf 17248952529)) (lf 1116999920441557020)) (node (node (lf 319523) (lf 9150666020136072118318) (lf 319523) (lf 319523)) (node (lf 16174948559) (lf 1004417079266902084) (lf 16174948559) (lf 16174948559)) (lf 1056891) (lf 117660831105108)) (node (node (lf 4094107699) (lf 1080969471202066496) (lf 4094107699) (lf 4094107699)) (node (lf 16711950553) (lf 7248216072) (lf 16711950553) (lf 16711950553)) (lf 3309863) (lf 1008908577555300368))))) (node (node (node (node (node (lf 90119) (lf 927847081589604368) (lf 90119) (lf 90119)) (node (lf 499769) (lf 9150548936441364922432) (lf 499769) (lf 499769)) (node (lf 104576584825608357357895706) (lf 990895278289027080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326251)) (node (node (lf 5301739535) (lf 7084387479601361141788) (lf 5301739535) (lf 5301739535)) (node (lf 1135012671898730668) (lf 1117015860944044116) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106994141370981130044981282) (lf 7305757411287486660628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 12550627467) (lf 1080958476085788716) (lf 12550627467) (lf 12550627467)) (node (lf 50033081278475) (lf 860290892853379092) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 945870276460675128) (lf 16577880243) (lf 16577880243)) (lf 927848737165393964)) (node (node (lf 56628540203047) (lf 9150422830154240180278) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 990899676335603775) (lf 50033618231379) (lf 50033618231379)) (lf 2105583) (lf 138551552344148))) (node (node (node (lf 4630585349) (lf 113255335444496) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023607) (lf 1135020364117164104) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 666609714423037964) (lf 68725718605909) (lf 68725718605909)) (lf 3375425)) (node (node (lf 5570207763) (lf 1116978477548503068) (lf 5570207763) (lf 5570207763)) (node (lf 8657575993) (lf 9298239996915272777818) (lf 8657575993) (lf 8657575993)) (node (lf 16577781959) (lf 8117513229723985657876) (lf 16577781959) (lf 16577781959)) (lf 3424633)) (node (node (lf 121506572181645) (lf 8264961095818015064110) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713357) (lf 120959097602086) (lf 13624713357) (lf 13624713357)) (node (lf 7986667575) (lf 7969903270327254335548) (lf 7986667575) (lf 7986667575)) (lf 1135014320159031342)) (node (node (lf 1053944578930204810) (lf 1080963973643927606) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 46734814781461) (lf 111057922941002) (lf 46734814781461) (lf 46734814781461)) (lf 8658067521) (lf 783712100156669968))) (node (node (node (lf 40133315338247) (lf 1008926169741606928) (lf 40133315338247) (lf 40133315338247)) (node (lf 9224227824150620029098) (lf 1117015860944044104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 76973062160396) (lf 16980386013) (lf 16980386013)) (lf 3162443)) (node (node (lf 85771907383428) (lf 783720897994670124) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953868501719538221060) (lf 107764957872136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772246187) (lf 7969840210036866383914) (lf 15772246187) (lf 15772246187)) (lf 107212852920336)) (node (node (lf 1319063) (lf 8265006131814288850990) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 105015306715186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056315) (lf 8117513256112264724548) (lf 2056315) (lf 2056315)) (lf 1008913531397734458)) (node (node (lf 3154468903) (lf 1116994970222919738) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 76969572139016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248821441) (lf 927836086473162768))) (node (node (node (lf 1155085) (lf 9297933718055750565916) (lf 1155085) (lf 1155085)) (node (lf 68723839311901) (lf 9150566958536455831630) (lf 68723839311901) (lf 68723839311901)) (node (lf 106389051217826615441096736) (lf 972854492574449676) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3539287)) (node (node (lf 10738647188) (lf 8043645201829859950636) (lf 10738647188) (lf 10738647188)) (node (lf 1035941177349128326) (lf 860285394758287372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 936852081955274808) (lf 16175194319) (lf 16175194319)) (lf 878297595318222876)) (node (node (lf 4362346525) (lf 1080959575597416494) (lf 4362346525) (lf 4362346525)) (node (lf 62127843434569) (lf 1004417078730031164) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389500989) (lf 8117540285406610391122) (lf 8389500989) (lf 8389500989)) (lf 119859854393416)) (node (node (lf 1369155862459154448) (lf 1080969471201968192) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 53332287348809) (lf 882803388063301640) (lf 53332287348809) (lf 53332287348809)) (lf 3457297) (lf 1116988373152940048)))) (node (node (node (node (lf 1204357) (lf 1008911876090232848) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 9298140903429819285568) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 945863679390810120) (lf 138003407855819) (lf 138003407855819)) (lf 3424565)) (node (node (lf 11745222791) (lf 8855274910680699322396) (lf 11745222791) (lf 11745222791)) (node (lf 1135012671898615964) (lf 1135043453861691476) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990891) (lf 846758101054357524) (lf 1990891) (lf 1990891)) (lf 3342691)) (node (node (lf 51129237020685) (lf 8265105209906579554348) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 909808494965243924) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1126035163082014898) (lf 990910671452045368) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 1008913530458210348)) (node (node (lf 90068884478223274941366282) (lf 7896071254737473241142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 107759388057668) (lf 133605092909203) (lf 133605092909203)) (lf 2056431) (lf 1135024766928781398))) (node (node (node (lf 1155205) (lf 1117005965339246608) (lf 1155205) (lf 1155205)) (node (lf 94902964506261946789871642) (lf 131948912214088) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767837) (lf 7748299120674179547148) (lf 53332555767837) (lf 53332555767837)) (lf 3522881)) (node (node (lf 12013707411) (lf 1080949679992766492) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922720) (lf 107764958093380) (lf 140750441922720) (lf 140750441922720)) (node (lf 2040049) (lf 118753161838630) (lf 2040049) (lf 2040049)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 7084387489496965791790) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14832771213) (lf 105014769418282) (lf 14832771213) (lf 14832771213)) (node (lf 16712130743) (lf 972880880853516348) (lf 16712130743) (lf 16712130743)) (lf 107214598209590)) (node (node (lf 3020251149) (lf 9298140897932261146678) (lf 3020251149) (lf 3020251149)) (node (lf 48933972254741) (lf 972891875097378896) (lf 48933972254741) (lf 48933972254741)) (lf 8657969249) (lf 85766739034128))) (node (node (node (lf 9740205138888510980100) (lf 1117015860944044048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548349) (lf 1135043453861691464) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 7969840193544191967244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440975)) (node (node (lf 5838921751) (lf 9150368781461153497132) (lf 5838921751) (lf 5838921751)) (node (lf 13222035588) (lf 111057050353672) (lf 13222035588) (lf 13222035588)) (node (lf 13429734148749317144620) (lf 972870985248866346) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107214866432016)) (node (node (lf 1269911) (lf 927837185985019950) (lf 1269911) (lf 1269911)) (node (lf 131405666967751) (lf 111063492804664) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255135803) (lf 7969903275824812474438) (lf 8255135803) (lf 8255135803)) (lf 107215269199936)) (node (node (lf 130854635823246) (lf 1080966172667183162) (lf 130854635823246) (lf 130854635823246)) (node (lf 135804250415303) (lf 81367618715656) (lf 135804250415303) (lf 135804250415303)) (lf 3293443) (lf 1080958476085461008))) (node (node (node (lf 9887652990688889487364) (lf 783712101901647900) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570745373) (lf 9298167932724164952142) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890961617) (lf 6936777493816350752788) (lf 123709890961617) (lf 123709890961617)) (lf 3391835)) (node (node (lf 14496825494) (lf 9298023798844391161900) (lf 14496825494) (lf 14496825494)) (node (lf 40136939708425) (lf 860290892316508172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 909834881834975288) (lf 16040911055) (lf 16040911055)) (lf 107212853280796)) (node (node (lf 6510092321) (lf 9150548926545760272430) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434513) (lf 990896933999181884) (lf 62127843434513) (lf 62127843434513)) (lf 141304224522429) (lf 138551552344136)) (node (node (lf 133603213631667) (lf 8265069192104676802624) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769429) (lf 107756703383560) (lf 66526963769429) (lf 66526963769429)) (lf 3522845) (lf 963870381587218448)))) (node (node (node (node (lf 1597575) (lf 113254932742160) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855638) (lf 9150666030031676768320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 945864778902454280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3506487)) (node (node (lf 1140973581) (lf 864776895999770652) (lf 1140973581) (lf 1140973581)) (node (lf 516143) (lf 9298140915524447191126) (lf 516143) (lf 516143)) (node (lf 893029) (lf 7969876226739257507860) (lf 893029) (lf 893029)) (lf 3260781)) (node (node (lf 85837127663781805736280084) (lf 8855446056262632734764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893197963) (lf 990873288258060308) (lf 13893197963) (lf 13893197963)) (node (lf 991317) (lf 7748515319844572790844) (lf 991317) (lf 991317)) (lf 878304193596047406)) (node (node (lf 129204361732267) (lf 9150449851752004452406) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970752647314) (lf 972886377539240006) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2023647) (lf 1135026965952036954))) (node (node (node (lf 1613957) (lf 131948912214032) (lf 1613957) (lf 1613957)) (node (lf 103916399648939) (lf 1008923970718318664) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 6936741460621285212172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3227973)) (node (node (lf 12013756563) (lf 9298140883638609985564) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 76972189384712) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 972886377069330470) (lf 8255283307) (lf 8255283307)) (lf 3359103)) (node (node (lf 270351) (lf 8264979110216524578862) (lf 270351) (lf 270351)) (node (lf 120960239353996) (lf 93465736896554) (lf 120960239353996) (lf 120960239353996)) (node (lf 16577781943) (lf 8117459212916736180292) (lf 16577781943) (lf 16577781943)) (lf 1080971125167358006)) (node (node (lf 7315365933) (lf 864793387868880954) (lf 7315365933) (lf 7315365933)) (node (lf 5704818709) (lf 972892974609006674) (lf 5704818709) (lf 5704818709)) (lf 17249050865) (lf 1080949679992307728))) (node (node (node (lf 5033517067) (lf 1135043453861691408) (lf 5033517067) (lf 5033517067)) (node (lf 68723839311931) (lf 1080977167783460942) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 7969876222341210996748) (lf 778327) (lf 778327)) (lf 3162451)) (node (node (lf 1761431) (lf 8264961094718503436332) (lf 1761431) (lf 1761431)) (node (lf 43435608825863) (lf 118753631862792) (lf 43435608825863) (lf 43435608825863)) (node (lf 1957999) (lf 936846584397103154) (lf 1957999) (lf 1957999)) (lf 13086916624)) (node (node (lf 1237135) (lf 1116988373153153070) (lf 1237135) (lf 1237135)) (node (lf 113813078204559) (lf 120959097602104) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980598971) (lf 936857581392625734) (lf 16980598971) (lf 16980598971)) (lf 981891934036115520)) (node (node (lf 4362461201) (lf 9298140900131284402234) (lf 4362461201) (lf 4362461201)) (node (lf 8191327264458147414166) (lf 3758407688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913) (lf 837765192095219728))) (node (node (node (lf 95118293049483) (lf 8855220867485170778140) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916399599773) (lf 1080981565829988436) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709622460577) (lf 891794094777892884) (lf 123709622460577) (lf 123709622460577)) (lf 3244381)) (node (node (lf 3959660571) (lf 1080958476085690412) (lf 3959660571) (lf 3959660571)) (node (lf 48933703852101) (lf 909804096918732812) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 990899676335603768) (lf 1974385) (lf 1974385)) (lf 981891931620196380)) (node (node (lf 1581217) (lf 8855446057362144362542) (lf 1581217) (lf 1581217)) (node (lf 62128917192721) (lf 909834889686761540) (lf 62128917192721) (lf 62128917192721)) (lf 1153060609606779068) (lf 1080977173353726030)) (node (node (lf 133053122240658) (lf 963875879145603136) (lf 133053122240658) (lf 133053122240658)) (node (lf 136904298930391) (lf 115454224302088) (lf 136904298930391) (lf 136904298930391)) (lf 3522847) (lf 1135007169977434128)))) (node (node (node (node (lf 873778601320824964) (lf 123151745351696) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1107989974220161174) (lf 981897974504865864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 114356457701384) (lf 1810525) (lf 1810525)) (lf 3440955)) (node (node (lf 5435957257) (lf 8855301932278463594524) (lf 5435957257) (lf 5435957257)) (node (lf 1564847) (lf 8855446081551400173658) (lf 1564847) (lf 1564847)) (node (lf 1958119) (lf 7748542319452104507412) (lf 1958119) (lf 1958119)) (lf 3482023)) (node (node (lf 103914386186389) (lf 9298276000423524368428) (lf 103914386186389) (lf 103914386186389)) (node (lf 14027415749) (lf 14965735462) (lf 14027415749) (lf 14027415749)) (node (lf 8121147479) (lf 7748524327043827548220) (lf 8121147479) (lf 8121147479)) (lf 963877534318641198)) (node (node (lf 129205167055019) (lf 1135007169977581622) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369429) (lf 936859779543466058) (lf 48933972369429) (lf 48933972369429)) (lf 2105473) (lf 1117024662070427760))) (node (node (node (lf 4765048839) (lf 1008923970718318608) (lf 4765048839) (lf 4765048839)) (node (lf 138001394393259) (lf 1080983764853276744) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 882782497342423052) (lf 139103322218715) (lf 139103322218715)) (lf 3162439)) (node (node (lf 46731190509573) (lf 9298275991627431346204) (lf 46731190509573) (lf 46731190509573)) (node (lf 1663171) (lf 122607492284424) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 972870983906426922) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 188431) (lf 864786790799114286) (lf 188431) (lf 188431)) (node (lf 44535523139655) (lf 1004406082942500914) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710259286072) (lf 7969930296323065118788) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 107214866546746)) (node (node (lf 11611234445) (lf 8855301948771138011194) (lf 11611234445) (lf 11611234445)) (node (lf 65426915254355) (lf 990910671653404760) (lf 65426915254355) (lf 65426915254355)) (lf 17249018081) (lf 819749693805658128))) (node (node (node (lf 11476885643) (lf 774704903452196892) (lf 11476885643) (lf 11476885643)) (node (lf 68723570860061) (lf 8265105228598277226574) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 7969885229540465754124) (lf 1827031) (lf 1827031)) (lf 3408215)) (node (node (lf 14429642887) (lf 864785691287486508) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 7248535560) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 7969876243231931924530) (lf 7449927759) (lf 7449927759)) (lf 131954482479120)) (node (node (lf 1826959) (lf 9298086850338686091310) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125265038) (lf 882808887433527356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250171) (lf 990900776921169990) (lf 16846250171) (lf 16846250171)) (lf 1135014321366990912)) (node (node (lf 7583834157) (lf 105558754000960) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 846770192460890120) (lf 1777753) (lf 1777753)) (lf 3195149) (lf 95663149137936))) (node (node (node (lf 11611119757) (lf 7600878299267658596380) (lf 11611119757) (lf 11611119757)) (node (lf 139101174472877) (lf 1080983764853276756) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397716005126304) (lf 972858889278521364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408225)) (node (node (lf 10537361547) (lf 8265069181109560524844) (lf 10537361547) (lf 10537361547)) (node (lf 12101460473106039095364) (lf 990868890211549196) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140753663541456) (lf 972886377069330488) (lf 140753663541456) (lf 140753663541456)) (lf 1135014318951071772)) (node (node (lf 352291) (lf 9298239972726016966702) (lf 352291) (lf 352291)) (node (lf 132506252353743) (lf 945863686705791044) (lf 132506252353743) (lf 132506252353743)) (lf 1056879) (lf 119859854393428)) (node (node (lf 466995) (lf 1116998268757901376) (lf 466995) (lf 466995)) (node (lf 136354476007638) (lf 882808885621522440) (lf 136354476007638) (lf 136354476007638)) (lf 3162411) (lf 1080966172666970128))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105558753935376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 466965) (lf 9298122889031309770816) (lf 466965) (lf 466965)) (node (lf 121510733439179) (lf 103361341259784) (lf 121510733439179) (lf 121510733439179)) (lf 3178801)) (node (node (lf 5301985295) (lf 837755297430192156) (lf 5301985295) (lf 5301985295)) (node (lf 1135012671898730652) (lf 1135030259721961556) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 7674692292762348781588) (lf 1925351) (lf 1925351)) (lf 3539297)) (node (node (lf 14698373275) (lf 1116987273641623596) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519692063694914) (lf 882810540257738772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 972891874627551288) (lf 16846315731) (lf 16846315731)) (lf 107213927120940)) (node (node (lf 10847144907794593103878) (lf 864791188845625398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026216531) (lf 990899676537126980) (lf 63228026216531) (lf 63228026216531)) (lf 2105567) (lf 1008923977362178134))) (node (node (node (lf 4630618117) (lf 981897974504865808) (lf 4630618117) (lf 4630618117)) (node (lf 8120705081) (lf 117653516222536) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 6936642381429482881036) (lf 51133398294557) (lf 51133398294557)) (lf 3408193)) (node (node (lf 5570453523) (lf 1134992876326420508) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 9150666047623862812768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712081639) (lf 103358120001574) (lf 16712081639) (lf 16712081639)) (lf 3449251)) (node (node (lf 121508719730837) (lf 8855256906177794457646) (lf 121508719730837) (lf 121508719730837)) (node (lf 14832722061) (lf 122610311200806) (lf 14832722061) (lf 14832722061)) (node (lf 16712130803) (lf 7969930291925018607676) (lf 16712130803) (lf 16712130803)) (lf 878307492667850806)) (node (node (lf 1053944579064422538) (lf 1116992771199762486) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5704933397) (lf 122609103372362) (lf 5704933397) (lf 5704933397)) (lf 8658034801) (lf 819740897712504848))) (node (node (node (lf 40133315338245) (lf 1117012562409111568) (lf 40133315338245) (lf 40133315338245)) (node (lf 9224227824150620029082) (lf 1135030259721961544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 7231970430594467725324) (lf 15101304989) (lf 15101304989)) (lf 3260747)) (node (node (lf 1237015) (lf 783720898799976492) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 107758515421192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030764498567338) (lf 846770195682263082) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 107213926793232)) (node (node (lf 1319055) (lf 8855301942174068244526) (lf 1319055) (lf 1319055)) (node (lf 114912858300615) (lf 105015977410616) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389615707) (lf 8117540277710028996676) (lf 8389615707) (lf 8389615707)) (lf 1080971125435793466)) (node (node (lf 104465350082702) (lf 1135009369000837178) (lf 104465350082702) (lf 104465350082702)) (node (lf 103367511432038939215052822) (lf 846753699786227720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162371) (lf 94563637493776))) (node (node (node (lf 15944059559947) (lf 6715398554930970476572) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094009373) (lf 9298140911126400680014) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471084095537184) (lf 81367618863124) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211609)) (node (node (lf 118757994446996) (lf 8265006130714777223212) (lf 118757994446996) (lf 118757994446996)) (node (lf 1035945575395639430) (lf 1004400582834143244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 972880879511109688) (lf 16175194287) (lf 16175194287)) (lf 878301993364799516)) (node (node (lf 6509830173) (lf 1116988373153251374) (lf 6509830173) (lf 6509830173)) (node (lf 44535523123217) (lf 945859282216828988) (lf 44535523123217) (lf 44535523123217)) (lf 68726792364093) (lf 123158389325896)) (node (node (lf 1466419) (lf 1116998268757803072) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 891810587452260360) (lf 66526963769431) (lf 66526963769431)) (lf 3375389) (lf 1135002771930857488)))) (node (node (node (node (lf 1597573) (lf 1080969471201902608) (lf 1597573) (lf 1597573)) (node (lf 31339772796967) (lf 8855446067257749012544) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 972885277557686280) (lf 120410684874907) (lf 120410684874907)) (lf 3359031)) (node (node (lf 13892706439) (lf 9150422815860589019164) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 8265123247394833252438) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 7305793440084505690132) (lf 1925315) (lf 1925315)) (lf 3178861)) (node (node (lf 51131384569869) (lf 8855401020266358947884) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233317385788735498) (lf 936830092729516052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389599317) (lf 118754504278072) (lf 8389599317) (lf 8389599317)) (lf 1080971124496269356)) (node (node (lf 90068884532266470469812234) (lf 8043645207327418089526) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 909835982755938374) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2056415) (lf 1008926176385433690))) (node (node (node (lf 13221601413) (lf 1135020364117164048) (lf 13221601413) (lf 13221601413)) (node (lf 94905178124558541550665770) (lf 136347495596104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 666609717912698892) (lf 68725987057693) (lf 68725987057693)) (lf 3547567)) (node (node (lf 14161191059) (lf 1116978477548601372) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 118760074371160) (lf 1597507) (lf 1597507)) (node (lf 16644964582) (lf 936852081955274790) (lf 16644964582) (lf 16644964582)) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 837765193034842158) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832672909) (lf 122606955462698) (lf 14832672909) (lf 14832672909)) (node (lf 16577880279) (lf 7674737355146901635140) (lf 16577880279) (lf 16577880279)) (lf 963877534855512118)) (node (node (lf 7315234859) (lf 8855446061760190873654) (lf 7315234859) (lf 7315234859)) (node (lf 5973385237) (lf 990906273405468735) (lf 5973385237) (lf 5973385237)) (lf 8657969217) (lf 927827290380009488))) (node (node (node (lf 1188989884648439812) (lf 1135030259721961488) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362575931) (lf 963883575726997582) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 8117414146134136815628) (lf 1826911) (lf 1826911)) (lf 3457359)) (node (node (lf 1237139) (lf 9297942734051098345516) (lf 1237139) (lf 1237139)) (node (lf 1630279) (lf 114355585286152) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 846774590507515954) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 107215269134352)) (node (node (lf 1269903) (lf 95663149350958) (lf 1269903) (lf 1269903)) (node (lf 114912858267791) (lf 122609103093816) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980599027) (lf 7748569368537659473990) (lf 16980599027) (lf 16980599027)) (lf 927848738507571264)) (node (node (lf 4362461229) (lf 1116994970223018042) (lf 4362461229) (lf 4362461229)) (node (lf 119311441649815) (lf 846758097832804360) (lf 119311441649815) (lf 119311441649815)) (lf 3318163) (lf 1116987273641295888))) (node (node (node (lf 9887652997286160605194) (lf 7600842270470639566876) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 106115557187757) (lf 9298276019115222040654) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474265) (lf 7674647256766074994708) (lf 141302345474265) (lf 141302345474265)) (lf 3440987)) (node (node (lf 14496825492) (lf 927836086473392172) (lf 14496825492) (lf 14496825492)) (node (lf 48933703852103) (lf 846753702135431180) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 936856480001851448) (lf 16040911023) (lf 16040911023)) (lf 927848736091652124)) (node (node (lf 1319069) (lf 9298122879135705120814) (lf 1319069) (lf 1319069)) (node (lf 62128917192777) (lf 105015977803836) (lf 62128917192777) (lf 62128917192777)) (lf 140754468946140) (lf 113262784577614)) (node (node (lf 133603213598867) (lf 8855365002464456196160) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426865737) (lf 108856349229064) (lf 66526426865737) (lf 66526426865737)) (lf 3359007) (lf 1008906378532012048)))) (node (node (node (node (lf 1204363) (lf 5637734416) (lf 1204363) (lf 1204363)) (node (lf 93696104730988573316399126) (lf 9298239982621621616704) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 972886377069330440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522871)) (node (node (lf 1140957193) (lf 7896071240443822080028) (lf 1140957193) (lf 1140957193)) (node (lf 1581247) (lf 8855446079352376918102) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 8117450179329202356244) (lf 7315693637) (lf 7315693637)) (lf 3309933)) (node (node (lf 85837127663781805736280076) (lf 9298167914032467279916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772377291) (lf 81371108990996) (lf 15772377291) (lf 15772377291)) (node (lf 1024085) (lf 7969876248729490063420) (lf 1024085) (lf 1024085)) (lf 878307492130979886)) (node (node (lf 102815948431499) (lf 9298023804341949300790) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 990900776048754758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1958111) (lf 1080987068958376032))) (node (node (node (lf 1105927) (lf 136347495596048) (lf 1105927) (lf 1105927)) (node (lf 103916399648923) (lf 1080981565829988424) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 7969759128750899150860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3260741)) (node (node (lf 14161240211) (lf 8855446047466539712540) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 81370235961352) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 801734195918815274) (lf 7315742795) (lf 7315742795)) (lf 3383707)) (node (node (lf 221207) (lf 8855274920576303972398) (lf 221207) (lf 221207)) (node (lf 120959836651660) (lf 105015306289202) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577650871) (lf 891820485607211076) (lf 16577650871) (lf 16577650871)) (lf 1116999922186387510)) (node (node (lf 7315234829) (lf 864793388674187322) (lf 7315234829) (lf 7315234829)) (node (lf 102762089264516544363790356) (lf 990907373118521426) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249050849) (lf 1116978477548142608))) (node (node (node (lf 11476770955) (lf 6715389547731715719196) (lf 11476770955) (lf 11476770955)) (node (lf 4094124061) (lf 1117005965339295822) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 8117450174931155845132) (lf 778319) (lf 778319)) (lf 3277139)) (node (node (lf 12282159251) (lf 8855256905078282829868) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 120959097602056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 7231970451485188653106) (lf 7584211023) (lf 7584211023)) (lf 117660831105040)) (node (node (lf 1564823) (lf 1135002771931070510) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125297862) (lf 12818677816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315739) (lf 7969939304621831503942) (lf 16846315739) (lf 16846315739)) (lf 1008913531800387648)) (node (node (lf 7583834159) (lf 9298167921729048674362) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571222) (lf 103358119854088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449) (lf 864786790262095888))) (node (node (node (lf 10537246859) (lf 9150368772665060474908) (lf 10537246859) (lf 10537246859)) (node (lf 139100906021037) (lf 1117010363385823316) (lf 139100906021037) (lf 139100906021037)) (node (lf 9445746397716005191888) (lf 909808493555810324) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277149)) (node (node (lf 6107144219) (lf 1116987273641525292) (lf 6107144219) (lf 6107144219)) (node (lf 44535120437257) (lf 936825694683004940) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194641) (lf 107759387836472) (lf 7584194641) (lf 7584194641)) (lf 1008913529384468508)) (node (node (lf 1843361) (lf 9150593962542034059310) (lf 1843361) (lf 1843361)) (node (lf 12396716465226540187664) (lf 909834883244310596) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 139104999932092) (lf 1117005970372755534)) (node (node (lf 133053390676114) (lf 981890277923520576) (lf 133053390676114) (lf 133053390676114)) (node (lf 15101272279) (lf 118753161838600) (lf 15101272279) (lf 15101272279)) (lf 3162407) (lf 864793387331960848)))) (node (node (node (node (lf 1089541) (lf 131948912115728) (lf 1089541) (lf 1089541)) (node (lf 135252682399894) (lf 1008919572671742024) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332555817045) (lf 972892974139195400) (lf 53332555817045) (lf 53332555817045)) (lf 3506491)) (node (node (lf 5436088337) (lf 9150449837458353291292) (lf 5436088337) (lf 5436088337)) (node (lf 1581121) (lf 9150593986731289870426) (lf 1581121) (lf 1581121)) (node (lf 2023655) (lf 7748569341049868779540) (lf 2023655) (lf 2023655)) (lf 3277173)) (node (node (lf 121506572230805) (lf 6863008546213539004462) (lf 121506572230805) (lf 121506572230805)) (node (lf 14832771275) (lf 105015977410598) (lf 14832771275) (lf 14832771275)) (node (lf 8121147447) (lf 7969885255928744820796) (lf 8121147447) (lf 8121147447)) (lf 981891932828155950)) (node (node (lf 837765199746654346) (lf 9150512902146787754038) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995625029) (lf 945866978798223434) (lf 51132995625029) (lf 51132995625029)) (lf 8658067577) (lf 1135039060579942512))) (node (node (node (lf 13355835527) (lf 1080981565829988368) (lf 13355835527) (lf 13355835527)) (node (lf 102816351084699) (lf 1117012562409111624) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 891789696731381772) (lf 16980353243) (lf 16980353243)) (lf 3293511)) (node (node (lf 5704491029) (lf 6715398563727063498796) (lf 5704491029) (lf 5704491029)) (node (lf 1728707) (lf 12818251784) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 990885382684344362) (lf 16040943787) (lf 16040943787)) (lf 3539327)) (node (node (lf 778263) (lf 7600923345159537033262) (lf 778263) (lf 778263)) (node (lf 61028197556295) (lf 882810542271004722) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130777) (lf 8117504248913009967172) (lf 16712130777) (lf 16712130777)) (lf 107214866645050)) (node (node (lf 12684992653) (lf 9150449853951027707962) (lf 12684992653) (lf 12684992653)) (node (lf 48934106587159) (lf 118754504335448) (lf 48934106587159) (lf 48934106587159)) (lf 17249018049) (lf 837764092583575568))) (node (node (node (lf 13624369291) (lf 8264916049926136627228) (lf 13624369291) (lf 13624369291)) (node (lf 4362575917) (lf 9150548944137946316878) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 891789699281633292) (lf 1827023) (lf 1827023)) (lf 3424599)) (node (node (lf 14429905047) (lf 7600923344060025405484) (lf 14429905047) (lf 14429905047)) (node (lf 118211393151111) (lf 860268902083624972) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 7969885250431186681906) (lf 7449731119) (lf 7449731119)) (lf 136352529055760)) (node (node (lf 8191210140627507527822) (lf 963865983540953134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1004410481660166204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846119099) (lf 8117504252211544850506) (lf 16846119099) (lf 16846119099)) (lf 113262784528456)) (node (node (lf 7583670289) (lf 963875879145504832) (lf 7583670289) (lf 7583670289)) (node (lf 53332287348821) (lf 972870983906312200) (lf 53332287348821) (lf 53332287348821)) (lf 3244301) (lf 963865983540641808))) (node (node (node (lf 774704907278172292) (lf 7896026204447548293148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 139101174472861) (lf 1117012562409111636) (lf 139101174472861) (lf 139101174472861)) (node (lf 9445746397715736690848) (lf 990873288056438804) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440993)) (node (node (lf 12550643867) (lf 8855364991469339918380) (lf 12550643867) (lf 12550643867)) (node (lf 12101460473106039095304) (lf 76973062479884) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 942163) (lf 990900775847247928) (lf 942163) (lf 942163)) (lf 878301994438541356)) (node (node (lf 417827) (lf 9298276001523035996206) (lf 417827) (lf 417827)) (node (lf 16175079633) (lf 945863680263340100) (lf 16175079633) (lf 16175079633)) (lf 115457138689183988937637950) (lf 123158389325908)) (node (node (lf 499763) (lf 1135012667535818816) (lf 499763) (lf 499763)) (node (lf 51133398278219) (lf 891816085010481160) (lf 51133398278219) (lf 51133398278219)) (lf 3195179) (lf 1116994970222805008))))) (node (node (node (node (node (lf 1106053) (lf 963875879145439248) (lf 1106053) (lf 1106053)) (node (lf 499733) (lf 8265123235300205346880) (lf 499733) (lf 499733)) (node (lf 138003542139091) (lf 891820483057057800) (lf 138003542139091) (lf 138003542139091)) (lf 3211569)) (node (node (lf 11745222795) (lf 837755298235498524) (lf 11745222795) (lf 11745222795)) (node (lf 9298023808194401632412) (lf 1117024657037197396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990887) (lf 7748479269057321205780) (lf 1990887) (lf 1990887)) (lf 3162467)) (node (node (lf 8043618171440365453450) (lf 1135001672419541036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175256455500754599946) (lf 882786897200971796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 114356457701432) (lf 16846315699) (lf 16846315699)) (lf 963877534184423468)) (node (node (lf 10847144912192639614982) (lf 7600923349557583544374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222141603906) (lf 1004423676336767044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105535) (lf 1080981571400237142))) (node (node (node (lf 4630683653) (lf 1008919572671741968) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 119852807913544) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 7231790286609372577804) (lf 68725718605853) (lf 68725718605853)) (lf 3440961)) (node (node (lf 10134659219) (lf 981870486714220572) (lf 10134659219) (lf 10134659219)) (node (lf 106115624304800) (lf 9298240000213807661152) (lf 106115624304800) (lf 106115624304800)) (node (lf 1974503) (lf 107756703383590) (lf 1974503) (lf 1974503)) (lf 3506553)) (node (node (lf 121508719730829) (lf 9150404811357684154414) (lf 121508719730829) (lf 121508719730829)) (node (lf 14832771269) (lf 12818677798) (lf 14832771269) (lf 14832771269)) (node (lf 16712130791) (lf 936852083834486844) (lf 16712130791) (lf 16712130791)) (lf 107214598111286)) (node (node (lf 1417261) (lf 1135007169977679926) (lf 1417261) (lf 1417261)) (node (lf 6241853525) (lf 945870277333106768) (lf 6241853525) (lf 6241853525)) (lf 8658034785) (lf 837755296490422288))) (node (node (node (lf 1188959098322862084) (lf 1135026961187029008) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9224227824150619963546) (lf 1117024657037197384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 7305757406889440149516) (lf 139103322218653) (lf 139103322218653)) (lf 3293515)) (node (node (lf 3691175955) (lf 8264925065921484406828) (lf 3691175955) (lf 3691175955)) (node (lf 97926681115941660810297348) (lf 122608700391432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930605) (lf 7969876238833885413418) (lf 68727060930605) (lf 68727060930605)) (lf 107214061027344)) (node (node (lf 1564833) (lf 9150449847353957941294) (lf 1564833) (lf 1564833)) (node (lf 131405666967755) (lf 122608163455032) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389615675) (lf 972885278900027460) (lf 8389615675) (lf 8389615675)) (lf 1116999922454822970)) (node (node (lf 130854635823274) (lf 981886979388637242) (lf 130854635823274) (lf 130854635823274)) (node (lf 119311441748167) (lf 972854491231649800) (lf 119311441748167) (lf 119311441748167)) (lf 3187075) (lf 963864884028997648))) (node (node (node (lf 15944059559941) (lf 6862972507520915324956) (lf 15944059559941) (lf 15944059559941)) (node (lf 8389107757) (lf 8855446074954330406990) (lf 8389107757) (lf 8389107757)) (node (lf 106390194929471084095471648) (lf 846758097832951828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277145)) (node (node (lf 118757994446996) (lf 8855301941074556616748) (lf 118757994446996) (lf 118757994446996)) (node (lf 44535120453701) (lf 105012756152332) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 103361341259832) (lf 16040943823) (lf 16040943823)) (lf 878304192388087836)) (node (node (lf 4362346513) (lf 1135002771931168814) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192783) (lf 1004418178241675324) (lf 62128917192783) (lf 62128917192783)) (lf 114852675792889672121417788) (lf 131954482479176)) (node (node (lf 3959873587) (lf 1135012667535720512) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 972875381952888840) (lf 66526426882121) (lf 66526426882121)) (lf 3391773) (lf 864791188308672528)))) (node (node (node (node (lf 1138823) (lf 1116998268757737488) (lf 1138823) (lf 1138823)) (node (lf 93694038668630720082395158) (lf 9150593972437638709312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407790235) (lf 990899676335603720) (lf 138003407790235) (lf 138003407790235)) (lf 3408183)) (node (node (lf 13892968591) (lf 9297996768450533867548) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 8855419057754612645974) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 7674728321559367811092) (lf 1990851) (lf 1990851)) (lf 3195245)) (node (node (lf 85835946946058649289785356) (lf 8265123224305089069100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14698537163) (lf 945837291984273428) (lf 14698537163) (lf 14698537163)) (node (lf 1024121) (lf 7305793462074738245692) (lf 1024121) (lf 1024121)) (lf 1116999921515298860)) (node (node (lf 102816082665643) (lf 8265006136212335362102) (lf 102816082665643) (lf 102816082665643)) (node (lf 981902380672499858) (lf 1004417079401119814) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056383) (lf 1080983770423492698))) (node (node (node (lf 1220741) (lf 119852807913488) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665754) (lf 138546787287112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 846753699786440716) (lf 68725718556701) (lf 68725718556701)) (lf 3178821)) (node (node (lf 12013723795) (lf 1134992876326518812) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 120959097626716) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 103361341259814) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 8117414157133615939724) (lf 837765193840148526) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120960239354052) (lf 882810541734133802) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577880247) (lf 7748524331441874059332) (lf 16577880247) (lf 16577880247)) (lf 981891933365026870)) (node (node (lf 59926403964941) (lf 9150593966940080570422) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820741) (lf 990906273606893648) (lf 6241820741) (lf 6241820741)) (lf 8657838145) (lf 963856087935844368))) (node (node (node (lf 2885787659) (lf 1117024657037197328) (lf 2885787659) (lf 2885787659)) (node (lf 35738222026797) (lf 981897974504915022) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 846753703007846412) (lf 794719) (lf 794719)) (lf 3490127)) (node (node (lf 1237127) (lf 7084369473998944649260) (lf 1237127) (lf 1237127)) (node (lf 47834058006599) (lf 122609505796104) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590572) (lf 882803388063350834) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 13086818320)) (node (node (lf 1564827) (lf 1008901980485648430) (lf 1564827) (lf 1564827)) (node (lf 131405666967695) (lf 115461539381304) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980599019) (lf 7969930297422576746566) (lf 16980599019) (lf 16980599019)) (lf 107215269298240)) (node (node (lf 3154485265) (lf 1135009369000935482) (lf 3154485265) (lf 3154485265)) (node (lf 135804116164807) (lf 882786895388639240) (lf 135804116164807) (lf 135804116164807)) (lf 3326211) (lf 1135001672419213328))) (node (node (node (lf 9887652997285959254020) (lf 783712102706954268) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106115557187741) (lf 981902372551442516) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 846758097833099284) (lf 141302345474209) (lf 141302345474209)) (lf 3539291)) (node (node (lf 1269787) (lf 981879282807144492) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 882810539720867852) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040714415) (lf 945863679390810168) (lf 16040714415) (lf 16040714415)) (lf 107212853379100)) (node (node (lf 12953329821) (lf 8265123225404600696878) (lf 12953329821) (lf 12953329821)) (node (lf 53331750363153) (lf 122608163848252) (lf 53331750363153) (lf 53331750363153)) (lf 140754468946108) (lf 963883583041880142)) (node (node (lf 102266796662930) (lf 9150512907644345892928) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526963769417) (lf 111055640920072) (lf 66526963769417) (lf 66526963769417)) (lf 3408159) (lf 1080963973643681808)))) (node (node (node (node (lf 1597579) (lf 117653516124176) (lf 1597579) (lf 1597579)) (node (lf 104465887019158) (lf 9298276011418640646208) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956933029609626) (lf 972888576092618760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035)) (node (node (lf 44531361882121) (lf 8043645193033766928412) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564859) (lf 9150593984532266614870) (lf 1564859) (lf 1564859)) (node (lf 827461) (lf 7748524305053594992660) (lf 827461) (lf 827461)) (lf 3342701)) (node (node (lf 85837127663781805736230924) (lf 9150666019036560490540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 105014769303590) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172049240148) (lf 882808888305942588) (lf 13724936103172049240148) (lf 13724936103172049240148)) (lf 107214061240366)) (node (node (lf 129205167038635) (lf 1080963973643829302) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 1004423676470984774) (lf 48933972369477) (lf 48933972369477)) (lf 1958079) (lf 1117015865977405536))) (node (node (node (lf 2617319431) (lf 138546787287056) (lf 2617319431) (lf 2617319431)) (node (lf 138001394393267) (lf 1117010363385823304) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441811996) (lf 765688909715030028) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3293509)) (node (node (lf 14161436819) (lf 9298167905236374257692) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 12818104328) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 882798990016839722) (lf 7315742763) (lf 7315742763)) (lf 3408255)) (node (node (lf 221199) (lf 9150422825756193669166) (lf 221199) (lf 221199)) (node (lf 120960239304844) (lf 122607492333618) (lf 120960239304844) (lf 120960239304844)) (node (lf 9150697582724241866934) (lf 7969903274725300846660) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014320695902262)) (node (node (lf 59927477723149) (lf 8043645209526441345082) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 115455969452114) (lf 1761367) (lf 1761367)) (lf 17249050817) (lf 1134992876326060048))) (node (node (node (lf 11476787339) (lf 7084324429206577840156) (lf 11476787339) (lf 11476787339)) (node (lf 8389107771) (lf 1135020364117213262) (lf 8389107771) (lf 8389107771)) (node (lf 1843423) (lf 882782500026875916) (lf 1843423) (lf 1843423)) (lf 3424597)) (node (node (lf 14429642899) (lf 9150404810258172526636) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 120952655151112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 7674692309255023198258) (lf 7584210991) (lf 7584210991)) (lf 119859854393360)) (node (node (lf 1826967) (lf 927837186387722286) (lf 1826967) (lf 1826967)) (node (lf 8191291231262545068174) (lf 14966161464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315707) (lf 8117513257211776352326) (lf 16846315707) (lf 16846315707)) (lf 1080971125838446656)) (node (node (lf 7583686673) (lf 9298276008120105762874) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061472918) (lf 118753161691144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217) (lf 95662343831568))) (node (node (node (lf 95118293049477) (lf 9297942725255005323292) (lf 95118293049477) (lf 95118293049477)) (node (lf 139100906021021) (lf 1135024762163740756) (lf 139100906021021) (lf 139100906021021)) (node (lf 8302034753247350751392) (lf 936830091722686484) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3318163)) (node (node (lf 6107389979) (lf 1135001672419442732) (lf 6107389979) (lf 6107389979)) (node (lf 48933166948361) (lf 945832893937762316) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194321) (lf 936857579513495608) (lf 16175194321) (lf 16175194321)) (lf 1080971123422527516)) (node (node (lf 15101075617) (lf 9298167915131978907694) (lf 15101075617) (lf 15101075617)) (node (lf 15101206735) (lf 936856481008582724) (lf 15101206735) (lf 15101206735)) (lf 140754468700348) (lf 1135020368882270286)) (node (node (lf 1089973376620322962) (lf 1008911876090396736) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711885015) (lf 120952453529608) (lf 16711885015) (lf 16711885015)) (lf 3227943) (lf 102259413696528)))) (node (node (node (node (lf 872488965) (lf 136347495497744) (lf 872488965) (lf 872488965)) (node (lf 4362543159) (lf 1080977167783411784) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 990907372917112840) (lf 68725987057755) (lf 68725987057755)) (lf 3522875)) (node (node (lf 82209907356971112272592904) (lf 9298023790048298139676) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362575929) (lf 9298167939321234718810) (lf 4362575929) (lf 4362575929)) (node (lf 1892551) (lf 8117504222524730900500) (lf 1892551) (lf 1892551)) (lf 3309941)) (node (node (lf 121506840682645) (lf 7084369475098456277038) (lf 121506840682645) (lf 121506840682645)) (node (lf 14027415693) (lf 107764957872166) (lf 14027415693) (lf 14027415693)) (node (lf 7986896951) (lf 8117459208518689669180) (lf 7986896951) (lf 7986896951)) (lf 1080971124630487086)) (node (node (lf 1053944579064430763) (lf 981884780365381686) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6241820755) (lf 972888576562495562) (lf 6241820755) (lf 6241820755)) (lf 8658067569) (lf 1135043458626453624))) (node (node (node (lf 13355901063) (lf 1117010363385823248) (lf 13355901063) (lf 13355901063)) (node (lf 138001260109995) (lf 1135026961187029064) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 936825693676175372) (lf 14832853149) (lf 14832853149)) (lf 3424585)) (node (node (lf 10537312403) (lf 6862972516317008347180) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 14965735432) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 7231970447087142141994) (lf 16846250187) (lf 16846250187)) (lf 107214597963811)) (node (node (lf 86441664369572614215221262) (lf 864786791604420654) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100948774286038799349235726) (lf 936846585403932722) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17249018073) (lf 936856481880997956) (lf 17249018073) (lf 17249018073)) (lf 963877535123947578)) (node (node (lf 103365704237196) (lf 9298023806540972556346) (lf 103365704237196) (lf 103365704237196)) (node (lf 48934106488855) (lf 120953527591004) (lf 48934106488855) (lf 48934106488855)) (lf 17248952545) (lf 864785690750451728))) (node (node (node (lf 13624500363) (lf 8855211860285916020764) (lf 13624500363) (lf 13624500363)) (node (lf 4362575901) (lf 9298122896727891165262) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 7969903243938975268876) (lf 1843297) (lf 1843297)) (lf 3473751)) (node (node (lf 14563860629) (lf 864785692092792876) (lf 14563860629) (lf 14563860629)) (node (lf 1035945575865442498) (lf 666609717040283660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 882808885621522488) (lf 16175194347) (lf 16175194347)) (lf 138551552344080)) (node (node (lf 1318945) (lf 981880382318870574) (lf 1318945) (lf 1318945)) (node (lf 1712209) (lf 1004413780195098684) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 8117513262709334491216) (lf 2072701) (lf 2072701)) (lf 13086916680)) (node (node (lf 7583834129) (lf 981890277923422272) (lf 7583834129) (lf 7583834129)) (node (lf 48934106603593) (lf 97860293378056) (lf 48934106603593) (lf 48934106603593)) (lf 3293453) (lf 1008901980485435408))) (node (node (node (lf 1171471) (lf 8855256896282189807644) (lf 1171471) (lf 1171471)) (node (lf 139100905906333) (lf 1135026961187029076) (lf 139100905906333) (lf 139100905906333)) (node (lf 876645) (lf 81371108671508) (lf 876645) (lf 876645)) (lf 3473761)) (node (node (lf 14698127515) (lf 981879282807242796) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 105013293023252) (lf 1663051) (lf 1663051)) (node (lf 942131) (lf 108858899480632) (lf 942131) (lf 942131)) (lf 878304193461829676)) (node (node (lf 1417349) (lf 7084387493895012302902) (lf 1417349) (lf 1417349)) (node (lf 131956429430990) (lf 1004418178778546244) (lf 131956429430990) (lf 131956429430990)) (lf 2105595) (lf 131954482479188)) (node (node (lf 417813) (lf 8265105220901695832128) (lf 417813) (lf 417813)) (node (lf 67626072694859) (lf 936852081955274760) (lf 67626072694859) (lf 67626072694859)) (lf 3244331) (lf 1135009369000722448))))))
set_option maxRecDepth 524288 in
private def p22086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fe352863e8d3b1ac4357466b8d6219aa30cc6b10c3117ce35a85f28b9f1ad42e746698d6a19a232cc6b50cb1192635a86488c2f1ad430b460d8d6a183234cc6990d3919d634c86748ccf1a6433346738d4219ca328c6a10ca1177635085dc8ccb1ab433246078d5a181a2e2c6ab0b89194e35586528afb1af42be46b38d6e15f2345c6bb0af91a2635c857c8be71acc2be44838d16120a2f8c689090504fe2f8813e8bdb17cc09f45cf8bda04fa002c5cf0009172e2e580048b8b171400245e782ca113c233867b0d62179c07981130a8e19e435a861703fe08ba71fc319068a0cda115c28f045508be147822e84630a3c118440188a210021e0c45307810f0e22983c2878b114c1e2433f88aa0cfa1a1c45506850c1e159830686170acc185430585660c12232c44f08c91186227846088c7113c2314e3382d638ca6cac4591b290aae0bb82aa9bfb116c6fe4e0d852e383270ac2bd1c29379e0b48de69bf312e46fc4de18a1237826d1c2af1b45371e1478dc685af0ac416b4d978536365a6bfc4411afd071e14d81c686bb11741ae441188b2104218cc2bb06310d5e22e835686ab11741aa435b88ba0d6a10cc2990431087614c821c871b0af41c64249852e0922120c29704810e5615e8394871f0af41c742e585720b921ecc45b07b10f5e22d83d687ab116c1ea42178532085a10dc29904350b8e15c82e285bf0ae416f42e185720b821c9c2bd07250f4622d83d087a7116c1e942a7852a0a9a23cc45708f1106622c8418882b116420a441388b2104a20bc459082d11de22b847688eb115c23a447b88ae11ea6f5c16f1bd517be2f7813e9c7b009c16346618d061982308c6a50c2138ee07e81288d3f18dc34f4e3982e60aa271bc08b010e006a163c2af058d38d614c852b01a2086a719c44f0b5e1192649cc9319430e641d683a91921324e65083a50742324a650cca1076635021c8c2bd072138c60b1825101e6044a717c3a51a85196e2d384531c520e0c334866b0d6a1ac433c865b1bde04c41e14e2d8b4e0fac2158e211c5705942f5c685022618b42f54e2981ee152c1c1840088d3113c2344e2789c2137c2484e258532034410b4e238cfa1a8e35286a29c43113c0b2842b08c9387e2c085890ad90e4628483909c37386c37c4e1d8b6615ba1c8c0b70721386e3ac82510e8d386615d84c30921091614b82449c2f05040a580e28c0712dc027848303161a2c31086029c2b02b41c94243831e090a709c16d01c538460eb89469c1f0af405683909c1b154c1224dc38b66370a705c2bd0721175633b85d49c13034410e4e078572127c1714247852e091a702c2970aa6091a627c0fd025d30de261805f0345072e14d81ca98670a540b782a6835306a461981ad189d06a60d981a9186d33160d88cc49c07071c2fdc4ed09d21242161c2af058506360c68ced035e17ea155c5c305550d1e18c8347066d36ce4a989e503a6207a0c6c4b702f6013c6d9818d1c0336342ec4dff8132026c5e14dfd81a60f526fdc0251be937e60bd8053031937de0de8c1e9beb125416445fb892a12dc157817b009e00940c685fb059118de33b86369be705040a580ea983f00ac0c04c0f983e0e846074df1817a044a6f7c3eb08c937b62e18177055137ae13e85b7055137a62d182a49bcf113c2d5837308cd37961578495058936ce0278db29b17124c6c54de39ba616c42cc40ed8b8603b223ec053031503b622b817708f903a6074814301d9378605b839484270a441094ddf80460b14024c0490ba218c26eec0230589376e22784670222376633d8dd78d62179a6eac0d301d5374e2a7854d0921374614a85bd0555373e14a82aa9b9b154422085729b9703d4201435988ba023c1ac4dc98c521a0634186809b8f152c07b822e9b8b0a5c2ad8dc389be16626e0c509016e07ca343c4830d0e133a16bc49900760b5a2e8c6ad0ba136fe27284fa9b7b12d46804dbb807201326dcc5b30ad936de2a8856c9b6b15842674db3803e025c0354db18b8e18ba6d7c4cb09061a1e34686ab0d0d36b62b1847e9b570b142678da98c661a4635086909b4f070c65d45fb9b4e17ea321c6431b4f1aac3174da5812a2fd26d1c497004e0ecc1644da182ca04fc23285ed0d6a19e26cfc6430d5617626cec3791b37138c27d4d99828a050c0e585910439365e27281ca9b2b154420a4d9380aa01f2268c45708f9133629e853f0b3111fe268847f0999364625a84ce814f02a4053815c86b313bc1ac41c9853607222bbc45d09de0d722bac5750afe15da6c7c45d06b118f633b863c8c8f191c2fd463b8d56190a2e3c5c70c75363635585fa9b17158c267465581a605722e4c5c90ca917362e686009b13133c32186478d561a320e2c29b038917362e686468beb1aac2fa42cb856e0b2a2ffc6a10bfd361e05680c29b0b19fc2f1c69b0bc5360e06b80db0035035606c80d50035360606780cd00350aa614a82a89aff154407f84149afb02ac0f94cc5836a06ac6624d7b8286052c0974d7982da03440754d778b0a160c15c82bb06b935d66ba820303fa334a6baccd703f6338a6b9c145029a04ba6b8c5870afe03f41224d6f9ad61d5c36681d70e2935ae6b5871f03a61b6a6b6c0ab0036123c0fa47d383aa077c3e94d6b83aa077c3634d6983aa077c3f14d678052030a6b2c16b0549) (ReplayFast.packedGroup 6 0xb246d484ca9e8b18dc6d14f43806e011a7a0c29705323b7279fc4b70d552ac65588023003e2bba558cac3004a2ac279ec1cf03b2251279dc1d703be24ea79cc1d709953cde2b08d90828f05540a380ea9e6b013c0288b2f164e2dca024c02300920b1a799c1df03ae24fa796c04f00d52c9e14b829b1647130c02f81a4963f19841e24b1d88aa021409f430b80a612e41854b19816e14240fb4b17852e0a6c7964ab780660b2a037c06f003a2adc01182cb163d01be0378ae182aa051c071406f964e0a6414b8edd16322c74249806f05320a5c76e8b19052a0a14140855f034e3ccc0de8b1715c212dc02784cf0d2a177c0358095156d01be14c82971dba2c642c78587052a01bc58e81250ada0a0a037cb2705320a5c76e8b191e662c5c0d38109096e2c746fb812515c22c8c02786ab1d2601ba799c1b9163b07f458e4f31812a01aa797c1231acd3cb602a819c9e4b05540a38f249e570f1c794c49f05c93c9e01882ca9e4b0b2c01880e29e230dec7884f2384c21a6a790c28f0a8e17ca78fc25704c226ca78ec2530196148c0f3821f04261a6c30686229e373c6c78e8a1d06d6206a78ec37306ce204a78dc81d143e0da45204f19890e0b8c1c583d89d17141c7454f17931e26141b787e6842314740f3822104213c562a385669d7b006c71b8ebc9e2705d406984790b020f5a788c5bf09a13a3e0a584188cbf021474740e581a6039232cc16901063b94234464d8106197c32c864d0cf20d0c2bd8f02854f05cc1534f0f820a157420a4e4f82ea16d47274f0d81e6151c1174e0584ea3812785c4430b6a09d42b94f098b42107c2334f0782e211e2782c58303953c0e0b4836f08d13c0621681148c37184430d4e4782ca03d42108e4708c93bfe06e83d8816302d4058815c9dfb0a5c07e815c9df703f41234ef981fe0c5420b4ef78afe13ea201c5450b5e03dc201866f0c56187c76482d49deb13bc047835a8d3f125c162869f0a2d3bce07d8e4981123922766c0cb1d993bc61b98a429ddf18643124e9784ee3a5a510ca2110560d8440f4a2186de0da45104eed889215ca706c0fd1c193bae10f87f09dd303d42128df09d3703f474d4ee78196148c09f861304253b462778ed09d7f3afc0894ee586823b8e326867e9dc301ec1398c4e9dbf079c6e34ed981963b6276ec0ab03dd3b6e06983d69db3114c147852303ce084c30a857c9daf020c04089589bbb16846ee4ed59c6e072a769c2bd0576104a768c08f03953b3e0eb88ca9d9b148c1094ecb86b230dc6fa4ec983f6371a763c30f1d8d39b6736864a9b57032c2918daa9d8f15fc2c184171d8b05346c74ec39b9e3b062c085831d6d3afe2f4861c8bcf10b42f34ebd8322072275dc0f508013ae60a684169d6b071c0e285911d693ade0e58eb582a6087273bc26d1ced3ace0c78df5811e37d2758c06b1d5f178431c4ead8b961802755c55b032e091a746c2971d19392e2a88e4a9d5331240da8d269d4f197433e4ea58cd619ea751c1150bd218a2750c5b31b7d3a7e2e08e389cab162c72a4e9d8cb219e42344e9b831e3812739c0f31ce53a6607c80fb003539ce12d8e729d2f03f47024e958b0216242b94e938bc21a5a748c52d0b313a3e26e83409d1b155c1228e8b8a061662744c16f1d0f17041544e85805e0602741c6290d0211a273ac0fd1ce93a062ad82469cff063c72a814d1c0939f60798251022939ee21685a108cd39e62db8e389cef38e40c7857f0b06091c0a68e549ceb063c72a858b048d39ce2a382308cab116c32a4e718b7e376a320c6410cfd39be06080bf003536762d98d9c9cdb19741e24e6b87ea3752734c1c5039613a40d14e6782a6038a732c37d1b7d398e0ba84789cc30df472840d581aa087272fc085068539762e08db49cb7157420c4e5987c60b3c29180cb0789395e2ab810103da092272ac18f0391394e26984fa9bbb37742334e5182ea11ea727c44308f5376e0b88dda9c9b03fc20b4e4b861e105a6f3c1651bcd392618980609bcf379c723cdd9022939166e484669c8703cc08a4e4189aa0b3c1a14e29859e0bf2704c0f50a8a0e0c2004e0389ca07226fac4ef039137be2e486349bd315142004ddf82a603aa6eec5670d3a19ea155c2950555376e222847a9b9717cc33c4dc38b9e19e22f8c5cb0be136d60b98dce9b5704fc3454da189ca071a6ccc61f0d093596003801101851af62498566831b06bc0c6460382f6180a1a3c2bb068d1aee2278da08d730abc6d5465b8a36196a35bc2991c111ad614d8e028d6305946ed46af855e377a356c5a71bdd1aae2498db48d4b114471446a18a9e370a121c29b04851a6e1468de88d070abc6fa4677855e377223ec4b908f9193e2e084fa8c5b11446e5430d828e36620c5c17b03150ace159830c88cf113c233418782f2061a0c2c17903090c261598308842b0a4410a421185220842107c291041d08b6147822c85ab0a346b242a5851a0a92162c2af05890b2615782c885630ac416a42d985620b621c3c2b5070d100e2288402868311541a045ed8c5a17b2315c62d0c55187e316861e8c2b18b430a413f8d0604fa2f4c6830bd11886341864e800b188400246098c4218222f0c6210bc1175e31085d68b9719dc2e545df8cee177a326c69b0c99190634d86408caf1a9432b460b8d4a182a32ec6a50cb9)) (q (ReplayFast.packedGroup 6 0x41161f38e6ca0870b3416788e101a60fdc1eb504181fe04aa80ac0ab1f81197e069901488831a0431084611c42197c20e87a905fe1104404503f82ca1ea281ec93b03b21f5a58fc6a7059e032c58f4feb8a3a169c7f5502da05a118a2f5c0f306c20fa40b2842b0bd540ee02b81a0a073292c2898a2ea06f10640a583d89cdb032c7365035928e40ce286893e9cdb0b3c2918e6ca06314747bc4e4d901607343ef444188823932475c8cd03a623aa306c5a708d1083e306820e8bd717ac231420f8c2e083c817c1c3045939a6134811680ab01547344e2b9c56119a7e7cfcf0f9540b66ec8f9aa05707440ee87e28c7b18f40c245f1860617c27eec43908e939b6736834291f710b41318dc891db3cf47e948c791da231c47884ef06c623ea476c36d06ce3f7427788ec9c87001c171425982ca0964721502984ba3fda722c5af1c8a0b52813c5ab08d1409612f8ff6827704ec1a14fcb9e7a3f4c3e58fcb11cd408e1f78d3f86c23fda60dcd3f1835408612f8dc89fc3160c3e588c903a63f8206ec0dd04391f261b687c898bb0bac62e501f91ba077c3e14d538a1e204269fcd3f05d6354a6c2c16907de11a46c2809e830b12640c24f999f32239280ec37106c61f0a80dcced17e20bac67b5019919e077c3dd469b82c6098c34d46258cd6189269ad0191a6a0bc46a3501985d60bdc6ac50178686405616683d6a02703cc716c0bd1c5940460928334822f10b473d8dd9022d179e2d085e6a01f1064225500d84421f9a805c1db03ba2012804c1db03ba203a803c979039e213a79ecf3d03b607740e887d4a00b0664141500392f6073c4284ff99ff2076c0ee8800a003169c7bc4fff887a15b2043c1050491015604380549e9b0a947a6853a9ffb160c6da4f878a1e3e1a7fdc03f079a0b927fcc81d03b2278a79ecf3d101a07343f04ff183ce3c6a7f2c58b0b063f927f3cfe7122d235e7f888d7043e23a231ec5f90c7a0b5a7fbc16b1fbd3fd61fa8eda9f5b3eb43e04e019c023cb2320c64108d108e611c81a29fe718ac1524ff1844208944674fef8b2e16540f981f1046a02bc0ae4fed82d63de27f5c1651ef1015602a81c49fd30b3c1e24fe78a26240a7f2c4430ad93f8e3e281df11bd3f866da88e69b9338cc6e482d49fbf16bc74182d49fbb236c0ea88c29fb72fe404a8c429fb323a40ef87cc9faf08943e64905920e143c4824fd58a26237a7e9cfd303ae07543df4fd391823f460ef87b89ef30fbc7b5cf7908d101c628e853a80db19f428e8f6a800301c4000806c9f9f0da447e4f7b9ef614ea7e6c225109d3f2e0e988c892371454289891a9f9302bc0f94fb786963eda773c4531dcd100e13084029def162c77b4603835e180a1a3c4bb068d1ae624a86b88d4b10743524f8d89263e32326c3650c9919661b486589e030594780465b87ca196a2f3c2570bcd3f161d48fc49f5705947d54ea588423a927e3c02505912c761498b1c9e0b022c7824e7584e639d2720c3631c8138262128e088d5b113c356418b835e062a06cc0d904393c4e1fa8f129e1b096c7864f0b8aa63c2a74dc2751d353be621f8ef89cf7059473d4e4b887a392a735c1751cd537ee1578dfa88fb05ec23e42d58b5e0b527d4c3771f5135fe22c8d7e8317013c25b818a9f8b125c17b82c69f8739a40ce4fc1805e04940614fbf814e030a7dec49b093a166278dc51d0425286e2338ee3068520964128a3910320da450d4a6794ce3c6a412c82506de0d94530482590860d844124fbb891212b220ac55508293ee67dc82f505de34c27dccc1505ce303278cc14b028604aa20ac0ff071210fc20a40d78022035c78c4a679f723eec1b2837114cd3eee7dc882706c621227dcc36f06da0d844144fb789420b8a7dac5970b22116c06d83d71f6700f40ae4fb193d60d944f04faf81060da419f4fad83ba077c46d4fab8842119254bc44f08a62a5a273c4e709213ea621c830f1d8f3b1c23d8141028a105c2c58d8e9f4f020c1b584d506853e960bb85c308f13e8e02a81a29f43160c2c5856c9f3f16f46da4ea581ea3e6a352c3dd0d4a3a942314f9d82d20da47844f9b82ca045273ec1631cf93e660ed81df0f91391e2d38e469f2f063c7024dbb804236ea7cac2770ae13e4e05580c29f23001c1654f8f80aa06825dcca4f085229925d2cba507fa2ee27c6c5610a2d3e2e08480c29f130abc1d78f3f1b5237ea7c3c51315113e1600a80c29f070e0c5284f819376075c4954eaf9d5e0b127bfc0ab03e93df603183349ef71a8c3444f799c4614ea7bbc6430d05049e093856e9eeb158453f4f73890e07ca79fc1af1e7d0e5624583949ee3115c22c88af14fe10845424f6f88b211747b6c05f09860c627b5c6a30a753da611982808ccb08740f8463187e219943184f6784fe15ca7b2c13108d13d8e22d84591ec302b41c74de1857a3782783c5b5088e3c1a453c41f114d3d7e25a8f47892a3d1a738c37d1ce1061601d81849ebb18641174f5b8aa21042035c05100d50c2602884b506113d662a9856e9dff14d477f4d8980a212d46c483089eaf065408182409eab101470a4f53841a2b9a7a8cb2f038601ba7a7c20d16a93d3631586a89e9702b46b34f4584b626d257fcf450d2a133a56ecf4115fe081456e8df704062c0a57fcf4115fe2b9c6fb820716893d2625b84ca9e8f) (q (ReplayFast.packedGroup 6 0x27e283dc41b1b9141be2d485a5101924960e989248fa307543e8506b85ba0102810cd691fca3e1e8108f86a0cb1f940ea88509e7705d426849519e762542831c16320c938460b1851d20c925a64008e1110391f764b4907b0fb92126831884892d325a40eb81d31401418e83781df20d525a64a081df12d121268318848a0f7201c0ea883ca0db41b483b907920f627840e9894ea0f741e41f6896103a627da83cc3ef07d641e40e989daa0f30fac1f7894ca0ef41d440d83ed106141d61f783eb102941b6836907320e341c44f281d312a541ce4ba81d3141d41c61f4896503a627ea836c81f10960fa441a50619ad24184836906f07de2542837ca0d03a625ca836c1df03ae250c1f7893aa0c3418442483ef1039418683183ef100238460ea87d69ad341846b48a1303a625e26b4cd691c214186830884ea0d7075c4a147eb8a7601c428d87eaa0d341a40e98ff2a0d3097c3d8506584be353a810c1df03ae4082831c7df03aa202a830cd69101d388e2d48e331c46414a4a8c95103a6278a81bc58b0b2240da7b3c2551365111e2c58583088e3d9a827c19500c1412e2d682a49a77016c69d46418c820bf2823c5a905493ee644c89b904b628427a6c88b1376095444d49d182c6353c28d89d09a9f16a47a64d359a6a308269dc4bd034930667dc8c191a760bac6a7504589420b7a637cc6f03fe3332270c4e10eb1223e126825f04c2223a4ccc225133124362d485ad148d1f663ec890d07ce0f844ed411782ca045a751c50f13cd274675180f501e62742821cdc908363e8281ec4950d5d3a8e0b1825f1d463f3a80fc58b1c3939a64a189ff13d60214734486784be0934433488b84be093444548b9917207547f9501993ca280c4f78e6d13253fce12f826110ed22e612f826111713ed612482849f33144c4fb4f658a262622734c9e113d639b44c7464b8a36192a726c74b04be1baa325c2cf0686192c324865d0cf23d947f44d7f807a0b8a09dc51b059e04ec1e24a1b83ce3b324f9c05b02b904ce1f38e6d1f3204cc7f98662921b27941ef89fa8fb3280c4ee83ed13e5137e0b28e68839b126c2c18db5026e164427284df1b961adc72184e50b0636d43ec81d9039a3f9480f47d989ca412427184d30fb21f5448f893d12820d9404190448fb31394824817509c6160c2698293039e200c3f38807010a14741f38e6d06be1f6423d88111ce210e42ce88050f52243440447d986be393a270c75b0a1a1d3a26fc4e50b0636d409b85911b961adc3ec44418a3a138c401808509c2137c36684910b4e113c149858b09a6164440083ef06c23ed440380d3100a1104345854b101235fc1c487a907b205942158a1a8fb3160c6da81372086139472684e3207a0fbc82381d920321f641b09028a08f1394289893ea087160c6da8137039e0734819c513100925761f583e512b94096110891ea04340cc4a4501f8fca14343ed4e4d8fbe0764726501983b2088c3e84ff58e26389a6e5cdcb0fc607644a34dcb839e07344074d939b9611a2662c02b1b2506a666281a889d713ac3ab81d90db513ae0ed81dd0d9904de09b84ab09d53f861b082cf08d23b8c72f4fb5810a0d847364b1f8a3a2c7c8294e4382ea138427185830b220fd47fa84791c863ed27e7c16304be0a92461c8c311b504de7f09019026e3f3a7d6cfad01d140760b4836908d140667f08513026e3f8a7f0ce5d09d713ac09b8fe09ffb089481044f1890e122c2784fe391be23140e987c491d723ac3e74fd982860f5258ec0f3163935fe1c48d7e9f9f411c4744fad81a60fea75fc0f304aa37c2486c4531c12151433586b291fb10bc786825b01e63afa476cc7b18fa11ac63b449b893612b2275c4f3026e160c6da88ec89cf13ac27344ed82d616bc11183e508d20f0c33e413789de139409b88fd0f96020c2698591120613b435b88d511e639ac1b2890d07be39b2470c3651cd913b609b85830b2213b42a0813709da139427789131f9e23f43e5808309a616441ed86b707ee235482788f289db13947f3413789da04dc8328fd91fc63eb41ef8e6b20c113b609b90651fb213b427784d30b22407c7d6901d0d6e0fe480c8e6b11c20b7c83087bf059e087c67d4fd982ee3742470c1df010639b44704f9981963fa209bcffd026e3e62761c21f2049231e2258334826f418c7fe813707d23f8a09bc4ed09d23ff482584ef09ca418c1bf81c1118e160c2c8904303be05ac813867d0cf2197430b86491fb204dc761906787ee150209bd01f01ba086475a82df0f8e07940f58189059e39043de8cf7026e080c1154fd983823ff4463904302d6409c33e86a30b5616447ec90530d6e4062821cffd09de407c2d590630b221efc78186790c923e9c821906589da139425650639ffa3eb2830c8e103be1f1a825d04b03be1c04248505f87aa0f4406d82e2a0bb0af415c83d0a0b709347fb5059857a14242485057849a1ef2761c7c30f7639643e3430d861a3b0a82ac70f09211c2e3858490a0a7088c03843c38a46032c2c585910cba18441e150518a9603dc200504f9cda2432826c365010639b21e1c3c31d9a0e040f2850aa0971b142484a1b859a286a81ad0351291412682481cd2079412649d81cf10013ed616f82e301ca00447da811d0185411e3e681d31195230e46181d30f81393672681cf1285) (ReplayFast.packedGroup 6 0x41b42be40cd82fe0332307d03113a2214c4158ed71dca39ea066c0d1019a052c0df8245032a07cc2478d808afb384406b41398afa3f9409c44f185d6314a09cc5831b6a04e47c38d6880c3052c0a980611b0104f67f988b904d2427a09cc57d02ea160c6da8071039a165c2ca84d30b2241944928615088e3c5c12b85470272034410c80d9097a06fc0bf8e1302363dfc6b6815d011213c209ccd6920de3bac3f781e7045e04f409c860f1e3518562c18db520ca15f40ba80711fca24946b4906f039a134c78b82850a8e06fc25e80d301a21f747758ed90fdd15f62c18db51ad2073450286151dda160c6da8d69140a420c424861f213e3e0407982551c5a15f230fc1d303be222c49a887301e638b44b146158b0636d47c3457d9e6627e225ec5970b2a12f40d28d3b00ae0572117c28f0a3a08840f3857d0c2a187c78d8135826a08ba841c1cd20e6160c6da8d691f0e28127f9cff303be426a502c5831b6a21240e6906521063c5c77685831b6a24946b48a0501e6095471681d4a107160c6da9082a0cb160c6da90651e2e420e2878d68a0cb160c0e6858b20c941ce2c5858320cb09d42b74a05940a1eca492c9250ff53d761b4836f13b120b67ae882c9bff0f643a84c3f8596110c1be833692b337fc61f809517e121961348810905720ac4ac81d313dd214e4328852a03b0d94522406d8b4e01b480e505b86de42527aec3611041061e01d818692970dbc1b4894a932b1ed44298a211cf524a64ca81d31251359e1308d669ddb09fc2c585831dd928163e887a8924b1f4c3fa460f9eba183a3f7c9250fdd256e4f38a0507ce256a438c95510e20f9c4b6489f84aa095c44f5043a102254c4b583df12c921060e9816710ca249c49b8f1d12d504ce2d487f3105a2104410851d026540ce13082571379248e4c781d3124540c6839884aa0430fd4073500d83ae25827d8cf331f6227e27f9d09b03a625ea7d8c1d312c50756402883303aa1f6a7bcc22113293dae4a4825712553a0e0b584688fff05ac741816b1fbe3c8c12687fe9ecb10ac7fe4f17a0ca2042751c58b0b0606f42b74d6784ae26ea492cf1703be2492654c1d31fee093449b4c9f901e416c3fe4c8fa10e1b724e8c89d03a621d2432c97d03a6285a038c5831b6a01c2403c1c31951200e2d3851b07ca3daa3e8c1d50f451ebe05b83928c9710ec2b640718b221adc03840d7901e20043ea88031016201c04283610b4e192a038c58300e20f6c836817509a213dc24d407189a61f4403880d709ee138c72190810f5e089411089852106393c4ad47af80e2160c0ba80d709ee11ec27184d30fa2390c8408063039a1ebc7278ea30a1e256a3d7c41b0b16160c269816703a61ebc223843b0ade16a412582752132274443247af83a621c4130908881af01c481087d080e31f4403884f70f5e035c11282211ec9035e27181cd09a6164476b908720e642047138a2101ae21b44f289ef00f627ec0b480631ace227421580bd08c6327c33c867f065a19242f18c8f06860bac04f486d83a6087c49347af89c63de43d784e321223e623d7c1cd02ce074c4368ff304be01ec3d7486d82ce074c4368b1f04c23fdc84c89229ef3138c0e684d30b22421c83990811c4e288406b8f7900f627ec6b3889d017a31da7bcc4e3039a01ec84640719ad201c411282211e2f425c4c8407192a235a442485a71e0619f435180710a2624840eb89a28fa3073477587d1093613dc2718e431e2e40cc2d487eb0d5218ac7e787ad088e143c8504f179c863bac407807b21091f467758f170fa13bae775900d101d3bae1128eea9e2f138c0e6908b2066073403d8fea8fa335a43e8822520191f466b4906f109225a40e6858b0b061f442b7824b04fe410c3d4880d0fce05941b690308fa335a46a98d6920ca1f4428e8f78813b3ec478b809d211d3fae2718feb04963842851c50f104121b604e886d1e2e423c7d8486d83a601ec436508b80f6422a841c50d1311256e4ca894913e2420c50248719252256c4aa904d12d91ebe43288710f5e21aa58fc92912ee25543d7c51d0446408a3d6c5a90f561eb43d28b1f0f5d42862d488210fe620b458f8840a0c3208442687f3105a0d8428e82231fd93de66b4906f12d24184424816b11f63de41b6807b0f65427e44d909d83ae21a284dca1503ae252284cc51d0446353a3f7c7e70fa31f443f7509783ae247a84ac3691445424e2878513106d42460b4908f1ec9408e0b490229cd339a40b485a7211e26144c3891f1fc2262a7f6c5a91fd9423e28e85a7204601c44ec86a70d024072811c5a706de3de27f9cd4f20861474491486da11e21ac438886d1fe6408a847d0630a3a248c47d8928a11b074c8398a2110ea3b0c49350859c9e41a63da86dd0fe220fc42981631c4e0f0c3138f229c23422c83490430fda38443d847b784c2097c3db4feb89c6422c84288010fce200c40587a906c23faa842c4e30b163874834d069210a42343d587b120461eb2846c16311f6353c28e87eca10b20b4846884ca0d341a48428261211b20843f987b706c23b0a845c80f0f6a1fc44258a211d8542260b381d31a9e1474494850d1241421e3ac81d30e4142163d682631059420e04288e0a1033b5c84081d3203227bc1b289e4a1033b5c493895312b223844b5507f8e2e074c3a5507d8b4a)))) (q (q (ReplayFast.packedGroup 6 0x19cc25e8a4307ba28da232c5a708c912f633983eb097919ce5148a2d07ca2892331c7870f1e0e0c3bf465f8862196633986328c3f0e946284619880a142a30ac69708fd183e63883a118f115f61d983a519dd14262848bcf07422f42284c3b3074a302a276c3a11ebd12f61f08a32888f0fec220c0d307b10f0e6c080ea878314243d7423d84a21d0a11aca470446265a117c1632131083e7d680e283d702c41c7413999460e8464a4133997e2f6c17a8cc081b317a408740d78a360f02066c0cd04a6098c44440cd93aa094445b409d815a142a042ce7b1b3239ca038c07104a6098c4464071917609444eb406d8a1e144c4fe81d312cd01862c886b7039a04e4038817f00c2390c2c18db500da021404e84e309a6143c61f895a813b138c61f8132810b30fc849406d8272018472184e30b0636d4269809d0272138c2c18db5105602140308e43039a3bac3f887fd0fc6203c41f806d0196079c291844704261ed430981631639021603081750272138c03881cd0b2e16542c8808501a2086406c80cd002e02440ae823d046a06fa042c0d70b0636d409c84e300c2390c10780850266134c287895a8267134c0e9850f10e1035e042820f00c204e42c18db51dd6160c6da8d531c8605d427185830b52035c1af84d107b61fac354862b1f9e39c43d640d79c8639c426984e30f6e143c09940858272018472184e30b0636d42698085013b42043ec81d32085021603081cd1e1601b609c84e30b0636d441587e3010a0184721883f101e207c3f88eeb02ea01b41af84d11ce20f6c834406d89a639b41ef883480c3164435b85831b6a07ac030822f1f32074c289896080c308bc0f5809d0272138c2c18db500e2073406b8f5d039a01c409c809d03d608bc06b85a702d2138c2c18db509a6164403082210e4a247c4c3897f1c4e01b44c580d313120fac23486790c9219a472f82cd07b20e041c4898d083a4142036c1cd00e204e406b85831b6a247c27189870b4e05a426983e51fc22612030c1cd00e204e404e81eb045e018406b85831b6a41e4271901f049609fc036897f1312404c43c406d8a2601b44f440d782d2138c0e98225129616441e180d301ae0b547fb862307b60fac30b905d07aa24844978edf1c4e0e244af40d78496035c43343c392ba169c7ef8469049a19f4498891d07863fd2117c1eb013a018409c84e30b0636d40e69031144220ac76b844f02d208bc4de8993051e110425e8a03019617b43318e5913c912f62c18db51326251c4de813909c620ac64781cd0b16034c71389fb097a17942768ebf113a09fc70e44ed8b16160c20d842b0ae609fc44e44bd8b16134c2c886170c92397c16683d90712282470e824b1dbd110607980f7113a282413f8dcc845f134c2c881d310da24dc4938ca903ce09341ed82d50c4e18a430886211d9a0d0c32f896a83d708bc0f58513106107ae117809d00c204e40f585831b6a1f9c3fa84410fa907ae11785831b6a3bac0308139039a3bb40f540d781ae06fa117c5831b6a3bac04e813909c6134c2c8903110561f8c40787fd0fe2288404285af02d6079c1268c9f054a0f6c31386290c22188476683430cbe20fa107c58b039a09d470e8138813b073483980618b221adc03885831b6a027409c80612062248c110861480c301c4030809d0272083c25e857d0a1e08ba25ec5831b6a04e42718a2110a620ac76b84bd09d915f61128614845f138c2c18db512523de44f8806d07de279a107c20f013a04e428784e30b0636d4269895b09c6416c0e9822f0e46389a107c09d00c204e427185831b6a40c4510885310563b5c10784bd0b0636d442984ed8a2a27ea25ec4d30b2221b413082d51fee18a41ed8621202d083e04e813909c63b5c2c18db510a640c451084d3041e41c480c420f83a621b4130896b1fee0f8c4a9409d8b221adc04e40d782da12f204ec09d0b0636d4269820f09da204440587f50fce1674227825701ad13b62c18db5013a083c09c84e309a616a42768827109a1fb43fc845504c2035a276c5831b6a02741078eeb039a04e4038817f09c613b41af82cb105a41d419b826120f513b62d490770ffd083e775903110a61f8c40790330ffa1fc416a854703ce188c30b8135041d085628786de83d741dc7f5409da12604e427181cd00e2160c6da8591191e02747758219019b07ac713409d901e214c13090310b4205ac16a862914421a044ca846702da09cc20d8c4e80c304e427185831b6a134c06280d301a201840668215013a08941108f79124625fc4c3898b0b3a113c0b4828f0a8e0da41f2851b1b2502762c18db50272034c0688061019a134c062821509c6160c6da84d320da13b404e8e6889db074c2878b1e845f074c49484ed12d90856818885320662a5c42085a1137a251c5018993051e151c0f385230d121acc3088619205e085206bc547045d03362c18db501a6034403080cd0272034406984e30b0636d4269906d01ae143c83040cda062214c40787fd107e1fc40b58f1c80c3034406981530286052c09c84e3039a01c42c18db50b16134c06682730afa05fc0dc82491fde123c03082ff0c1e187c1128f790b3a0884491898713160f9432c461f827201c42be861589ee2562307d0311442183a2bec1cd0b1601c4066827304960344069813909c6160c6da84d31dd6) (q (ReplayFast.packedGroup 6 0x144c5284a098b6a36da41cc09706420fd4228844f107228e44f4844f08a22a74504850f153d2826227845108aa36745304a018a262a724f4ca01153520e604b83f7064111b67938ab5161e0bbc1e38b0886431144229844f06be2a341908a8f0b7e3942190c45108a620e4518409788a2114c227835f012e0c84546846d146227a4547883986e220e24f4c45108a611546cd8a5886431154229844f08720c3c52d42c7892e0b1a04bc09706420c944f483f508a2113c578809910852816228844f153628e4500c3711085025e4f48097078e114422783f514720b9c17a8ac893e3289c51f850d1479025e4f48451089e0c944f883a115ee0fd45688097108527c6228844f13db0fd453c49e988aa113c21c843d061e294428a8a6a93a33ef42484995893a14b424849938b6613ea4c8ca630a1a29924c6c3af1775262e58983ad177525b61d383b1162112e6012895d0c860b12159c45508a2014c25c82b292b70c144ad843092d70b7c56983c715a1257622a845112b910c6228844f08610b1e1d082c71bde0e1e228845309fa0e1a4b4c0111c15257e2288453074213f44af868288631584218495f9bde0e1a182c45508a212d4182495d80a20c1a085c10b0865256e31d8670842711241094033806606024a9ce8501d10cce1fb8332878b409c75383c492a305ac72248f7853214ac2cc44a5894a124247ac8f70a1e23d24a5c53107ad24c674581f0925340e428a850f145924965f38be505d22f8a491c9230f06144c3cf49238a2a143c3c0492188d613ea280c5050a021662474c52d0b3214141ec46518ca218ca470c553049108b6777822c91bb149c292849091b734241d08cf09193054c1ad48b980d6367c184488b8a561ada413c5ab104d20ae2d8856c904f05a41b98468894711fc7498000866714a41eb402d805a0b2a0eac487095905c67d881d480ab128c2cc403d888a015422b8171007a0ccc4458f070b6a22e409580fb01fe209c18c882b00660cd245cc0df117205742c7856c9173046c2ba488b8556111441e8e7102e2214c261488984421fba354cf1f0d510cce02a844506ee0ccc00382cb066d0cce1bb803d088a05c423d85831b1e0c4c6bb835b00aa39bc09580f900360c447d480331c7d00f60b8844500aa0534095803d06ee02240468333057639ba01ec44500aa00f402c888890cf25444b4403d888a01540b888531ae600f413f82ab107a39c4261cd69072301b4849403d85560534222803d00aa35cc141839102e2111402a812b018220aa1c8c5b502e211144298e711b6e210418c403d898605c42228055029a04ac738859d10ce222c18c8f0f0aba09247378391007a3c4a445c44500aa22260b8814d02560304165844500aa0cd2433c17110a6210624284ac898705c42228055029a04ac0608d73107a2104139903b098620aa420cb23105520f62228055107a02fc0608867107a210406f83f502e2111402a84570b3a20fc0208871839613bc822484182e211144298841107a030405f80551f4a11e4783858301d635ec2ce80eb019e0f0c75e900490cf167471b48538b760fe423c48419ce23eec25684870d6920fe06080bf053638dc0ae80fb1cdd20f60b8844500aa20b678c80e290570b2c19a482986ee3bd2413c54f0ad920460ef86dc901f095c13089b48fff095c13087f48d53279c12689c48b3b0aec15b833489d70344071413182ce353a02ac7ff07f201ec03c8e7102e2115c1558131024202fc06f859d039a13ac4078711123201547e944eb89d61aa4416480f9ce201ec155851503b51aa671b8f3c8b3b11142ba40559c6e01522bdc2bb056e0cba0edc1db1022077c0ec890283b7076c4024131855601ec73887f105561ffc1fc807b088a39c40b8813110521aa42bd8827025a09dc407859d0b4a2852414c8290b5a16a45434829a0fa203a2bdc1711ce2111403d87ff07f20aac2cd8ddb06ee15ec1fa83db0d5204b41418e1f104e203c41f906f0b4a28044f688e10d6e2642413c5ad0b52213c0ec89168d5307340a6882d0d5216b42d489168d53144c4074131826205c4222824b025a03f40a6814b05561ffc1fc807b1ce2115c0e6882d0d523f5440746a9a0ae077c0e98055119104c63ff83f507f20f6c03d8e71104e2104433813110a6076e41981db0f8904c615587ff07ea0fe403d807500f239c435386a90cc218ac152813110e21f2c427883d0db63cf43fc8d81105620a2438c2ab0ffe0fd41fc807b00ea01e40ed86c50f8e1f347e98d810ff220ac3e148679f9a076c7eb485390a6076c3e387cd044a146c29d48538a26213a420c1df03b23f9a02acefd00a920fe03f82ab0ffe0fe403d807500f239c40e6882d0e021efc4738fd31b02020c41588dc905b072c79e48279ce201ec3ff83f90556203c2898826905705c422b8377011e3bf476548279ce2204646f900b13f11ffe2228e7102e211e42dd87fe901f23a48048a128fff3eec03a807907851ff61ef87808ff3146c1f38fe88fe31fc47fc88da8fe31fc47fc87c08fe3077c7fc88f28fdb121c6bf47eb902a28ac3f3c1df13b51f6626a904c842709fc2ba41358c4e188c3088617026a084a3dac27b1cf11ebe2538dd28f5b05d41fc86b38b761342066c0cd1f71196e20e865a8a6b008c7e240dd8a6a0372344c5591df119ce13b8e0c897b) (ReplayFast.packedGroup 6 0x236414d819f0916067400a81f706a50d6614d8b89062e2c5c57781b5053222f414b819f0916067400a81f7167a079c45f431797120a5c14c829b165e3d440d688bf117a0c5c76e8352862f0a6414d88bd052e22fc582831706a7079c59e4317852e0a6414d8b1916f60e94462431197822adc5c38ad900460c4424a86770c72175c18b804c86a3116c22e80e486433ac433b4317806e2c92188c45b08ba0bac0728b9685bb0e846aa42db884a3aea072c49f05bd02c621e8a60812f22d41b887b080630d7c04b803101623f7401880b108720b6c1af8097006202c418885bf0afe115423b8141082e039450c8a5306e2208a16dc35f012e00c405882db0b020c441658439000e11dc0a18e0707ad0b6e058803108aa114c16d82dd0b763ea452e42dd86be025c0588fdd00610b6e0588031012e1154229835f05b60c5c286832108ea134421d814505ba297a190c3170a1a02c4018845508a616d4236431788aa114c526831181623ea401842db816200c404b835f0b063f72072c0e507520e9c1cc8b85080a2df2072cb8107420ebc5d98405177502c604b8455089e02c450e80e505b60bb417c8ac885b72e4c1778ad282b30e240ac40e5893e03920acc52d20bd03962278455016228742298a5b012e0b8c00380e520be14a4534844f08aa287452882cb07da2ecc1d08b8081cb0b8c003809707020b2c072896b05ea2e02058c031012e1134227835f01620af41908389062228a42738351079e0b6c2058491062e0d646c7894f02b2166440d835303ae29021a9c44d089e1a842dc8a450a1a290a1a8c4e706aa0d6c18b815312961242188cab701ca025c1884321812e114c2278a330642114c2278a3300620c3c1a88453089e0d7c5184351893e3e4417240b180620c3c058432181ca0c465c082f515a5039617c82f3158902c6229844f016200c451e851514e102c6018809706be039405885910b160d4474783d481630d7c01880b102a60b72058c35f012e039401883d50b1202c416ec30f1b1d02c60a68353083100c604b845108a6113c1af803101622a3451c831105ba0f542c0884306e213ec54d43118162155216ec451089e114c0698a8c81cb0f4c1e881530b220d6a058c45108a60d7c05880e50f5a2a42072c45308a203944c880b181ca00c404b835f05ba02c4188883905b612b40ba8f1086231acc2948fd885bb0c4404b835f00620f540a184d10b7e1acc1e880e507160b72188c35f012e115422885810b2213440a283111b1e293a188c09700620d7c2c084d102860f4c15c85310a5214b4072832105b903961af80970b6a110c23a40b182ea1acc26885810b0616d41eb88c905b900c6018809708a20d7c05884750b760392058c031012e0d7c79d803108860c44226835f0b06161c2dd846f0b7e0b74058835b071e0e2e16d84ac8623025c228835f028a1acc26880e58b7e16d44f880e506e229ec550850d15450b7622a84511072293a072c82f108a14344234031812e11542288453089e0d7c5468a611472104c16e82db079e0c440a2815901120d4c047884312de0dc454d803107160cc401480e48717113c2288453151a0af4226801b071602b42488a7912da1a844c58331089601ec0e7890e80630b2c228844f08a62a3401880e486231154228844f14c20d7c2aa8d8f08a62a3420982db14720af404b8311092228142ac84ab15391566228844f14f2113428683ed153e2ab42d985008aab11442278a3908aa298427189e88827113c228845514c2114c54682bd012e0d7c209835b0b223b6a209c44f08a211545308453151a025c1af815312960f5c2c8852d06aa0c861888490812f11442278321012e114c54689d10a260fdc54e435786aa0d5c2c8815307b1025e5108321012e114c2278a3708260af42aa855914122a622acca21012e0d7c2ac843d144d156604b8a21064228dc209855509c6114c22783c7107628ca2aac453089e0d7c6c78355029a0f1c7258a98882728dc5108321012e0d7c51e8555057215645108097064228dc1af8413089e28fc21e8a44947f025c1af8a21064228dc209844f147e0dc421e884c947f025c51084e3064228dc1af8413089e10f45534a3d86be104c229844f087a2a6251bc51513a128c61aa84e3107720ec1b88a94944f0d541ab858b1d71104e20884130b163b12512c1051cb5288619089d1089e11542298a5b07ee144c5344a15887a1042509c451089e29e24e8c32108a2113c53c832108aa113c528835f012e2744509835505721562509c4e30642113c5148a8106e220c2504c38909cd27461908453089e29c2236cfa914bd0c8623683f5064210e422884531522110c4c8ca6f0a1a2a4a190c3f50642025c1af8ec707ea11542298a4d08aa114c52e850d1412297a41cc45508a226422acc3551b1e0f1c16d814d081610622aad03706a9102e2aa85590921025e22a8453081620e4187809713a229742278a5b1412297c2868a4c93a3114c227845514b611b61af87ac881720e4187809708aa284c20583f31412295428a8a6c8817284c41c830f062a025c22a844d089e29a429f8a5108da2abc2058bb507420e945c28f271625102e15d840a88db11542278839061e284c5348a51143a14fc18a82bb089a0ebc1cf83b108da2aac5be840b88160e244e84a139072113c22a830f07ea))) (q (ReplayFast.packedGroup 6 0x39dc031850508da104407787b50e9103be73d867b1bae17147808ea501dd1046282830d02c203cc2f38255082210847528de70bca375c30b867b1dbe119c39985a709561cd2208c2bb057a1ed43c98db50afe10422e2c24b054d11b618681611cee018c3a187310f6a1e642e2846d0bca185c35dc1e71e19141615b82bb0a091ac61b483730ee51a3e00b800d0b3a01f43478f9f0df11a3e3da850f0df518263728eff0de1181e15d82bd1eb503be3a080ef1da518162db8db48b8b171437a841f0a1e1bcc37c8ed3028237422e2c427085a1e34769850f028237443cb44e1831e06fa17ec0d307a50786294905c81e323dc29487250ea20f740658dc308c5019635884f30d9a0e8c3a681c1056e0aec41e875500ca0cd4031874b05fa1c0403d86e901e212ac27040f18d2e0aec15e855f01e2108451840f186d205a404184630cfe178c04f80f103c211fc303868e85fb069c12cc00d030103c615b82b91ab60bac6a4406580ca1ac4255844909c1019620d83a30e9a1b34358883d0eaa0da40b486e900ca36fc750859b0eb6289c233406588361b341958609012a1ac441e87550e961a5c366816907461d341b486e90e7219f431f841b06561824033806504b2069c27980830d82070415682b9057a12ac0f087590c0a169c17e8e2905a61d442e28eff01e21c9414880c70d751ce620d84630d2f0fa43a746098e96096436686b1107a1d540d383a30e9a0da42798083038212ac3ac85a71b0a078430486970e7211fc2af84e08e730adc15c8a1c84b31ba41d1874d0d9a1ac441e875506d205a40418017056e003415c82bb057a1c0403e80690e9612ac3ac85a71b0a119c33d8dd704b21ce451287531d4a06cc50ecc5d18ad20f62df8e648af70df42bd46b18d620adc15d883d066a110c50e483d8d621b3441e875703ba1c041d1874d0106018c03d8a150eb63c2c39c86e90e960e8c3a687570e9e3eec079828f08aa0ae415e8255017a043c2f286490b9e3904062875107e60f4a358c7570d9a0e8c3a6836b0eaa05a451086e914661ac43ad8e7b144f19ec6eb842d056e0aec15e8a2706611ac63ab85ab07461d341b582b705760cbc198841b087a018c3a9874f01ea02f43584a3387460dfa518cf5b0ea5289e031846d0e7228943a982691d4928863ab81dd0e0201ec15b82bb066a112450ec75b142b14543a7499182ea214a41ec161107a1ba24b5c2bb057a154450a43a389de0e8a326c2cf1cb20f8c32643a385720aec047835c867b26444b5833d13e60e8c50e84ab07f6282615b82bd141128762ba82bd0a3e248a504cd6307423512502c5750746262c3c68799140a1e14504850d0f2d282615e851e940b0adc15c82bd0706350c6ab82e7059e357c1bc877093e70af41f483ed07be1e5c28f878493e301ec2ce43a39316123c24682b709120aec1d1878d08461e6419a807b0db21c2c6f581d90ea90e8e4c582b7057610a420e8793066a01ec36b870903b237ac3a9433d932225ac15d82bd0dea0cf4214841d0df63d6c379433d93221bd44b586c306de05a41f482b905760af42318679074635845d68d5d1abe354419e86ed13d3138c1aa43a392d627a44c886f50d8605a41f4836f08c619fc2f18019001a0ae415e89f11aae0e8c0618c9893e30de437680830dea0dbc0b482b705760bac7be809e93d3264437a896b0d8605a41f4836f08c619e415b82b905760af46a28d431a6634e45c1833d06f21bb219ec6f5089e0ae415d82bd059e0cf43788eff07ee1b9437c84470b4e14742c485f308220ffc37949d18b12111a4c8c5bf1cc1262e07f8ed292df347c1758c0292db1b3438081cf0e2925ae37788cf8b3a233c3a786d300f624760ec8704919f3a2446748d986f20d52467c6d300f61dfc0ee87048aef023c2bb450586be0cba1c6c505071923260b68efc917f05b4820465187de0fa44fd422d8a8e08b21bac65106e90e4e2808392917b0fbc1128ff6908b09cc71d483b8206413a076c3f501d920e60b284211c55208e21681651bb91ef62c08dce8d7b101422546b38f66074c43946479e92191c23e461b84f230ca307c3730bcd183613489be8c070e6467745fd824a0cda2decdfb004a3ac22bec1b31b59156670084128327122c0c945559b4e32aa290c4e500c1147e069852907ee0f52268c08307c63904771882688ef05a430643c1880a0f0223ac1970ab609220c9c1930d6911be12b81e71dbe186c766404d806e01320f1c5fd0c0e078a236c0f304b60452226c5bd1c7110ee447889f110510661d78fc6882f17646c684138386062a1ebc27b05510f4674e8e58874b116c748438b84f63a1a1c4c5bf06fa13ea1acc617085a151c0798e7304b63c8478a86bd1e02147c2908602845703cc115428985120aa21a9c3691cf50c5e0ce805713e50b762be860e845312a424841f785ba34c20cfc06f052e0a6414d819f03ee2cbc7a8831715de2b7459e81bd16b208a448e820d16910c5e0fb8b2f17123d440c586010bbe3cd4031819f034e2b0c5588f3083ef07dc5778317012a2b0a18bc29b052e2c8c5b98b8903ee2bbc25a819f034e06e45ac8ab100d6178434b8d8a83ef06ec0cfc29717120c5c58b8aef06b20d4c0e9829b033e122c14c819d002a07dc59e81b50f7a079c3dd4353852a2e2418b8b1715de06d414c88cf052e) (q (ReplayFast.packedGroup 6 0xee15d8c170572305406b82b7001a2f5c05085f70d2200ec2798d35092a03de25a84cb00a7069c0c0403b857230545eb80a10bee17fc2fc803b02f20aec60b82bd183a0adc156800d1f762fd40c080f1124a02940fc85cb1802014c0dc8bdc81e300340c081a70576305c247801903e607d42958227043a37e40a18bdd1ba2063c6b740d7891e082c00c81f30572035c1758cdd19f6083465940d7856e0ae44928bf5041a2f5a064c5bb1cc5012624b8048818f16242bf8540814312640c3409f856e0af4649407f8956074c8298720808705a42d780a108d219fc2f1867d0d460e8c255804300fe414c3ba80c70106018c04f40c7856e0aec19a879f08923b0c37c407f808612ac1d181690b5e11a433f85e3019201fc04f80630b5e11a433e863f05720af406387750e6a38a477f8788818f117c15c82bd018e0444223905c80ff139403f81ca818f0adc15d83350836031c3c584491ffa1bc2064c4ab02d20ae415e87690e4e3bfc3b080c7844a200a021c4ab02d216bc234867d0d46010c3b49053018e1c9a021c4ab074605a42d784690cf2185c33e86a3008a010c078896b01ee031c2d782ad05720af439a87290d7e1cbc08880c908821cb2064c16908d219e4324867d0cba18fc167813b0ff2035c0648faf05f6136426d8497070a17c2088c519044a3fb207bc4e509560e8c2d7829d05720af482987750c9a1e2406983d9038e25ac3c88189031e1d1c07b854b0462092c70d84491d2903c625585af0f3e031c8298736818f123c00c8eb51c4a063c0fa40bb82d216bc05084690cfa1a8c05d84ab1d421e7c82987371d8236fa05dc1d30e4616cc05d406180c213ea05dc4fb09560182050c35f06de0da410a875c8103122425680679cba00160328d6f00ca1c543668081142a1d6c14986c1055a0adc15c82bb057a16cc0bb874f04d6106c224843d08861ba43a9875502c203d4228835301420cc41bc874d0e961ce433c867f0d0219242e785e306860d0406282d105a60b3c18183010ea2116c77f83d90e4a14642c4859101e2031c3ac85a70d1615241ff80bb00ce0014288848281770adc15e809f05d63142050c6cd142a1d6c006801704d611243a784f300c60cac03e8215034e1d343a58a150eb6110c3aa8353087a1d4c22884490dd203d40b0841b02ee019438a808105261b0415682b705721ce433c867b0c92173c6eb8343068204441698303014202ec0028615183509ae3a78a150eb605dc03287150d9a020414982b705720aec15e86070b3a15ec197875300c61d541af837908a205a420e874d0e9609ac34b86e908c603d48168679049619242e78e95068603141678dfe84d70194135435586f208521a9c35f06e60da43ab82150e9909ae03d896c84370eec200421585720aec4f441ad81a606b20bbc0650e2a0ae415d84d309ae13743ab88d90e9903be1be87ac810b0ae415d84e306f60d52032c06501de021472e81770c3605bc10a8deb1ba21c44287870e842b11240b7821503ba1e743bf8dd10a1a1e6a0bbc00d02ee1bec3da818082ef05cc6e8850f0df1021603280ef06b208541d1808501061ddc7cf850f0ee902160428e77042a106c0bb848f003207d410d87370a2a1caa10dc17301a21ef410d4177874609ac73b817701e61d247cf856684d70ae415e844f08a611543b8876f07ea0bf20bbce7702c20e8c0bb86851f3e141406280cb04d63e7c1e9850f0f2e0d4c3ba45678a1e1d1a282c2910b9e04fc2f286130c3a14143a482691be21cf2282c6bb0f3e08847f84177852239dc0b083a30bda0314065817687a73e7c06580c5035a143c3c441ad85720af41fa83d282ef09ac0d682b9057a0aac6da81770f0909ae15c82bd0f1605dc6da41ad85720af472e8db50d6216041ec85e70e7d021610a81610746123c246848905720af404287030e221154041830d0dfa0a44155870b06d239ec33c81150b9e03140658db50e0e05de2c083d8822b0aec15e80f501e61c2451286fe810b397410a8109002e003403e841b07460774034810905760af43b9879d0a0a09ac08a878f144a05dc3a287950a8e208c0d68084822b058407a81151bae19ec7ce82ab0f29141615b82bb06be0cc21acc60500c90a263988eff0f09096628c85f2842b085412c41778b8605dc1444215842a1b646f6827b0dbe14543694215842a1b0c1ac86db0a0a159c3da86de8acf17042b38e770bce1b2a2b3c35f1b7d14161ac86db0b82005c24685050346380c0a28dce8a0b0d6436d85c10a0a19ec71c82150d860e8c36882710dbe39ec1b086ce8a0b085436186c504ca0af415d8a250dae03d420d8dd70d3a3e6c28286df0b4215140da85668a0b09c473c435986b23e7c36e43638d923bfc36a435986c61b2c14785ab08360854361816507461b441b384670cf61a746eb86810cf2135422a81c1055a0c3436483590a3a1b7c345843d0a961b5a1b1c2150d8639dc36282bd0576289436b80f504ca38b4369421586c6085436e44118b4e11841f786ce842b37ac10a436382de3742077c06501de39747dd83a306c605dc42943638da61b6c36886cf06c61b641bf841108561074361898b0dad104615b82bd1a7a0e846af40ef80ca1044077446d88da1e5c2d5879a88db16942d38794882305bc6f58dd1124503be032859d002e003403e868f0556) (ReplayFast.packedGroup 6 0x3bfc3728e2300ca1b8c26e85f30cf211841b086ea813f107402180c902ca035c10d408580860ae415d82bd08da02143bf87950f1e196c20e87871dfe1ccc04f84d302260194002871f0b6e13743b9835d0db605141eb8deb0e1a099437b41138192088c6e4824f04a21c3410986f6813f0ae415e865b0f0e3bfc399851d0a96113c20e828f0be619e435681690db5021623680850ef61e34064809f0de605942158e2101af19ec6eb8ebe813f035c0ef86d6810b021402185130ef9021623680850a961144147804305720aec15e86d30cb6107436a81770a3a027c2f9867908220d7c1b383570da1027e26a84d70da20e8c36340858a9611441478043019205a41b988270cf2027c28d86a50109027e06488270cf2114402182b9057a144c3bc8eff0e561474042c5f309aa135c0fb876c80ff31541d08c608087010c3cd807f1022019203fc72100861e6c0eb86dc80871e04021896b0a2a1e7a021c2b7057601fc19783550eea027c032872109ba0a4c3c880430f3e151404287970b4201fc3c0841d0192282422782b9057a0d7c230844704b219e204fc09f0e1e076436e409f810a1e5c3c08791083a0324719867b1bae010c3cf807f056e0aec19a806300f61be41318ea4808701fc04287970f021e4420e80c9091e123415b84890576157c197835f0dba05a4231867d0d4600ec72e800503b2010a03fc791035a112404f4043a0aa1b7404287970b5e032415c82bd07f63bfc39a804300fd027e37c80f5010a1e5c0b28781083a0d543ba80c905f6027c05e81130bca375c334867b1c42118c2bc82db0c5a0cec16041138b660ae415e8113049627442b742fb8032003406141ad835a1e7a169c16d025106b628a8780810b3eec2bd844308721e440d680850f110b0615b82b907423232042cfbb1ce21be43c0879f085e0df40428775056e0ae415e83831c1219b432b82c105a61da416783b31a5d0b4e15c82bb057a326c64e833b192d0b067dd837d010a1dd43c080c905720af405c83b50ed20b3c6a682f518250ab60b9838a8513032400282251a9d09ae0ec800484cb03240348ffd04ca073c0328e470e3908f611e81cf0e2d08f60ec80648437169c7d5420b84c2089416a41e185720af428d851d051105de15c82bd06c5050e15c82bd0a3614743044111807603261ed81110191035e6f58004819307841ed80d7028603243be817704d5050e0a1826a83c30ab413541878b6e0f5a0bbc3df0ec9050e0a1876907c21d7a0a1c3e70ff904fe11e86f482771bd473e874281ef0ea430140d781ae0f6c07b813f022204ea09fc3dd07ca1e0209dc77907d61e2207bc0d708be0f6c0f082ad02ed035e16080f70436050c0c3841b088610e43c1877b0ebe151407a83e70f021eb422680d706fa0ddc002813f0da61dfc3b6828d02c616b409d40f78286061c24780191f82110c10580f703e5086e10d81868287061c10d818707c20f7c3b4810905a6061c1ef84430ed6035c0a142d380320adc15e8fc11941061e1ed8111030d0b063be89f30ec90ab61f183dd0ebd035e125826301ad08560ef81d700ca00147cf872084170ab41ef83e708361e043c18445087238d43d6821504161cac1be837701ea151414880cb0da61dfc3b681610b3e04ee04184d502750ab62298443088a10e43b5875f042a082c70483e101ea19bc3b48e350f5a1c9c1bb829101961b3c3ae8161010617b2135c26b0f0a061e3bc876107da1e243d6837d0f0e1b540ef81d7030d09ae3bc83e90ec108c622486f48437111410ac6ef07be1baa105c77b07be1d8a0c3c0650e35050e00c82b7001a050c0c380c3190107de1d18718830f006400682bd02860e5c0618c8682ef1de44f9876082870adc15e839b0756344a09fc2b9057a0ef41df8d1a8277114409f85ef0d1619ac10d411185720af417e40f787b60ae415e8eff01a21de407381750efa0f8c3af40f19f3e001201dc00d00a60adc15d803b1a6e03c415c84891a8e12d425684f3057a350469882ad196205e424c84fd092636ba078c2b70076303415d8d37001a33c465880f11a2a06046fb81a70372314c6a38cc7003e025420b806a807700ec006818101ee044409d82a7000a41fc7268261049a1dac74d873a827700ec367411180761b3c07b8c0100460aec691800d0302069c01d809b012a349462581bb1a56330c24a84b50cee1ae4317807b065618ec3758d29084e0c2a07bc00d0302069c07b803b057637dc0dc81110286025462f8c3518c612d424a813b0ced050e60b8bc717ba308425a8025092a0b1409dc62f0c6636343488f3908f9044601d8111178e2f7461080251e5a12547574111804600e402585d30bba40f46318f2d199503de01d800d05720aec60a8d4b004603dc68e81811bee069c62d8d59012a014424a832081ef0ae460a8023007635640068181034e0ae415d8d4b096a158c35c403b856e0ae415d82bd00760bac0118d4b022213cc69a80f71a3a06cc0fb8f5e81ef0ae415b8d3500760bac15c80f71965044601d82eb05720adc7dd8cfb01e234746598d3501ef0ae4011800d0302069c6fb81b918b6332404a855881e3092c14f80d7889a001201dc0d705720adc15d8c15182e00ec1608025178e2fd45eb80a10bee17fc34880f71f7603c46fb892503f2300207bc2b9056e003427980f71a69))))) (q (q (q (ReplayFast.packedGroup 6 0x106c0a4815108b204bc03d835906ae099c1548369920e107c47f42a988521074488426782a2106c0a4812f025a0d641b48357070a099c214841d0b0a052422c825d0552282a133c15108360524097812d06b20da41ab83850b0a099c20f825d055227f2133c45904ce29fa1c2cf6308b22d9c5b18329063e2d745af8b6f073a0ff47ba435786d2054420d8149025e01ec22b8459070a0e0c1c58b6306520c7c5ae835716bd0e0e22b845b08b2242c487838312010e2e1ac838504ce0d9a1c2c36906b2106c0a48151025a3d8c097807b08ae2d9c5d4838b06520c7c5bf8ba50aca0ebc542436986b2106c0a48151025a3d8c097807b08ae0d8c1b48b6707160e14480826715090e2e22b8459121e099c54f438588ae11742118a6b203a21321b4c35906c6115c22d845908ba0da45308f8314b50da61ac836308ae0da4418836514510da61b1836708ae116422e842310490d9e22b845b08b22a6454f838315090d8e22e8363083a107c52b8369106d0d8e22c845d06c20da45dc4361905e10a44234359883616342c2857286af0ff41ce8a78826b148c10f81e7026a0a921aac5511ffd0d4e294854083c7109c0f143438b7e366a021c04307110d060ab815b008100fe01f8fb2867b05b470b81288677023400d41e381ea37a4312869a835706ac0f1818a8667127c020801a80ab128402a4005800a3b520c9c005032508a60028228865f00142054303800a2652180c0051d310bf600287ae85f7001446e42ed800a20fa06ac00501a90b6e00283c28583001427342bd800a39ba15dc0050bf50ae60028e26856f001435a42ad800a378a151c0051ba50a860028d80852700146c1401b800a006a147c00509210a2612b8ede84e340ac803426b8ac211fa132cd950509019e0b2806684b309d473f4159890e0562127c5af1d0508f624b8418806300c4586423180622dda111c0311599086e0188bae842b00c459f41f780622bd20f0c031176106b60188b9a82ef00c45d3414380622eaa09fc0051c6d04ee0b28e2a822b0894831411385223b9a088c41f0805041e126889e81e316a482940c9892a132205dc03116c10216069833280cb238414040438956148200cc245048213047c740179832006400b82f305d2304201dc0050aae156c2524019802e301c1768c08802f0bc417c82f71a59004e212842f08562a7a006c16502c605844054005800a032401d8017001a0fe4009836d00850036006801700320212021c3710db1006603282b701760bac676400d819200ec00283f9002613cc1bf83a31ad60032009c00501e20a7402180130222006400282bd0e661b6c28f83f90f0e1e5432681071add004e0098004810b019415b82b917d602145f6410787461dca05dc065056e0ae467482f519ed02161738bf08033001425580051c6a0ae415e8eff091e006415d8767010a198c51281f4810b019415b82b9057a33e467782eb17e50206195812880fb05d4221885280cf10ac75f4065800a03c4032800501920fe401d406580fa0e8c15182a1002e001429c82bd0086299c03282150ee6147c445806680cb0e8c00b8a67000a032415e86d10db21b6c28f888b204e1b5403286c880fb00142558d6a80cf0324399879507a21e1a032cea71cb1010e2558004802f001429c86cf042a004e2558766801b03c4002c01301920ae415e8065000a00ec1fd8eff1246003422489f1010a1bfa002c005047a1b3a002c1a70212004c491800d0086032415b82bb08920cbc1af8017067a09dc13e8743000a089481440178026248c00b848d06fe0e8c04080ba80cb01943618923002600343738067020e032415c82bd00fa111c01d410784e209aa03ec581124600347ac86e680cf004c0648923001a1b9c2a982b9057a00ec370844704ea16042b740658026032403283fb007501967dd806505720af406983d90b1216442c083b709f6106c1af810700ce004c491848f091a12242b7824b02261c14385811500f9044e02180130192044c7fb81d9044605da089c1d90db1041e49182ad000a38740098923001a010c06482751ffa1d0a032c2b9057a034c1ec85890b0215b449140139246019400940d780f6138205dc00d0e8a1c4c0eb86ca813f125404d86ae810b123c00c81f30ce502060d08e9680fb010c1258e2c801b248c4b5800c80cb0df47dd400d9f7600341be8013856e0aec221832e801b010c0648085001a1e342d3801300761c2436b816900fa0d7c234867d0d460194040407d8f1a157c03e8081855a001203ec0c901761b5a032c0430f1a169c06482b9057a0fec77f90530e5d004e36b81d900ca073c38e400d810a089c00c8013002e0d540068065000a024414a8deb0222041c1fd81730ca90036040800d0db2089c02180c9056e0ae415d82bd02ce01f419a823104a200ec1fd8eff21321cc203ec6d902ce0a743b2877d00860784195807d140a092c144407d8db2059c021829d03c204fc144400d808602040f0854b08a216cc113828f056e0aec197833108361124031800d0b5204ec2f28e530be5003615d82b7065e11241988017001a0014156807c8103027c06b80c900861bbc2108ffd0101035e22488cf0da609f413f891d0009027e15c82bd013e11240888e1f088d027e20e80430cb6169c1aa854b08a20a3c06482b9057a027c0a186ed0de2) (q (ReplayFast.packedGroup 6 0xa3a143c4a70b120bf40ae8286849309242ab8410897f22741108878894b2f1c2788c5a894316442c185408923155c2ad8228883310645fc4457893e252a0aec29702b6057422b448f898a0c0a179c48d17d60bcc5f8448d85ee0be4676448999e2341417a8bf4836b102c0da848399ea2fe41758cfe88ff02bc1db40878aba021a18ac331066e0c54225447985ae382a237c50f141d11b64f384618a1e27920eec5b3051506760ce80090301074680181dd03a21f9222ec01305c9024600a809088b70604003800b1ee60b8a1e9c56907a511661d9812888af155c14743a5874a14c414743bb8776283a222c48b034511062118a06885f143c5214427906e143c41a441f883a10a4505436186c2107420f8836884322b454188fb1515105e72b82490823156c14743fd82e60ad21f3c5b106a90f862028f6c87af309c1d08c2a87a715ac0ad43cf8d7a0cc217dc3b1076633ca177c3af18f90b9e299852f051d099e25f815a83630e9470c41a982b609241338536830b315c62e8bc880970bec0258bfd05ce2fea025c2ef05ea343a00ec1a70066109400e81a903023a1400380090016068424284c1036210441f3804b05d6108420b8e0705ca0d3406e8e1707f9012e00e83cf1d3e412200ec425034e00cc0e081b10822060474283e71da20f84003801d1c0e00dc20b82eb030a17e42ea8dbb00960f5c61241b3930a08844f241b1884a069c0d981b107a63a141008c2c884b069c60f442187ce3aa417a8ab70821106667a82f51a0d105e69081b5188d104668b81b51889103e5f48cdf05d63382205cbc318760bac61e440399c62fa417a8cde88032f6465c82f5196d0ffe06f80e102ad027e01b809e87fb3f0c0d08245091607ca1f3cc05036a2f121eec3dd18910f8661781b5195d0f7604c809517fd0f5e0da809518090f4e1e981b30362310a1e9cc39036a339a1e8c5b10add0f3e0d383ce86eb12541ba8676879f0a9c3f843c382da19520f6c1ed051d0bee68c8bff05d634420bcc2fb02f10efe77b8246877b0cbc1d543bb8442263a1dcc5810b2213ea1dbc26703e50ed620783ab897e0c6201dc2970076056a081c10300350e8e080801a873b30041758d1c87370db41274397828a399a1cac29901a2055a0acc2df02b23db21c9ce1906610e2e1e784070812056c0098fb6870716d4221847886cf05d4069902086c704fc0e442d5892e38f20b7c52920cd04e610f82d4825304e41cf83af192100fe0b780fd04de04a2009c013007d0156009805486b3004c498435780260e4a1a8c01311910d0600984cc862f004c18b41eb802607aa188c01311d10bb600982ec85af004c28042b580263efa156c0131f79099e0098e8a843b004c77e418380263a320bdc0130d4105e600982ac82bb004c6e240a78026029a0adc0130b31055e009815c82a30bec2a040a5802600fc17140a384c62542029c3e314e9008607a88388027029402985950b1a056c0ab858508b605442c98459166e37845a882b509fa004c5a3820716023a1455f81a7043a2c6c0e58edd02f2091c7b781bb169a2d5c2b78ae9092612d42b180950d0e1fcc0c187e48027014c0528b370b2a056c00981b90466060400481cb0339004e0298abf014a2cdc0098b010042116422d8de116a2028c6fb8ae9056a2cb45ab8b1b0293013c0bd803704cd02960fe81ff00a60524580817d00a63d8c5a882b5014a3a1455f8df703722d5c58d8ae9165a00dc00f804f04cf3ab42094149968e014e2ca815b02ae16140a48593043a0d5c16b8dcf039607ec10183411bee004c57280531575004e00990150621014e22b845d012a3bac255826706a23c9c533886700a62e3a1a0c02f0b26055c10e858d02a22cec0558edd048e065400d835106810b5e0ab82d686af055c0a48e8501c50b5e0a480e284fb0e5418c405380a62de41758ace84f30ee416b405385ce0bbc56340138026106c2c685850ad9004e029801304f23dc2009c45708b2004c13e841d084622da13ec45908ae004c4598429116109e6029845708b209e445388a884f3115c22c842d084e29e2133c45708ba04be255837e80a7106c0a8814904ce04ac03c8053025d099e0978135834e3a12097c12f026a0d5c2118267083616342c2845702920544095807b0ada2452097c267025e115c2c98f6304f209fc13e838311ca2d4410f86b711a509e67b1812f026a0d5c211826708ae24541b3827916a2115c5088593043e1adc4d8435784ce04d4097845708b2243c13f845908ae145454f4267826a04bc22c8429083a0d5c1338359122209e4505435984fe09f4471435788b61164549827f1211099e09a83dd083a04bc125826704fe116422e88f906ae34fc477435788b2164c10f86b711a1099e09a83dd083a10a4097824b08b20d8c7fb836104ce087c4d5426788b216542c98eb703a625c209ac12f0836115c22d814908b204d453c88ff14de3b8413c827f138e27d453f816b1e3a267c2c986b6826b04bc125841b08ae116c0a4859304ce0d5c1ac890714ee3b8413c89cf13fa152c0b585af026a1adc4d34385895605c21acc12f02b609fc13e88df0f8a077c0e989031b2e23121abc90104fe2a12133c12f0836115c22d8149083e24045388ee104f227244fb826708de268422b850f11162a0a133c4570b26087c35b89a0825f) (ReplayFast.packedGroup 6 0x6341798489077206fc27d85bf045f08bc59182e6845f161c6b880fd1b8202942234227819a0314290899302fe00ac25383b91dee13ec2df8337018602ac18a42019352087c501418da146207a066c521018a05fc2b2802b094e03a470b839715c203341cb80e907b62b8470b89931cba06340d98eeb040206e414283b909f609242cd85bf1b8204cc11382cd088d089e1b781690c8202541028c2884033bac4c98099053e01c425f8ef702020efc1228161032a0edc150801b0b3616fc02084dd059a0dbc3208095040230a20c6c1a709e6256417d822f080606e414284190802089c12484b71b820b74299818d0a6e2faa117c7ab0fd22004117881e814b004c0ab80a50112006a129c01302ae015c00d41338776087c11289ae818b00ac72e89531d0a0f6c1cb8d97003a148403085650aba25643df87cd0f762b841cb8e170a3a03c408a86a70f4219840b68e13078603141ad87c71fd21f0a066c3c3013f39c41fd409987ba026404d8bc480c30074461402b983e01ec0668e5d00c2307c2b281b30376368477581bd094e148427d89930b7e00ac76e8071013e04cc6568cd70386083448f8225124d00ae77b81bd0056040406140cd9cba018460f8565036606ec6d08eeb037a069c2798e1700ee0efc29084fb132616fc04f80cd00e30a7c21d807104d23de2066cd27026613846428d11096e009c7a3409f81360dbc06684cd0266070c5ea40618056397460f81bd03763bdc04f80610b6616fc12984010ad601ec77b8e5d04a6027c17d84dd1b0e15241b78d030742132a2b5cda11cba385c03b83bf05f61374447836f100e3daa2b3c2a10081027e201809e8acb0ee435b435b9c2e0e5c1ad455d9cba235a03bc07700e6156e1508e128a0b060c282425b866e096c198407980f201d415045599b4a3102064c3af0ac20322030cda100c1155e17e8db88263276c40a81311459152e26c854597ea15146784527964606fa288c5270a210206040812c81b70cbc1de88c6811b036c04640c981921a0a2a4cced01362faa251c4f3094515161758cfa811b023483541ed834e13cc6788d0d037632ec2aa81ed0a570c7c6804253813e1aa477d82528997069c279807b04a61064201840109ba12dc17d836f19da14ac5f842fb8f6e21943d4425384a6027a177c2fb05de31c2251c01d17ea34346208ce5012a132c251831d1a15134e299854517d6329c2698cb68a8b37ec29b8633096e1a441358cbc8a672f0c61d8c31004614ca0d5c4f317ea34346208095037206aa269c09509a514de0128f468a6712dc7a345318aa60a0222bc1fd040e31a211ccb23047238620d8cb27036103266d480c881ef03dc46d43d588ae0a3c18183d48a5b065c147409f99c632945f48cdf013e339a295c0231e8d13a6682809b0369136627484d917d50e761ce8d1489cb1394002425b861e112a038c07104b50126241804886b7146c1ad4145828a377a28dc49f08b9144629482e48a0b3a0414742e79e4e0cc210cc2e7043114060118027179513f663884f183fe333a024cbf919fe33d401c804889d30bdc1748bec89772fdc2b08bf888b3095413489d684b711644de825b142d094e25d89e704d22242128c25104a63d144fe44bb84c2097c45242639372095c508425184a6098c12889ce88b301c444e40b3815e02ca094c459076204a2133c4bb04cd0e3e202838e872712141c944a38aca043425142c18b22162c28582c087c30cc41f0833684a7221c4578253112511fe17380d4861711f42e6830a82b3121c0ac403b8b7200ea176c16d05d905560aa847e89cf06ec66243cf88a636aa190c023064107b624a8646826f007409b4101820207b218ac3cf0a160c54147439389160e4a270cd110766321226ec4dd04c209a444c44dd916e097c508446f88de28420d9c1b3043e266226dc4db09ba26bc10f8a0e89bb137410f8881134a26742f5898289bb27bc25f89bd0bd627ea26dc225044225fc25f898f130e17ac4c444d985e233a226bccf319fa0bac5fb41ab8aaa06ac65d44cb899636f468643d585ae0f52123c1b91f6907b60f68246816702cc0ab44cb99e231046868d01092a00942658e9300d5132626488a289a7070c0d544cd92ee143c4ba442f885e2912260c65113ca0fac4ed41ed832e07b41224411820e18320e6c48b098207340ad42b985721042264c50f1149123e52588a30bce270a22cc4591c5e04a2029c45f097a0fa41f78052884b0bf40ad4421893e037416f43a5874a056a1bac563081d0c662c4848e80cb019414542bb846e06a2143c423121d09c621089fa847314b40ae420f85ea0dd2073c2a10036029c07341cd893a14da0dac2f5207904d60fd820518d9016e02d8238803b10940e681b5026a00740d38e8512a6074476883970a7a0fe42c584e90576071455b837f0662017c18c8c37066e08cc30c41dd86620cdc21c8f6c839b069c0e681b503a33a141cb81ca836b069c09a8fcb1f3e04d40d38fcb1b6a16dc0e8850f04e104d609a84ab036a0e5c0d381cd039506d621281a7095607347428e1701d206d40b6812b039e16fc49041cf82da083a0dac1a7095607341c481a70066069c74284ab01d20fec0d3801d1d0a2b8425581cd1cba109407481dd050e056c82483cb01ba06d46e58eeb03b2073c81241dd803a069c0ee4411898a))) (q (ReplayFast.packedGroup 6 0x4f64928cdb05d6337209cc3af12dd04ce7f98f16811721c4045808f05c104c615b8e570221047e2b3801a822304fc0e240eb81d620c2083c4591176095c44640f782ca11a2075c84d0846210a048cd65056a0244061402b8a12025401540dd827a0bea001c003064101fe607809500fd036e6fa82b70fda071204ec1c7056e07142c8858b027e02ac04e40d385ee0bc466c40cd852a0a5c064c43b111e1042044c089067502ce1268884814b047c08e8156813f3b746be85071df501de2a8838c80e70b5c7074071901e27f412689ce80db09344e9406184c6098412689d480a71104508404980ee0cf2005c4ab001501160228225043e2692015c02b07ad01164c4822113f500ae1d9861e801701c4738805300e2002c0158e5d09ee13e404f80bf0182037c27283fb01ba01ec02281bf0496046c092827304fe129c02481331dd606cc1af833505fe01840cf807300da0ebc57c809515a901ce3448415051d018617f8eeb036605b40528311051e1a2403685150a2601840e9897c80db01b445e8221131101b654589fb14fa04444e6404980e2027c005802b00a60fec03d8045037e09fc25381250236037c06080bf02da069c27b84f909e624a403680a50622012426b828f075e0e7c344835719dd01b60cf8ab116562d545a984b70191011600581b90056002c038809f00a60fec03d80dd018202fc27280df034e397427b84f906be129c11c8335023a02cc0c081b30266106c775816907b6118c342862b047205b4224804504062b0404a8aea808b3bac32a825300ae0694257820309e60114036807300c3145450b404580c2011409840b380a600ac038809f07f6030405f84e509f213dc25382390165031604a88b88167014c0158071013e0fec06e84f909ee002c03d84a7023a060476e80df018202fc0b68109034e39742798449016603141e380a5033e2ac45aa8b4f09da2d2a062c4f3081e120c205857d0d2a07f42ef8bdf012a0002059c6a9020e063204fc1cf00e101ce0e98139124d014e0388e7100e2002c07480c102da03ac1508073005613dc0a384f91baa02fc23c8d7902aa37cc28d81a71cba13cc04f81bf024a02cc0d98eeb0266014c252809503f62f9a059c0f70091027e0dc809f036604cc02982030739027e0c184a280e3002c0bf80b300e23e4c712404989a63f6c0244071805613dc1c480b3001600ac0bf8e5d019a01c46c3809f07f6361c25384f702f5027e0df83fb01be13dc1bc831f013e0c641ec4071805639740ae80cd1b4202cc05c800b094e13dc27c81471be6057c038824b01a603140d9837909b5031615d824880e306cc25384f709f2060406d80c5073a089c03840db837e13dc06d415f826606cc27c835f030a0f8c1f7820101a7129c27b84f901a6057a0c2ceeb0172129c0df8063044e04cc1f7886d097e137c50b415d82ba0fec066800b005606140f681ab037d06160ae802b018a060e26c84bc82bb0334059802b001605fc2538e5d09ee05746c3817b818602a40558417050a0bf40bd831d1b7105ee25382b90632142a0afc3d5091635f4124828505fa05ec262831d1c3d0576059800b005605fc27b81bf02ba07b46c38379063e027c18c844682bb06fc27b83db01b706147a58dfc819b03341fd802b019a002c0dc80b302fe129c27b84f9028e37cc0a281cd0302365c7c281a4819b00ac00581b9037602cc0bf84a709ee13e46c380c3002a02a406680db036208e476883bc81b70de419a80db201d04c65e285371809041e5f480951871033625384f9044d02ce07480cd0056041c1cb8d9701d2129c0058e5d09ee13e4059828505fa36e423581070056397427c84f70016129c1cb8d9701660a1417e80e915c2056c6dc81b907f60c7418c40b38372092c07483db15c20e5c70b8e5d06be09d40ae8249046e146428183b71b8206a415c80b307ea057c0988eeb02660c74094806d115a269476189fa82630b7413881312002353c237410781d203340158e5d09f213dc57084a7044e002c70b818103060d64083822700e20d640fac20503f631aa0c2c31f0631041e63786a9111e120c1ba8107137d060e01584f909ee002c2538e170302060c71280dd0d6e14bc0fa80111e51060e0748ffb01c605d427c84f71c2e06045708e5d06b2060c0d984f909ee089c06283cb078e056c197844b025209441bc820509b5060e07484f909ee385c0c08e5d09f2031411383c705ba09446374181830614b4282409f9aca381a005ce850016385c57083970786027c074400b9d0a03a40058e5d003a235c066c0dd09d605d41fd4045812a011417581851ebe3162030cbfb012a3112005c02b06fa00ac74283971b2e06040058007094e307c4a98e5d09ee13e4030801d019a0a2c14082a302ba00ac57084f709f213cc1bc8e070816120c1fd80dd074a0f241db84af05ba14dc27e40cd894e13e4113801d1cba13dc1bc80cc844f0a8c2b740cd844e0334241837511d5089e5738abd16aa2d1404a85630f9d033616f8e070796003c06d815a818b0de4072402b894e00ac062856502fe14840668227017e139413485fd1cba06cc05f816d077206fc27d85870b7e0a7c06f822e853f37cc00b8dd50a3509a60668227005617f40158959018a14844c980cd044e05fc05f84e502da1594253818d05e6122406f899312b2) (q (ReplayFast.packedGroup 6 0x253432787db12ca0dbc49f88bd127e138c4c9806483870bc44b1837b0672070a178c2e7055624fa173c1df0fb50196130896680ab019402a407380ca01ca052c06501490246032809085cb019423c42d780ca146a133c06504cd039e03280e685a701941e942b980ca117215ac06507fd0ab603283c2855301941c5417980ca05e2009c06500250a7e03283408537019416b429980ca0ad214bc0650ca9056e032815a82af01940ab425584aa013214ac0091f090a4e14f882a8223002408842919d6a064406a4111802a0442143c1b90095028e21680a284fb01942d9842484df0194156426996460c7c0df4257863a0d72127c1b71b1507a61ce81e905e20ba45fd41e99a1e0bdc5fe404d809a2adc640404d979a0afc02682eb05ee0bd46418c89190a127c00584ad044e11340668ed101160fcc1bf404d9916125433b86390bae008c0268c66833f00dc81e419784e21f243e54131831e04c2076c04306be093c0e081e904ae03b40cb837106ca067a0cbc35f04ae03b41278a2b032e09a212bc1e9049e09bc768825684df07a41b887e684af294c1b28a2a849f07a4127894d03ae28aa127c35f1c9e0dc41af87ad04832a1c106c50f151107a61af8e4f06be1eb421341c3907a0d0c4ab419f92c6294c0cbc08b105105260cb819508fd01be0c78241029a0b92032cf2500ca05240cf81c31e822d140378b388387067c58182051689067e14b829b052a002c0cf82130266095c1308d67030624aa0cfc58f052e161c14a856f019101960328ae082930a6c14a800b1f9501be037829905360a54106800b0fdd01960328f41033e0abc037829905360a5474281b900161fbc0f4824f0292083410f8b291572070c04a87d4829301bc59a8b2b02922af20f4c06f1ea62b8a0a4c1e90291093e0378f4f1685062e0eb818a8493174c2ee800084770a4428e8f7a843b0f9423241eb843e079c10441cf853a05520cdc5b5033506060b5818080a7107c02941c9888615d20cdc5510c9505560cd81551b66144c4ed419b82aa36cc0cd85131029066e0e98513129905562558866829f087c3f4414193c20dcc4f1412f863a15da095cab70015048e149825080533a140de82a7005101e68068a80805306ec091807900520272091c0290596002a03cc079005201ec7c940f19136051c3d4407980f206f40b885750a2a04ca03cc32d024606ec0de80291aca073c19580791aea02041018f4d09ea33d2040ccdf03f6335203cc0791c6a1eb43f78d751092219c1b682f506de1fec7a681e717c101e60b885131ad1019603c808100ca163c14d829504920336099809f8a2a05c2040c06501020334091858f0b0e053c192809e819b02b4797409f8ade403a040c0631e4e2b7403c858f052e161c14c829b052a01942b88fcb0fde2124099809f085a020403d80cd049e1e9a04fcb4103fa2daa040c29705360a5421680811ace15845b640818572051a032c06315ba06f403240798b2e161c27d83290015019658b814f052a0484032405785520a1c48a403f852e05040a680fd02a9006601f801901d100fe02b80191af200fc139895280af05b400c80c105b606544a9403f81fa027c120403b81163bd200cc16d0032015c10e8079007e211429e808101e200ec7e540f180ae05b410e801900f2211409b408187ee006414b80fd00ae05b410e8079108a0b4c29e8f19087e07ac040819b047608cc2858228810304dc0e44057872e006604080fd052e02fc06083ff0112006421f812300ae020407884911df5015e7b682e68033020406080fd052e0ffc05f813f01e205b46278ee10032222c04f8d7d0916015a078c121024a3c9c19b408181fa0a5c09780f1025e0de40b680fd010209bc09582731f9504ae09783f902560fdc13e412f87f204ba095c0fd052e05b418d831f063a04ac05f80c107fe0224176c00b06fd03c605f80c101e10b9672a824285ab22246b442bb87660b5215cc07b0a4e0cd2113c5b10952089a07cc14d01f20cca02dcfa300b50a7e2a7854d0451016e02d812a83430ddc7b641858cb20b22078c08907fd03be42d80f110ba061442f81a101de21820d0c51310b503c622f81a101e20fa442c424f83ce2ce2078c18510be397442b824f0cfa1a8c2d784ab10c2397442b80f110aa1adc28c82250a75061627981850c0a0a7a151c62f05910a7e431829f0a1e218214fcf9f0f42077c42b41a1834221720d1c3770f59068642c836f0f41029e0f781f1002a111202bc0df018202fc0b681a1001e015c17680a68343068c0d0813f06a109f6045857684e323cc3e0837311e109a650c836b1029099645087ab03be2242131cdd91dd1091e123828a849316d42b7405580aa0b92059c24904be02ca11cc55307a1040e25b8238814f037c05383ff02060c5a129c56d0a6215d209dc42b0275094618183d884933d9c448423989262bfa05acf29002d017605a805d081a09f211bcf0f04c908be3e6801d1d9e245a100c01d1fc507d62898aa883db113c229845514b5073e1208f57074507366018095189901d603a8ef2836301741da4149803e05220d5c291079d06a614a83fc834b007446687cf03ae24620c2c85710be077c3d0418383ae1fd20c0c169207d05ee5f5815f87422fca0aec1f518dd055601782b4828f077c84e40eb86c203aa088c1910221) (ReplayFast.packedGroup 6 0x15d40b68c37014a210402d40a582423c9c19a406982da112407e8e9704ee0664034812d1e0a0af203cc16d105901a62a98f9480bb065c138836f06e2244a028c5b30aae0bf40934031855a030404440278a520452009c0510062004c013805d064e2bea02ec051004e017456f8afd002600c41d8895b06362bca02ecf270025009e00983290061004e028805d0026009c5788b85076200a458340278026017402883af041600a457d401380ba01a40138023016200a402e8069004e008c058803108a2113c052810b00f202ec31d8653070e0c7c0098da317462efc31a82b30cea2ccc219810909cd042e03480270046125c15140a59626029458a406980ba00c40288af117162e144ad831f16e9009e562805d004e0ebc56b4027828601740ad802700522c4a013c05d177e00c401380690215056e0ad8027014a2b6a0adc14300522ad20a1c0511565042e18f8ba0814b125c05240bb85d6061c6d882ba8027125c16486350cea00c40348431176a2e845ca8013177502c624b805115fa2bec052c185086101e61d98453089e14d417b863080d33ddc182405d80620144195831d15fa2bc457984b5060a191431d85c90c5e1a346d18adf00d20e1c02e406980a22bf41d0805d95ee02b47e08aed003a362a018c05d00a207dc018832d046100c602881f700ba078403480311b4618bc31d8305064a06b2034c051005207da02ec1e100a207dc10d805d00d208c421886750c6a368c014803080d301440fb821b00ba0784191895b035901761d783b104623c9c018405180a2078402e821b0ac20ac4034405d80a20784052806900ba05dc03c814300c61144229844f057e0ecc178840513da29ba052c05103c201740bb849308aa00c403980bb036e158c6c481ad078207f410a407989262adc118802507520b2431a86670752114c22783f105ee088a039c0ad1f81017602e8069956e08c202ec02512bd0146028849300ba01a4012895f05920aa431a8675086201cc5ce831d176901ce02e8069004a014424982c90c5e171c1548453089e01cc18e80a500f22e7c2358a71078e2e340c38aca80f3124c1548078814b11542278a2906ee286203cc2f7159501ce0128493059218d433a84310cce18bc2e382a91742114c227807317762b5c17b83f080e7004c18e8b95030e2b5a034cab700d22dd402e805108aa01cc5c28561086219d43498f3f166201e40d0819b061e295a03cca13061e11542278a5080e7056c034c05d00a2115418486450cea10c455b8b8508aa1144034843906ee293a034c45508a2113c5288a7906f210f45408831150a131c2b1890116b606e46fa807880bb042c02e806905e62adc5c2406980ba01440348073014a0c9c05680b102b70c745ba40b188aa12d4184863b0d1a3f041278b5a814b01cc05283ad064e2c1a052c327170101ce249845507660ea458880ad014a0c745cf8d890ac601ca052c1b700e73f045b44069864e01a401283a912be2eca034cb8107322df202ec05109262adc28a815b00d2115418e805d16e901a628a815b08d602c4028849308aa00944af83b303da0294034831d00e60174585406988d62e440d4844908aa1144227831d087a2e7442188b100d236220d4c46b089e29141758ad0814b115418e83c707960d341a583cd173a2c3c0528d89034e06dc5b2802f05a606a414541ed88a2114c2278a99087a2a32039c51502b60c7423580b100e611ac229844f03e901ce039834b069e07b20fac1f507ee16c454c41f5889e08f421e81f4847b11442278a0083db0d7415a84e308123d8470a83f703a902c622a8451089e02c4535415b956e042c0288493170a00944af8bb515ae009422a815b05d62e5400980c51741056e01284b9058a2e8431780130b8e061c5ca410b875e0e7c1d8815b02162adc5be415b874e0ebc55b8b808217014420d806302162adc5b880130669042e2b08451089e2adc58380ad02b610d433885c702162b120adc02f1f15042e01c845508a60b6424c8b2080bb00746c4405180ba2e2c0288327177e0ec47938b1480a301745c5831b1746014402e8b8b08aa114418386450cea3c9c58a810b064e2efa02ec497004a01745de83a905522e8c0f6815b173107b61d48453089e0ba431882c282b711541a28adb05ee286202ec49702b62e6411e8bb7078e004c5d182a905ce0ebc58a8e0f177e3d84243840901c20ae2009c3c7068a0b840f6805d08e6004a11ec49707420aa41c38ba30b920c7431a823d177d056e0ad82eb15b5056e012849709720b1c5d18bb702b62efc11e862f0b8e061c56d415b88a2113c2358405147101ce14d80731c2a0f24203815a85e70ea44c6410b88a2113c08542f183ee06b4118849705cf0ecc15442b188a2113c11e83af0cbd0aa64ae86431f8d09f61f985bb06a5082e1d783b31625080600f80c5803a03120e1c0251bc9061e22a845300720bac158411587ea37f476d81750b76264415487ac80cb0a840ab404380863e7c49f806505ce258a032c4ab00871f6c0328957129a0d944b2804312c2169c0b483ef08d21a1431581871cba24fc1008521022a082c4b34115929a25841f7821304fa21bc28c811480870aac021817080cb070c032818782e225344b087db06de05cc153801d118a061c136861b12ce24bc2f3886e80cb0de427181c312c2)))) (q (q (ReplayFast.packedGroup 6 0x15c495818300ae26ea031c18f010d014e4f1836b100100d63da81550b62031c2b783530942084c0dc8151052613140748d65063a02d2013c053004e27e401a87b5151100d601389f9014a01c445582ab054e2a0413685e71395009e01380991116087c4d14027804e29cc0328a87017618a43408035106601c4455816115020f9410e841b00c500d603280711156090412f84430069019603888ab04be009c539883314560194540836f07c63fda032c07d004e29cc03888ab151201fc34d8a810c4e05d44c887ad11160fe42dd86111346286c4e5849104de28ac03283270a95009e03888ab0112147c1c08075151201fc0f18a81004e29ea03fca8900e222ac03f80a2811301c44558a870b5202ec3148681017e05d4540808901ee0fbc51540bf950e02ec31486810b5202fc54083f50706083205fc833021628aa05dc5a900e23f3c455407180e200f4540407180a22a242d0883302d2029405d8a8700e2006420d888b087e272c23389a314f619e430b828881770144106407180e227e430d805280e300f4540829d002e05b402880bb00e229ec45f807b03b502ee01e808880e32a2414e883302d23c2433c86850c2e18ac00e89031dc201c44e58ec91e450296076808980fe2a02031ca81011220cc7818a2a806b0224419816702ea264407c85b508f628ac1fa835f14e600d40318ab706ee026419a8a53054a0bfc04182cf0c52188419f4035906600d40ba8833011203e44c883f514e600f4455816701320a9431386290c2217a42ba8275139603cc50d810f134602e42754099844a2a1a044c5af0b522a044c88a8680ff04bc4194047878e011a03ac5b102dd01b613a824280cb37cc15c40398072207a01ac1d900690186292850a80bb38c46ec8e3280b703c405286b280af1f4c49a81d30ff5014e00e803480933ad40c880ba808f0b7c170848712d101060558017018500d601a891305563f2c02081370396054c10b803512260aac75b85891d6a3b0402389170a1e246401e8f690add011e445804191aa00d448982ab11ce087c01a89131206011c22180351226240c02380f907b60102023c5151231010601a891300460fe47f3403580823e7c02088e7006a222c10f88d48083240c48b804111ce36d42db850d1231010648b8225006b0104481842b085200d4077404188be01744a8817704c200d602889188063056c0ae401f8092005e00b80bf018204ac09f8e8500a2186c0664017806a00c4742801f018205b415a82db054e0b2c00b811102a900d609081250069005e15a829705ae005a018ce85003e0304165812b017e00f40b6837f00f602240ab82a100ea017c808801f02da02fc060803d02560dfc044839502ae0a8403a805f1d0a01ec41d81ef00620b5c15a80cf01a213bc30d805105960104354813d03f202c2020c1e902a900d600f80c1059604ac05f803d02da0cdc19a837f01120c4c032401f80a203ec060816d003e010416d401f81820c0401a80ff0236046408e803d0212007c023801d00ad011e01e8119023603fc08480c1059604741808035003e03ac04c80fd01f602fc19a8347000a09a200fcc4d1806007c00e81cd0492011a020c0c100b60c0407f80fd0236046408e814d02560b2c01e82a700c201c4020841d00a610a40364041854e01c406f8041022a0fdc7b0808b026601fc3ff417784be0974077414b8556094a02dc14b00b5056e101845682b30a0c0288280829f053c4004147949220840eb89548287007411740e784f61322072c91b12090346073837f06260d72062c49f022901ae0688fc880733bc45234037903e291c0ef89e48067060400688988047008c5fa402d8f5a299a011c02d19e232ac01b8d0d09d200cc01c81bb004500e660f8032804714ac6868cbb096e15540168cf1092a008c00e803308fa0c2c3008d8d065618dc3468d0b0592108c267402d805a00ce00e8d0d188200e42ac803319e232ac01b812b003e06d40cf8d0505d633ec0358339068a0314680406b99f6127c08a8d0501ca09f41bf40399882156401c8cfb156e33c40a18cbb0372339424f801f028e01ac0008d01021a38646858159063a0ce468284f5041d051e00f85db0ba23d0c6554143803e3cb42ec8d8d082632aa01cc0390ab22adc67882eb207904f62a28f2909b104be1b78a2a825b121408a4127853e09bc08a405780ae0da44804115825612b204dc491053d01e618e83e08007000c04d8c7700f20c9c638407998fe000c04d8c7700f20cac611407997960afc001841b013631dc08a82eb05ee31cc63d88ed063a31d403c8dfb0c5e18ec184833905d904566328095033d000e55b8c7118fe125408a8c23003a2f2c04a8127000640f2093cbcb18fe31c463e82eb18e6127c00582ef095a15841498836822b04546388c7d18fe026c63b801d063e31d40938c71092a3cda093c6950c6e14041d78682822b026c1948c768137026c55b8c7081372f2c63f82f50136067c6324079893e0b7417783c708d601e479583c700220b9429f83fa82170fbc78140f98b6a398a069c12f06fd02ee0c9847e81632494069813c814b051c3e8407986960b7a009c013047501a600985f280b703ec07c4051842611240288deb0aae3f2a028c4490426016c0288079017e030427240518426014402dc4491f42071c22480690526) (q (ReplayFast.packedGroup 6 0xa4c1698569083601442d88dc90006359402a901b005a13bc424407583be009a037c3f906fe14f401983db044e0a4c20d82d309de01d405e884900ba015a01dc5b10a8204ac063856d09420d4c0288ab701d205146b280b50a22095c03e402187b600841fb89ff02560a4c424888b0116263c0698ef500dd00861b7803300a200341ed80210856118c33d8dd71d7e00ec03ac087009100861b7803300a200340958049004e00841f389f480430f6c413867b1bae19e430b85ab044e09d41258021007607fc6e3403b844e092c2d889b51dd20d544db403380a2003411385b1003a03bc13a8083006622443d4888306de0fdc44988950d4a0d5444b4033810601441ed822704960fdc002812b052600cc02d8ff71116022c10f887d01a61e9401d80748107014444c80510f62077c09588b480fb110c1bf407590fe134443d406f93d628343ec880a80db005c2ad4065802e03a2024c0491f3e181400e80e4809304ac09b81d11f9500ce04b836d00c900360068181009200ca035c1731c2e038c72482a080d3108422d4067826a334c0ff800280cb0dbc3d9406380d60222029c02f05b5013605e804c8093059c3d8404180b605c402b80bd04a900e60a1850f034900de017804080572fa4015802f1d0a07ec5f0801f1f2500ae102804c80330f04198401182da0ab416b4005825600e40088037000a20043f88155005627840a0801907b6143c23b89e70cf601440518dd704ca26cc03387ea8033001401c802b13c2004400c81b30982008a015c039000a00440aa87f10032200401e82650056028c236402b82c205d40d98985136611840f380f313ce3b441c189d907ea020c08989dc802300e40aa87f1000a3b444ec805300322614008802b017200bc09889b303ce005c13280b3009227842d585e70042279c1f389de8093001401c880102c201f43f588fd13cd00ae01c81550fe2001401589b3031e0e5c0e2402b8072012413281550fe2064c25480051da22764029811100322614400801103ce018c4f381790b6205bc250817f1d462adc3f5808b07f20e5c05e802b06fe047c05b8c6c80c703cc0b084d50106167c2a3860f035627841b389dc809300e40aa87f1022205fc2ad4019807201240aa4011800a00e44f14005853a1fc40e78011000a01a4032818f01b63ad43f4814f014620841308f230c4e18a430885e90032021413287eb102e3ba4766881903ca018a032c00500d22074008829d039e1fdc126806501b63ad43f4814f2096189c3088a1b010a205a032c0050fee0a740c4806d0fd2053c032806982d6058c40d803d0f55019614e81e7049a001440e80752096208431180510c2e08ac132400580220a740b381df000a01bc04c80690312222c14e8997043e01d40328a4880eb079c10f824d045a3c8a034c29d00de02640ef81670022073c06d8df51d6a287c4cb8083043e01a4450805114923c7405f4069932e079c07980c080230a740e78011009301243f8401180d2077c0b3829d006e08940e781c1132e01d404c824d03ce143c8238a490c4e188c02886110c2e09941088a1b0456004431e818901b6334203ac06900df077c14e87f1039e02940518261149101a614e803700da01a4112818d00cb0144032826480db0a743f88049039d01a605c829d036601bc03681df0a861fa4049829d006e14740ef890d0fe2073c1468fcf0c4e188c305806900ea13543fb8eb3102501b614e802f01721fc40e7806f03be01b40558edd027e063c0e2406d8fd20a740d9806d01271eac028818c80db243414e80370fe2073c7e786270c1601d43fb806d214501d612f81ea80df0a740d9803701721fc40e7881d132e059c03a806f014a411c04c862703ce182c1044075903a00bc14e87f1039e00440558edd114204fc73a4005805e0a7440e87f1039e01d4055813f000a16441488edd014a39d412f826480eb38d414e881d039e1fc403780a50132265c0f3807501e6024a037c24b049a01bc4e04075932e087c66680750127005c4504075853a20740528099132e087c05c816702120a1403a8a351436044c309809301b100460ef8235132e243414e81cf1b82097c7e780a50c4e02640f881ef0c22286c243848b002202bc7688a3505c60942052c29d0fe2077c0b381cf031e036c0528eb5132e02ec51d810500c63e5c0f28a49043e168c15286270c223b3405f40bb853a1fc40ef81cf017601bc13a8a490a2a1faa05dc29d0176099407a81df0fe2073c0c780a51d6a265c7598a1f0106036c0b381e5043e030608980bf810a28d205dc1cf053a1fc413980d6814b0a7401b81cf0fe2077c2878a49014741cc12c40999366077c4e04065800602f43f5404982fe012201cce5d1b6a16dc7cf801d11ea01946da85b7054e0aac7cf861b04da10bc01c81b91be900e67cf8147014602942f3850f007101966da85b705560a9c7cf8a670132186c1368065028e028c05285e71482206c0eb894e814b1eac45081d710d5028e4e087f703ae24b2032ca670c3616dc13680650b36070418680e7085e059405184690cfa19e430886490a1e2084524899b144627147d382210422286c31e40a387d6143c51740999b6a16dc7cf801d11e900b61af802c8113121c332408784ea08e203fc1c30cee2f0a01fc03f048901c6064813101b901962478a4280af) (ReplayFast.packedGroup 6 0x1f540478949004224ea00ecf9f003900e6047801b001e00e44a4822700ee144c0214039889a007600d80530039006e00780811285003e14e801b0012003c0508090801f003c14e807a8037003c00d801d92ea01dc030401b803600e400780448037006c4a78225053a00e42d6801d1f9e18a4340805f00f9007614e805a8037003c01e801b00a201844bb401b807a003c14e801b00f9003e00780510135003e007801d010e00fc04787e4803b00e400e8fd0801f00e4007800506da16b414e808d0136089c010824b0f4603cc0538042801f023c14e800f00121f7c010894e801f003c4bb403f83be00e6021808f007e0024027805d053a02a4026803900b201a2054c08f00a200fa050c50d0085026e040808f129200fc0ef87e481033e7c302809b00c30184040409b855618144bb808f8a2a010a046c057011a24dc0478061055624ca047c08d126e0024499805300ad02367cf80568103006c4be40778c0a251c034804583be0112030c053008a006c4a481df007d014e00d860500c2186c43b805312720a9c1258063a026010a030c60500360074466404580361f94022801d0f6a1ee2022c7e300ba16943ea8225008a1e8c7e786290d021f5c02fc3ef0735011600d80510fc900e61f58f648037006c28787e28037006c28780450c3600e2022c50f00d2077c4a34039803a232a014c01d1181006e00d850f10e9006e00d850f00d1006e00d860f0abe00e42878053126d006e287807a8033127403140178092005c01e80371c4a005c0048005156e00bc06180a907f20a546c382ab0052006402f80c500c201c4238837704de0cd41d58237081e020409c8044802f00bc00b8d8701c2006c7cf8dcf0b020314223401b805e3a1400b80e10532030c05482951b0e003401b8029005e0f6c793801906be00ec1a482c1011e0d3419a807d0106016c20d84630cf6375c75f8057013611d41fd808d024602b400d406188d6006202cc02100090156113824b00de202440285ab04c63882023c0a1008e0dbc030405384da0a9a004c4430011005601381be8013393c1bb82ab156e16d473180550ada3e840cd8053066a0eac0d881a10012005402c82b506c601dc0414053807a009c02940778ada01dc09440a7817a04ea052c27504da027a051c0c9089a041a02fc3f90229014e2da814a801f05d41fc803d01d20a5402980e8800f001c00782da8083017c1b783710081017e02f836d109902861b8836d1095027e09584c2807304ac01c402d825600b202bc12b00ad01c60958070813304ac04f405b8256016a04bc12b05a9024e09581d4812304ac099408982561fba041c12b02e101fe09587dc80fb04ac424407b825635a203cc12b093501ce095894480df04ac4064069825625e2030c12b109d017e095885080bb04ac3f0404f825625ca026c12b10e5011e0958aa4808304ac553403f825625ea01dc12b06fd009e09581bd054e01ec0dd80291c2e0e5c013817100823814012402783760712012c12b01ba013402d40199d0a04ac0148f27003206fc01281d5022a031424e833706623d54153844703ba072476884c2804b00a40df8f2706620e4c02f8229095200dc0128b231da20f841de8060804b00dc248803e803300bc79381b9013a009429f853d095200a419b83310f5a01cc092801904ce00dc12d82c102f100960dc802f022a031424e80250c360aac6c38446804b04ac08a849d093600bc04e80291e4e04ac19b8d6905a60e4200cc02f002e00ea009c02b05f20bd468a400b80ca0032000c001156e2faa000cbf9003a004c5fb83af004e2f0c012801317ee1a0c31986910c6a19d434c86390bc201bc01782bf009e125425d86ab04d6364424084f300fa2fbc7c6802b00be07f429c800b021a2f7c00084370156408c0ea851901aa07ca009c06f0052011c5f784b5002601bc15f8bc3009e37ec3198691049e0062023c2bf00de0c94027803717be07f400cc07d0055004e0af806f092a0abc0568027178600641d4801300462fbc25a80371f822f7c015817d09fe06dc00585631b121a1c19c82d1008e2fb200cc01917e2009c5e1806f1bf618cc18e869117de12d4127806880330afc013806f06be006402e406980e600aa013c02900dd004e15f806f005e013c0bd80ad00be004a005c06f005e125415f807f0c661a440278bc3049e12d45f7805f001605ec1d780ad17ee004e00d838f011a01e2005c2bf009e125403f86330d222f0c037824f096a2fbc02f84b3096212bc240856317a6002c017862f0bea171c012802703fa1a7c5ef85a500d211fc5f68dc101422fcc13c801280fb06e4742406f857e000c03a802b00de013c0dc81ff17be08cc053819d061a056203ac207000501be0018df7040e00aa034cdfb0c661a4431a8699092a01bc01581b91d0a000c0ff8bdf04660674768806880df127c1278563090212bc28b828f0a720752027cbc317b22fac7c48bf700fa000c0378bd917d62f0c02784b7035e01d46fd407d97862f6402784b7035e2fac1d98da300eb14dc2de862f1b1a062a037c17b006e01760398bdf03fa00aa02ac3f51cc500ee0708090804300ec1fc802100660f6c113853d025601d405e82930836015410f804903be09d435b89ad00ba260202ac227007614f41fb83f90256092c1ed802100ea00cc05e806f156e))) (q (ReplayFast.packedGroup 4 0x16405e804e800f002c445817f156e014c020800700da00b4006801700263b740a2803b001e06e46ba400d808203a41cb83f907ee003c01d804304060a1a005c02702fe2adc254800d003e06fc01080e90016004e0a281750531002e00f8021018e02e40a28df3044e222c7cf85390016009475581950202091482c811f0a3e0b340148071007e013c02380390056004c10f811707c6148c0658095078a01ba012c0a3002600a402780470bce015a010c2271f3e005c012803c801b222c55b800d01d2222c0068065006a3e7c0638df3006e091a006cf9f07b60fe4014803f043e0144023827f0066008400683e700a9017e0ba8e6b05ad01760e080a4804b0704012405b8382027a02bc1c100ad00d60e0803480b307041c240078262001a029c111000d01460e08098809f070402d404d8382025a023c1c10121011604e80068087022c00340419da2001a01fc1c1011100f60e080828073070403f4029838201f200ec1c100f5006e15b8006801f07140034009800a011c2878040800f006c1558043001e24ec007801b001240d400e801b001e01cc3ea817507f2222c0d18007123e12a449e82e30fb202144a0401d8036003c1f683df128e09f44a0401b80360074007803d128e00e4125802900c209fc434827500c6023201ec00f003a) (q (ReplayFast.packedGroup 3 0xe074802700022adc062800500060cdc003804b040601d2003c001022a127403c809303720b4c00d805b00ba0aac00c800900cd000e0008115093a01e4062809302fe000c00a8031003208fc0a481271b8211c422340038002024c0dc801b00ba000404981b900360454062812d02fe009c00c8219000e001455b8001034e0074026803f00ae000c241850f03ce13c40818cb4800f0aac035803a80030014003800b1e4e005c01180270002152c6f9805f05ee123461d8cf500760d1419c820119d5002e074800700063e7c1fb8ab71c2e0e5c445800b040e103c0dc800f00b20b741d98dc109e1002e7cf80430022) (ReplayFast.packedGroup 1 0x490006005c0008007156e0314002854b040607a2003c0070006005c0178001037201140028ab70126152c02e81fb1efe02c2003c0010189))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22086 : (runProg 6 (evenMask 217) (s22086,get4 s22086 0) p22086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h82 h84 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u82 Z1000 82) 84) 116)
  have u92 := (R u116 (R u84 (R u82 Z1011 82) 84) 116)
  have u68 := (R u116 (R u84 (R u82 Z1012 82) 84) 116)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4849 u72 72) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1300 26),Z5740,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2318,(R Z6834 u68 68),Z2318,Z2318⟩,Z3524⟩,⟨⟨(R u15 Z308 15),Z5125,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1547 u90 90),(R Z5847 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2518 49),Z7118,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3762⟩,⟨⟨(R u79 Z656 79),(R Z5399 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,(R Z6124 u92 92),Z1885,Z1885⟩,⟨(R u113 Z2952 113),(R Z7662 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4272⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z5595,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z2083,Z6551,Z2083,Z2083⟩,(R u127 Z3249 127),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4867 u72 72) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1398 26),(R Z5766 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,(R (R Z6876 u68 68) u118 118),Z2352,Z2352⟩,Z3613⟩,⟨⟨(R u1 Z408 1),(R Z5154 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1623 24),Z5866,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2632 113),Z7158,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3854⟩,⟨⟨Z714,(R Z5436 u106 106),Z714,Z714⟩,⟨(R u102 Z1955 102),(R Z6255 u83 83),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3036 63),(R Z7703 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4364⟩,⟨⟨(R Z1072 u81 81),(R Z5634 u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u58 Z2144 58),Z6615,(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R u63 Z3267 63),(R Z4752 u72 72)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4893 u72 72),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1494,(R Z5783 u100 100),Z1494,Z1494⟩,⟨Z2384,(R Z6977 u92 92),Z2384,Z2384⟩,Z3656⟩,⟨⟨(R u76 Z496 76),Z5316,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1728,(R Z5986 u68 68),Z1728,Z1728⟩,⟨(R u113 Z2744 113),Z7437,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3930⟩,⟨⟨(R u79 Z742 79),Z5458,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,Z6434,Z2001,Z2001⟩,⟨(R (R Z3120 u92 92) u122 122),Z7754,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4496⟩,⟨⟨Z1129,(R Z5669 u100 100),Z1129,Z1129⟩,⟨Z2210,(R Z6696 u118 118),Z2210,Z2210⟩,(R u127 Z3299 127),(R (R Z4789 u72 72) u100 100)⟩⟩,⟨⟨⟨Z244,Z5086,Z244,Z244⟩,⟨(R u26 Z1513 26),Z5828,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2475,Z7023,Z2475,Z2475⟩,Z3722⟩,⟨⟨(R u76 Z604 76),Z5367,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1813 u100 100),(R Z6038 u83 83),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7634 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4128⟩,⟨⟨(R u15 Z760 15),(R Z5490 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2035,Z6507,Z2035,Z2035⟩,⟨(R u58 Z3194 58),Z7823,(R u58 Z3194 58),(R u58 Z3194 58)⟩,(R Z4568 u100 100)⟩,⟨⟨(R u24 (R Z1204 u20 20) 24),(R Z5713 u100 100),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2245,(R Z6807 u68 68),Z2245,Z2245⟩,Z3380,(R Z4810 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4854 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5745,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2328,(R Z6841 u68 68),Z2328,Z2328⟩,Z3551⟩,⟨⟨(R u79 Z341 79),Z5134,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1551 u90 90),(R Z5851 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2532 113),Z7123,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3773⟩,⟨⟨Z671,Z5403,Z671,Z671⟩,⟨(R Z1894 u38 38),Z6135,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7673 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4296⟩,⟨⟨Z1023,(R Z5601 u106 106),Z1023,Z1023⟩,⟨Z2121,(R Z6562 u118 118),Z2121,Z2121⟩,(R u127 Z3253 127),Z4688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4880 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1452,(R (R Z5770 u100 100) u106 106),Z1452,Z1452⟩,⟨Z2360,Z6894,Z2360,Z2360⟩,Z3618⟩,⟨⟨(R u65 Z437 65),(R Z5174 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1656 u88 88),Z5871,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z7336 u83 83) u92 92),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3864⟩,⟨⟨Z718,Z5442,Z718,Z718⟩,⟨(R u102 Z1963 102),Z6298,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3050 127),Z7723,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4440⟩,⟨⟨(R u24 Z1078 24),Z5641,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u58 Z2150 58),Z6632,(R u58 Z2150 58),(R u58 Z2150 58)⟩,(R u63 Z3271 63),(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4898 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1499,(R Z5787 u100 100),Z1499,Z1499⟩,⟨(R u102 Z2394 102),Z6985,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3680⟩,⟨⟨(R u15 Z525 15),Z5324,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1737 u38 38),(R Z5995 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),Z7456,(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u79 Z746 79),Z5463,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2007,(R Z6454 u92 92),Z2007,Z2007⟩,⟨(R u63 Z3136 63),(R Z7764 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4512⟩,⟨⟨(R Z1179 u88 88),(R Z5689 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2218,(R (R Z6729 u68 68) u118 118),Z2218,Z2218⟩,Z3324,(R Z4795 u72 72)⟩⟩,⟨⟨⟨Z261,Z5091,Z261,Z261⟩,⟨(R u26 Z1519 26),Z5833,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2479,(R Z7095 u92 92),Z2479,Z2479⟩,Z3733⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z5371,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1820,(R Z6056 u92 92),Z1820,Z1820⟩,⟨(R u127 Z2847 127),(R Z7643 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4148⟩,⟨⟨(R u15 Z767 15),Z5496,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2039,Z6515,Z2039,Z2039⟩,Z3213,(R Z4584 u100 100)⟩,⟨⟨(R u26 Z1238 26),(R Z5725 u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2253,(R (R Z6818 u68 68) u92 92),Z2253,Z2253⟩,Z3456,(R (R Z4828 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4858 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1363,Z5749,Z1363,Z1363⟩,⟨Z2342,(R Z6849 u68 68),Z2342,Z2342⟩,Z3575⟩,⟨⟨(R Z349 u72 72),(R Z5138 u100 100),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5855,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7131,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3813⟩,⟨⟨Z693,Z5411,Z693,Z693⟩,⟨(R u102 Z1900 102),Z6151,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u58 Z2979 58),Z7690,(R u58 Z2979 58),(R u58 Z2979 58)⟩,Z4312⟩,⟨⟨Z1052,Z5605,Z1052,Z1052⟩,⟨(R Z2133 u106 106),Z6579,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3257 127),Z4704⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4885 u72 72) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1471,(R Z5774 u100 100),Z1471,Z1471⟩,⟨(R Z2369 u38 38),(R Z6934 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3633⟩,⟨⟨(R u65 Z447 65),Z5183,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5954 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R Z7357 u83 83),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3875⟩,⟨⟨(R u15 Z727 15),Z5448,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6311,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z3061 127),Z7736,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4456⟩,⟨⟨(R u24 Z1090 24),Z5649,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u58 Z2155 58),(R Z6647 u118 118),(R u58 Z2155 58),(R u58 Z2155 58)⟩,(R u127 Z3291 127),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4902 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1503,(R Z5819 u106 106),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6995,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3691⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5347,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1771,(R Z6007 u68 68),Z1771,Z1771⟩,⟨(R Z2779 u38 38),(R Z7569 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u79 Z750 79),(R Z5470 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,(R Z6472 u92 92),Z2015,Z2015⟩,⟨(R u127 Z3153 127),Z7778,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4532⟩,⟨⟨(R u24 Z1186 24),Z5693,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2236,(R Z6742 u68 68),Z2236,Z2236⟩,Z3352,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R Z273 u38 38),Z5098,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1530,(R Z5839 u106 106),Z1530,Z1530⟩,⟨Z2497,(R Z7108 u92 92),Z2497,Z2497⟩,Z3742⟩,⟨⟨(R u15 Z619 15),(R Z5378 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1827,Z6063,Z1827,Z1827⟩,⟨Z2855,(R Z7647 u92 92),Z2855,Z2855⟩,Z4168⟩,⟨⟨(R u79 Z788 79),Z5502,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2049,Z6535,Z2049,Z2049⟩,(R Z3226 u122 122),Z4636⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z5731,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2264 u12 12),(R (R Z6822 u68 68) u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3465,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4863 u72 72) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5761 u100 100) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2347,(R Z6864 u68 68),Z2347,Z2347⟩,Z3591⟩,⟨⟨(R u24 Z369 24),Z5144,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5859,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z7141,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3823⟩,⟨⟨Z702,Z5416,Z702,Z702⟩,⟨Z1923,(R Z6242 u83 83),Z1923,Z1923⟩,⟨Z3018,Z7698,Z3018,Z3018⟩,(R Z4344 u106 106)⟩,⟨⟨Z1063,(R Z5615 u100 100),Z1063,Z1063⟩,⟨(R u58 Z2139 58),(R Z6595 u118 118),(R u58 Z2139 58),(R u58 Z2139 58)⟩,(R u127 Z3263 127),Z4720⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4889 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1481,(R Z5779 u100 100),Z1481,Z1481⟩,⟨(R u102 Z2376 102),(R Z6971 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3641⟩,⟨⟨Z459,Z5191,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7427 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3883⟩,⟨⟨(R u15 Z734 15),Z5453,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨Z3071,Z7744,Z3071,Z3071⟩,Z4472⟩,⟨⟨(R u82 Z1107 82),Z5659,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2191,(R Z6668 u118 118),Z2191,Z2191⟩,(R u127 Z3295 127),(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5078 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1508,Z5823,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7001,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3716⟩,⟨⟨(R u79 Z555 79),Z5352,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,(R Z6016 u68 68),Z1791,Z1791⟩,⟨(R u63 Z2820 63),Z7588,(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u79 Z754 79),Z5486,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2027,Z6494,Z2027,Z2027⟩,⟨(R u127 Z3164 127),(R Z7789 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4548⟩,⟨⟨(R u24 Z1196 24),(R Z5709 u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,(R (R Z6781 u68 68) u92 92),Z2241,Z2241⟩,Z3372,(R Z4805 u72 72)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5116,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1540,(R Z5843 u106 106),Z1540,Z1540⟩,⟨Z2503,(R Z7112 u92 92),Z2503,Z2503⟩,Z3758⟩,⟨⟨(R u79 Z645 79),Z5392,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨(R u116 Z2902 116),(R Z7654 u92 92),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z4184⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5506,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z2059 102),Z6544,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3232 63),(R Z4652 u106 106)⟩,⟨⟨(R u26 Z1289 26),(R Z5735 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u76 Z2287 76),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505,(R Z4845 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4851 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5741,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2319,(R Z6835 u68 68),Z2319,Z2319⟩,Z3525⟩,⟨⟨(R u15 Z309 15),Z5127,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1548 u90 90),(R Z5848 u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2524 49),Z7119,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩,⟨⟨(R u79 Z658 79),(R Z5400 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1886,Z6126,Z1886,Z1886⟩,⟨(R u113 Z2953 113),(R Z7667 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4284⟩,⟨⟨Z935,Z5596,Z935,Z935⟩,⟨Z2084,Z6553,Z2084,Z2084⟩,(R u127 Z3250 127),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4876 u72 72) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1401,(R Z5767 u100 100),Z1401,Z1401⟩,⟨Z2354,(R Z6889 u92 92),Z2354,Z2354⟩,Z3614⟩,⟨⟨(R u1 Z415 1),(R Z5155 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1624 24),Z5867,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2634 113),Z7159,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3860⟩,⟨⟨Z715,Z5439,Z715,Z715⟩,⟨(R u102 Z1957 102),(R Z6278 u83 83),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3037 63),Z7707,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4368⟩,⟨⟨(R Z1074 u81 81),(R Z5635 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2145,(R Z6623 u118 118),Z2145,Z2145⟩,(R u63 Z3268 63),(R Z4753 u72 72)⟩⟩,⟨⟨⟨Z148,(R Z4894 u72 72),Z148,Z148⟩,⟨Z1495,(R Z5784 u100 100),Z1495,Z1495⟩,⟨(R u102 Z2388 102),(R (R Z6980 u92 92) u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3661⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5317 u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1734 u38 38),(R Z5990 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2745 113),Z7439,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u79 Z743 79),Z5460,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,(R Z6442 u118 118),Z2002,Z2002⟩,⟨Z3124,Z7755,Z3124,Z3124⟩,Z4500⟩,⟨⟨(R u24 Z1130 24),(R Z5670 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2212,(R (R Z6719 u68 68) u92 92),Z2212,Z2212⟩,(R u127 Z3300 127),(R Z4791 u72 72)⟩⟩,⟨⟨⟨Z247,Z5087,Z247,Z247⟩,⟨Z1516,Z5830,Z1516,Z1516⟩,⟨Z2476,(R Z7029 u118 118),Z2476,Z2476⟩,Z3724⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z5368,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1814 u100 100),Z6050,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R Z7636 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4132⟩,⟨⟨(R u15 Z761 15),(R Z5491 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2036,Z6508,Z2036,Z2036⟩,⟨(R u58 Z3195 58),Z7833,(R u58 Z3195 58),(R u58 Z3195 58)⟩,(R Z4572 u100 100)⟩,⟨⟨(R u24 (R Z1205 u20 20) 24),(R Z5714 u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2247,(R Z6808 u68 68),Z2247,Z2247⟩,Z3395,(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4855 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z5746,Z1341,Z1341⟩,⟨Z2338,(R Z6842 u68 68),Z2338,Z2338⟩,Z3566⟩,⟨⟨(R u79 Z343 79),Z5135,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1552 u90 90),(R Z5852 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2534 113),(R Z7126 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3774⟩,⟨⟨Z689,Z5404,Z689,Z689⟩,⟨(R Z1896 u38 38),Z6139,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2961 u122 122),(R Z7678 u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4300⟩,⟨⟨Z1046,Z5602,Z1046,Z1046⟩,⟨Z2125,(R Z6563 u118 118),Z2125,Z2125⟩,(R u127 Z3254 127),Z4692⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4881 u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1468,(R (R Z5771 u100 100) u106 106),Z1468,Z1468⟩,⟨Z2361,Z6895,Z2361,Z2361⟩,Z3619⟩,⟨⟨(R u65 Z440 65),(R Z5175 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5915,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z7338 u83 83) u92 92),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3866⟩,⟨⟨Z719,Z5443,Z719,Z719⟩,⟨(R u102 Z1965 102),(R Z6302 u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z3051 127),(R Z7725 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4444 u106 106)⟩,⟨⟨(R u24 Z1079 24),Z5646,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2151,Z6635,Z2151,Z2151⟩,(R u63 Z3272 63),(R (R Z4758 u72 72) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4899 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1500,(R Z5788 u100 100),Z1500,Z1500⟩,⟨(R Z2397 u106 106),Z6987,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3683⟩,⟨⟨(R u15 Z531 15),Z5325,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5999 u68 68),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R Z2776 u38 38),(R Z7481 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5465 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2009,(R Z6462 u92 92),Z2009,Z2009⟩,⟨(R u63 Z3140 63),Z7771,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4516 u100 100)⟩,⟨⟨(R (R Z1180 u83 83) u88 88),(R Z5690 u106 106),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2223,(R (R Z6736 u68 68) u92 92),Z2223,Z2223⟩,Z3325,(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5092 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1520,Z5834,Z1520,Z1520⟩,⟨Z2491,Z7096,Z2491,Z2491⟩,Z3735⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z5372,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨(R u127 Z2849 127),(R Z7644 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4152 u100 100)⟩,⟨⟨(R u15 Z768 15),Z5497,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2040,Z6518,Z2040,Z2040⟩,Z3219,(R Z4588 u100 100)⟩,⟨⟨Z1274,Z5728,Z1274,Z1274⟩,⟨Z2254,(R (R Z6819 u68 68) u92 92),Z2254,Z2254⟩,Z3458,(R Z4832 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4860 u72 72) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1364,Z5750,Z1364,Z1364⟩,⟨Z2343,(R Z6850 u68 68),Z2343,Z2343⟩,Z3578⟩,⟨⟨(R u24 Z356 24),(R Z5141 u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5856,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z7132,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3814⟩,⟨⟨Z694,Z5412,Z694,Z694⟩,⟨(R u102 Z1901 102),Z6155,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u58 (R u26 Z2981 26) 58),Z7691,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩,Z4324⟩,⟨⟨Z1053,Z5606,Z1053,Z1053⟩,⟨(R Z2134 u106 106),Z6583,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3258 127),Z4708⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4886 u72 72) u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1478,(R Z5775 u100 100),Z1478,Z1478⟩,⟨(R Z2370 u38 38),Z6935,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3635⟩,⟨⟨(R u65 Z449 65),Z5186,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5955 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R Z7365 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3880⟩,⟨⟨(R u15 Z728 15),Z5450,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6343 u118 118),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z3062 127),Z7737,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4460⟩,⟨⟨(R u24 Z1091 24),(R Z5653 u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u58 Z2156 58),Z6655,(R u58 Z2156 58),(R u58 Z2156 58)⟩,(R u127 Z3292 127),(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4903 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1504,(R Z5820 u106 106),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3697⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5348,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1772,(R Z6011 u68 68),Z1772,Z1772⟩,⟨Z2806,(R Z7571 u92 92),Z2806,Z2806⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u79 Z751 79),(R Z5471 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2016,(R Z6478 u92 92),Z2016,Z2016⟩,⟨(R u127 Z3154 127),(R Z7780 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4536⟩,⟨⟨(R u24 Z1190 24),Z5701,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2237,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2237,Z2237⟩,Z3353,(R Z4801 u72 72)⟩⟩,⟨⟨⟨Z281,Z5099,Z281,Z281⟩,⟨Z1534,(R Z5840 u106 106),Z1534,Z1534⟩,⟨Z2498,(R Z7109 u92 92),Z2498,Z2498⟩,Z3745⟩,⟨⟨(R u15 Z621 15),(R Z5379 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1829,Z6071,Z1829,Z1829⟩,⟨Z2859,(R Z7648 u92 92),Z2859,Z2859⟩,Z4172⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5503,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2050,Z6538,Z2050,Z2050⟩,(R Z3227 u118 118),Z4640⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z5732 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2274,(R (R Z6823 u68 68) u92 92),Z2274,Z2274⟩,Z3467,(R Z4837 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4864 u72 72) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1390 u92 92),(R Z5763 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2348,(R (R Z6867 u68 68) u118 118),Z2348,Z2348⟩,Z3593⟩,⟨⟨(R u24 Z372 24),Z5145,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5863,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7146,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3830⟩,⟨⟨Z703,Z5417,Z703,Z703⟩,⟨(R u102 Z1951 102),(R (R Z6248 u83 83) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z3024 63),Z7699,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4348⟩,⟨⟨Z1064,(R Z5616 u100 100),Z1064,Z1064⟩,⟨Z2140,Z6603,Z2140,Z2140⟩,Z3264,Z4724⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4890 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1482,(R Z5780 u100 100),Z1482,Z1482⟩,⟨Z2377,(R Z6972 u92 92),Z2377,Z2377⟩,Z3642⟩,⟨⟨Z477,Z5192,Z477,Z477⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7429 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3885⟩,⟨⟨(R u15 Z735 15),(R Z5454 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1978,Z6408,Z1978,Z1978⟩,⟨(R Z3096 u52 52),Z7749,(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4476 u100 100)⟩,⟨⟨(R u82 Z1108 82),Z5660,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2192,Z6675,Z2192,Z2192⟩,(R u127 Z3296 127),(R Z4786 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5081 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7004,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3718⟩,⟨⟨(R u79 Z556 79),(R Z5363 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,(R (R Z6023 u68 68) u118 118),Z1808,Z1808⟩,⟨(R u63 Z2823 63),Z7592,(R u63 Z2823 63),(R u63 Z2823 63)⟩,(R Z4040 u72 72)⟩,⟨⟨(R u79 Z755 79),Z5487,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2028,Z6495,Z2028,Z2028⟩,⟨(R u127 Z3165 127),(R Z7792 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4552⟩,⟨⟨(R u24 Z1197 24),(R (R Z5710 u100 100) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2242,(R Z6782 u68 68),Z2242,Z2242⟩,Z3373,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5119,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1541,(R Z5844 u106 106),Z1541,Z1541⟩,⟨Z2504,(R Z7113 u92 92),Z2504,Z2504⟩,Z3759⟩,⟨⟨(R u79 Z646 79),Z5393,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1839 u52 52),Z6087,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7655 u92 92),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4188⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5507,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2064,Z6546,Z2064,Z2064⟩,(R u63 Z3234 63),(R Z4656 u106 106)⟩,⟨⟨(R u58 (R u26 Z1292 26) 58),(R Z5736 u106 106),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6829 u68 68),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3517,(R Z4846 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4852 u72 72) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z5742,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2326,(R (R Z6837 u68 68) u118 118),Z2326,Z2326⟩,Z3545⟩,⟨⟨(R u15 Z320 15),(R Z5128 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1549 u90 90),(R Z5849 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2530 113),Z7121,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3764⟩,⟨⟨(R u79 Z660 79),(R Z5401 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1892 u38 38),Z6130,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7668 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4288 u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z5598 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2095,Z6555,Z2095,Z2095⟩,(R u127 Z3251 127),Z4680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4878 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1407 26),(R (R Z5768 u100 100) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2355,Z6890,Z2355,Z2355⟩,Z3615⟩,⟨⟨(R u1 Z426 1),(R Z5156 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,Z5869,Z1629,Z1629⟩,⟨(R u116 Z2678 116),(R (R Z7332 u83 83) u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3861⟩,⟨⟨Z716,Z5440,Z716,Z716⟩,⟨(R u102 Z1959 102),(R Z6280 u83 83),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3045 127),Z7713,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4428⟩,⟨⟨(R Z1075 u81 81),(R Z5636 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u58 Z2146 58),(R Z6624 u118 118),(R u58 Z2146 58),(R u58 Z2146 58)⟩,(R u63 Z3269 63),(R Z4755 u72 72)⟩⟩,⟨⟨⟨Z154,(R Z4896 u72 72),Z154,Z154⟩,⟨Z1496,(R Z5785 u100 100),Z1496,Z1496⟩,⟨(R u102 Z2389 102),Z6982,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3666⟩,⟨⟨Z512,(R Z5320 u106 106),Z512,Z512⟩,⟨(R Z1735 u38 38),(R Z5991 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2750 u118 118),(R Z7442 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R Z3988 u72 72)⟩,⟨⟨(R u79 Z744 79),Z5461,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2004,(R Z6450 u92 92),Z2004,Z2004⟩,⟨(R u63 Z3127 63),Z7759,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4504⟩,⟨⟨(R (R Z1176 u83 83) u88 88),(R Z5671 u100 100),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2214,(R Z6720 u68 68),Z2214,Z2214⟩,Z3317,(R (R Z4792 u72 72) u106 106)⟩⟩,⟨⟨⟨Z249,Z5089,Z249,Z249⟩,⟨(R u26 Z1517 26),Z5831,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2477,(R (R Z7056 u83 83) u92 92),Z2477,Z2477⟩,Z3726⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z5369,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1815 u100 100),Z6052,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R Z7638 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4140⟩,⟨⟨(R u15 Z762 15),(R Z5492 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2037,Z6511,Z2037,Z2037⟩,Z3197,(R Z4576 u100 100)⟩,⟨⟨Z1235,(R Z5715 u100 100),Z1235,Z1235⟩,⟨Z2248,(R Z6809 u68 68),Z2248,Z2248⟩,Z3451,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4856 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1343,Z5747,Z1343,Z1343⟩,⟨Z2339,(R Z6843 u68 68),Z2339,Z2339⟩,Z3572⟩,⟨⟨(R u79 Z344 79),Z5136,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5853,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z7128,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3810⟩,⟨⟨Z691,Z5405,Z691,Z691⟩,⟨Z1897,Z6143,Z1897,Z1897⟩,⟨(R u58 Z2977 58),(R (R Z7680 u92 92) u118 118),(R u58 Z2977 58),(R u58 Z2977 58)⟩,Z4304⟩,⟨⟨Z1048,Z5603,Z1048,Z1048⟩,⟨(R Z2130 u106 106),Z6571,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3255 127),Z4696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4882 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1469,(R (R Z5772 u100 100) u106 106),Z1469,Z1469⟩,⟨Z2364,(R Z6899 u118 118),Z2364,Z2364⟩,Z3620⟩,⟨⟨(R u65 Z441 65),(R Z5176 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1659,Z5935,Z1659,Z1659⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z7346 u83 83),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3868⟩,⟨⟨Z720,(R Z5444 u100 100),Z720,Z720⟩,⟨(R u102 Z1968 102),(R Z6304 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3056 127),Z7734,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4448⟩,⟨⟨(R u24 Z1080 24),Z5647,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u58 Z2152 58),Z6637,(R u58 Z2152 58),(R u58 Z2152 58)⟩,(R u63 Z3273 63),(R Z4760 u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4900 u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u26 Z1501 26),(R Z5817 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2401,Z6988,Z2401,Z2401⟩,Z3684⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5326,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1765,(R Z6003 u68 68),Z1765,Z1765⟩,⟨(R Z2777 u38 38),(R Z7567 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u79 Z748 79),(R (R Z5466 u100 100) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2010,(R Z6464 u92 92),Z2010,Z2010⟩,⟨(R u127 Z3151 127),Z7776,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4524⟩,⟨⟨(R u24 Z1184 24),(R Z5691 u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2224,(R Z6737 u68 68),Z2224,Z2224⟩,Z3326,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z5094,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1528,Z5837,Z1528,Z1528⟩,⟨Z2492,Z7100,Z2492,Z2492⟩,Z3737⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z5374 u100 100),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1823,Z6059,Z1823,Z1823⟩,⟨(R u127 Z2850 127),(R Z7645 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4160⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5498,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2047,(R Z6526 u118 118),Z2047,Z2047⟩,(R (R Z3224 u118 118) u122 122),(R Z4624 u106 106)⟩,⟨⟨Z1280,Z5729,Z1280,Z1280⟩,⟨Z2256,(R (R Z6820 u68 68) u92 92),Z2256,Z2256⟩,Z3460,(R Z4834 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1367,Z5751,Z1367,Z1367⟩,⟨Z2344,(R Z6851 u68 68),Z2344,Z2344⟩,Z3579⟩,⟨⟨(R u24 Z365 24),Z5142,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5857,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z7133,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3816⟩,⟨⟨Z695,Z5414,Z695,Z695⟩,⟨(R u102 Z1905 102),(R Z6163 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u58 (R u26 Z2984 26) 58),Z7692,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩,Z4328⟩,⟨⟨Z1057,Z5607,Z1057,Z1057⟩,⟨Z2135,Z6587,Z2135,Z2135⟩,(R u127 Z3260 127),Z4712⟩⟩,⟨⟨⟨Z88,(R (R Z4887 u72 72) u106 106),Z88,Z88⟩,⟨Z1479,(R Z5776 u100 100),Z1479,Z1479⟩,⟨(R Z2372 u38 38),Z6941,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3637⟩,⟨⟨(R u65 Z450 65),Z5187,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5959 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7411 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3881⟩,⟨⟨(R u15 Z731 15),Z5451,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6402 u92 92),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z3063 127),(R Z7739 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4464⟩,⟨⟨(R u24 Z1092 24),(R Z5656 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2158,Z6659,Z2158,Z2158⟩,(R u127 Z3293 127),(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5075,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1506 26),(R Z5821 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6997,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3703⟩,⟨⟨(R u79 Z550 79),Z5349,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,(R Z6014 u68 68),Z1787,Z1787⟩,⟨(R u63 Z2814 63),Z7578,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z5472 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2024,(R (R Z6486 u92 92) u118 118),Z2024,Z2024⟩,⟨(R u127 Z3162 127),Z7782,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4540⟩,⟨⟨(R u24 Z1191 24),Z5704,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2238,(R (R Z6768 u68 68) u83 83),Z2238,Z2238⟩,Z3357,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z5100,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1535,(R Z5841 u106 106),Z1535,Z1535⟩,⟨Z2501,(R Z7110 u92 92),Z2501,Z2501⟩,Z3746⟩,⟨⟨(R u15 Z622 15),(R Z5380 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1831,Z6075,Z1831,Z1831⟩,⟨(R u24 Z2875 24),(R (R Z7650 u92 92) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z4176⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5504,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2053 u38 38),Z6539,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R Z3228 u118 118) u122 122),Z4644⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z5733 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u76 Z2275 76),(R (R Z6824 u68 68) u92 92),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3498,(R Z4838 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4865 u72 72) u100 100),Z35,Z35⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5764 u100 100),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2349,(R Z6869 u68 68),Z2349,Z2349⟩,Z3595⟩,⟨⟨(R u24 Z373 24),Z5146,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1606,Z5864,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7152,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3847⟩,⟨⟨Z704,Z5431,Z704,Z704⟩,⟨(R u102 Z1952 102),(R Z6250 u83 83),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z3025 63),Z7700,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4352⟩,⟨⟨(R Z1070 u81 81),Z5630,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2141,Z6607,Z2141,Z2141⟩,(R u63 Z3265 63),Z4728⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4891 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1490,(R Z5781 u100 100),Z1490,Z1490⟩,⟨(R u102 Z2382 102),(R Z6973 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3649⟩,⟨⟨(R u26 Z478 26),Z5314,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5982 u68 68) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7430 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3886⟩,⟨⟨(R u15 Z737 15),Z5456,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1989,Z6410,Z1989,Z1989⟩,⟨(R u116 Z3105 116),Z7750,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4488 u106 106)⟩,⟨⟨(R u82 Z1119 82),Z5661,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2193,(R Z6683 u118 118),Z2193,Z2193⟩,(R u127 Z3297 127),(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5084,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1511 26),Z5826,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7007 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3719⟩,⟨⟨(R u79 Z557 79),Z5365,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1809,Z6030,Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z7600,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4044 u72 72)⟩,⟨⟨(R u79 Z757 79),(R Z5488 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,Z6496,Z2029,Z2029⟩,⟨(R u127 Z3166 127),Z7799,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4560 u100 100)⟩,⟨⟨(R u24 Z1198 24),(R Z5711 u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2243,(R Z6788 u68 68),Z2243,Z2243⟩,Z3375,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5121,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1542,(R Z5845 u106 106),Z1542,Z1542⟩,⟨Z2505,(R Z7114 u92 92),Z2505,Z2505⟩,Z3760⟩,⟨⟨(R u79 Z647 79),Z5394,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1843 u52 52),(R Z6095 u118 118),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7656 u92 92),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,Z4264⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5508,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z2070 102),Z6547,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u63 Z3247 63),(R Z4660 u106 106)⟩,⟨⟨(R u58 (R u26 Z1295 26) 58),(R Z5737 u106 106),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2300,(R Z6830 u68 68),Z2300,Z2300⟩,Z3519,(R Z4847 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4853 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z5743,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2327,(R Z6839 u68 68),Z2327,Z2327⟩,Z3546⟩,⟨⟨(R u79 Z340 79),(R Z5131 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1550,(R Z5850 u106 106),Z1550,Z1550⟩,⟨(R u113 Z2531 113),Z7122,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3765⟩,⟨⟨Z669,(R Z5402 u106 106),Z669,Z669⟩,⟨(R Z1893 u38 38),Z6131,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),(R (R Z7671 u92 92) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4292⟩,⟨⟨(R Z941 u20 20),Z5600,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2104,Z6556,Z2104,Z2104⟩,(R u127 Z3252 127),Z4684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4879 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1447,(R (R Z5769 u100 100) u106 106),Z1447,Z1447⟩,⟨Z2358,Z6891,Z2358,Z2358⟩,Z3616⟩,⟨⟨(R u65 Z434 65),(R Z5173 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5870,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R Z7333 u83 83) u92 92),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3863⟩,⟨⟨Z717,Z5441,Z717,Z717⟩,⟨(R u102 Z1961 102),(R (R Z6286 u83 83) u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z3049 127),(R Z7716 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4432 u100 100)⟩,⟨⟨Z1076,(R Z5637 u106 106),Z1076,Z1076⟩,⟨(R u58 Z2148 58),Z6631,(R u58 Z2148 58),(R u58 Z2148 58)⟩,(R u63 Z3270 63),(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4897 u72 72),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1497,(R Z5786 u100 100),Z1497,Z1497⟩,⟨Z2390,Z6983,Z2390,Z2390⟩,Z3668⟩,⟨⟨(R u15 Z524 15),Z5323,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1736,(R Z5992 u68 68),Z1736,Z1736⟩,⟨Z2768,Z7448,Z2768,Z2768⟩,(R Z3992 u72 72)⟩,⟨⟨(R u79 Z745 79),Z5462,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2006,(R Z6452 u92 92),Z2006,Z2006⟩,⟨(R u63 Z3128 63),(R Z7761 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4508⟩,⟨⟨(R (R Z1177 u83 83) u88 88),(R Z5688 u106 106),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2217,(R Z6726 u68 68),Z2217,Z2217⟩,Z3318,(R Z4793 u72 72)⟩⟩,⟨⟨⟨Z258,Z5090,Z258,Z258⟩,⟨(R u26 Z1518 26),Z5832,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2478,(R Z7057 u83 83),Z2478,Z2478⟩,Z3729⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z5370,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1819,(R Z6054 u92 92),Z1819,Z1819⟩,⟨(R u127 Z2846 127),(R (R Z7641 u92 92) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4144⟩,⟨⟨(R u15 Z766 15),(R Z5493 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2038,Z6512,Z2038,Z2038⟩,Z3201,(R Z4580 u100 100)⟩,⟨⟨(R u26 Z1236 26),(R Z5716 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2250,(R Z6813 u68 68),Z2250,Z2250⟩,Z3452,(R Z4827 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4857 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1362,Z5748,Z1362,Z1362⟩,⟨Z2341,(R Z6844 u68 68),Z2341,Z2341⟩,Z3574⟩,⟨⟨(R u79 Z346 79),Z5137,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5854,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z7130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3811⟩,⟨⟨Z692,Z5408,Z692,Z692⟩,⟨(R u102 Z1899 102),Z6147,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u58 (R u26 Z2978 26) 58),Z7688,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩,Z4308⟩,⟨⟨Z1051,Z5604,Z1051,Z1051⟩,⟨(R Z2131 u106 106),Z6576,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3256 127),Z4700⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4884 u72 72) u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1470,(R (R Z5773 u100 100) u106 106),Z1470,Z1470⟩,⟨Z2367,(R Z6921 u83 83),Z2367,Z2367⟩,Z3632⟩,⟨⟨(R u65 Z446 65),(R Z5177 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5939,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z7351 u83 83) u118 118),Z2700,Z2700⟩,Z3874⟩,⟨⟨Z721,(R Z5447 u106 106),Z721,Z721⟩,⟨(R (R u102 Z1971 102) u118 118),Z6310,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z3057 127),Z7735,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4452⟩,⟨⟨Z1086,Z5648,Z1086,Z1086⟩,⟨(R u58 Z2153 58),Z6639,(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R u63 Z3274 63),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4901 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1502,(R Z5818 u106 106),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6990 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3686⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5341,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1770,(R Z6004 u68 68),Z1770,Z1770⟩,⟨(R Z2778 u38 38),(R Z7568 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u79 Z749 79),(R Z5469 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2013,(R Z6470 u92 92),Z2013,Z2013⟩,⟨(R u127 Z3152 127),Z7777,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4528 u106 106)⟩,⟨⟨(R u24 Z1185 24),(R Z5692 u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2229,(R Z6738 u68 68),Z2229,Z2229⟩,Z3327,(R Z4798 u72 72)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5095 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1529,(R Z5838 u106 106),Z1529,Z1529⟩,⟨Z2496,(R Z7107 u92 92),Z2496,Z2496⟩,Z3741⟩,⟨⟨Z618,(R Z5377 u100 100),Z618,Z618⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R u127 Z2852 127),(R Z7646 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u79 Z787 79),Z5499,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2048,(R Z6528 u118 118),Z2048,Z2048⟩,(R (R Z3225 u118 118) u122 122),Z4628⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z5730,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2259,(R (R Z6821 u68 68) u92 92),Z2259,Z2259⟩,Z3462,(R Z4835 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4862 u72 72) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5752,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2345,(R Z6858 u68 68),Z2345,Z2345⟩,Z3589⟩,⟨⟨Z366,Z5143,Z366,Z366⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5858,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z7139,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3817⟩,⟨⟨Z697,Z5415,Z697,Z697⟩,⟨Z1911,(R Z6234 u83 83),Z1911,Z1911⟩,⟨(R u58 Z2986 58),(R Z7695 u118 118),(R u58 Z2986 58),(R u58 Z2986 58)⟩,(R Z4332 u100 100)⟩,⟨⟨Z1058,(R Z5614 u100 100),Z1058,Z1058⟩,⟨Z2138,Z6588,Z2138,Z2138⟩,(R u127 Z3261 127),Z4716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4888 u72 72) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1480,(R Z5777 u100 100),Z1480,Z1480⟩,⟨(R Z2374 u38 38),(R Z6944 u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3639⟩,⟨⟨(R u65 Z452 65),Z5189,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5966 u68 68) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7424 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3882⟩,⟨⟨(R u15 Z732 15),Z5452,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6404 u92 92),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z3068,Z7743,Z3068,Z3068⟩,Z4468⟩,⟨⟨Z1096,Z5658,Z1096,Z1096⟩,⟨Z2189,(R Z6667 u118 118),Z2189,Z2189⟩,(R u127 Z3294 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5077,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1507 26),(R Z5822 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6999 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3710⟩,⟨⟨(R u79 Z551 79),Z5350,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,(R Z6015 u68 68),Z1789,Z1789⟩,⟨(R u63 Z2815 63),Z7581,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z753 79),(R Z5481 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2025,(R (R Z6488 u92 92) u118 118),Z2025,Z2025⟩,⟨(R u127 Z3163 127),Z7783,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4544⟩,⟨⟨(R u24 Z1192 24),Z5707,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2240,(R (R Z6774 u68 68) u83 83),Z2240,Z2240⟩,Z3359,(R (R Z4803 u72 72) u100 100)⟩⟩,⟨⟨⟨Z290,Z5101,Z290,Z290⟩,⟨Z1536,(R Z5842 u106 106),Z1536,Z1536⟩,⟨Z2502,(R Z7111 u92 92),Z2502,Z2502⟩,Z3756⟩,⟨⟨(R u15 Z634 15),(R Z5381 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1833,Z6079,Z1833,Z1833⟩,⟨(R u116 Z2891 116),(R Z7653 u92 92),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z4180⟩,⟨⟨(R u79 Z794 79),Z5505,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z2058 102),Z6543,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R Z3229 u118 118) u122 122),Z4648⟩,⟨⟨(R Z1287 u81 81),(R Z5734 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u76 Z2278 76),(R (R Z6825 u68 68) u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3501,(R (R Z4839 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4866 u72 72) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1395 26),(R Z5765 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2351,(R Z6870 u68 68),Z2351,Z2351⟩,Z3596⟩,⟨⟨Z375,Z5147,Z375,Z375⟩,⟨(R u24 Z1617 24),Z5865,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7154,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3848⟩,⟨⟨Z710,Z5432,Z710,Z710⟩,⟨(R u102 Z1954 102),(R Z6254 u83 83),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z3031 63),Z7701,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4360⟩,⟨⟨(R Z1071 u81 81),(R Z5633 u106 106),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u58 Z2142 58),Z6611,(R u58 Z2142 58),(R u58 Z2142 58)⟩,(R u63 Z3266 63),Z4732⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4892 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1491,(R Z5782 u100 100),Z1491,Z1491⟩,⟨(R u102 Z2383 102),(R Z6975 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3654⟩,⟨⟨(R u76 Z486 76),Z5315,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1712,(R (R Z5984 u68 68) u92 92),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z7434,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3922⟩,⟨⟨(R u15 Z741 15),(R Z5457 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1999,Z6423,Z1999,Z1999⟩,⟨(R u116 Z3114 116),(R Z7752 u118 118),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4492⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z5662,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2198,(R Z6695 u118 118),Z2198,Z2198⟩,(R u127 Z3298 127),(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5085,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1512 26),Z5827,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2454,Z7011,Z2454,Z2454⟩,Z3721⟩,⟨⟨(R u76 Z595 76),(R Z5366 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1812 u100 100),Z6031,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7633 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4048 u72 72)⟩,⟨⟨Z758,(R Z5489 u106 106),Z758,Z758⟩,⟨Z2030,Z6504,Z2030,Z2030⟩,⟨Z3177,Z7819,Z3177,Z3177⟩,(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R u24 Z1202 24),(R Z5712 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2244,(R (R Z6806 u68 68) u92 92),Z2244,Z2244⟩,Z3378,(R Z4809 u72 72)⟩⟩,⟨⟨⟨Z300,Z5124,Z300,Z300⟩,⟨Z1546,(R Z5846 u106 106),Z1546,Z1546⟩,⟨(R u49 Z2510 49),(R (R Z7116 u92 92) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3761⟩,⟨⟨(R u79 Z648 79),(R Z5398 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R Z6122 u92 92),Z1871,Z1871⟩,⟨(R u58 (R u49 Z2921 49) 58),(R (R Z7658 u92 92) u118 118),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,Z4268⟩,⟨⟨(R u84 (R u82 Z902 82) 84),Z5587,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6548,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u127 Z3248 127),(R Z4664 u106 106)⟩,⟨⟨(R u58 (R u26 Z1298 26) 58),Z5739,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2312,(R Z6832 u68 68),Z2312,Z2312⟩,Z3521,(R Z4848 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22086 ok22086)
