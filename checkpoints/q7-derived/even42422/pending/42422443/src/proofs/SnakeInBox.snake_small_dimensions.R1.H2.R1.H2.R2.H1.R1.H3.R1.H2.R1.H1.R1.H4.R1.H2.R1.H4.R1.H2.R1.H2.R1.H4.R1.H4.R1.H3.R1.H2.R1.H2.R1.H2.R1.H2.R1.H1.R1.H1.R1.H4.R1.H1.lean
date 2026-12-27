import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 103358120001572) (lf 57349)) (node (lf 2214830097) (lf 119857706909780) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 105564659515436) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 122606687223846) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84122371432583) (lf 3375457) (lf 91266713518118) (lf 84122371432583)) (node (lf 7046766601) (lf 102264245534736) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610195) (lf 864793388674187322) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 13087408144) (lf 7248412728) (lf 10805715081)) (node (lf 102816619585683) (lf 7896071238244798824472) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 138553498501216) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1099005860212703327) (lf 8255135803) (lf 8255135803))) (node (node (lf 720660063086346376) (lf 837769597188259894) (lf 990900775847329862) (lf 720660063086346376)) (node (lf 68723839311931) (lf 1008892084881096732) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 74774039224328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 6936723450620822208532) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1044938474622779428) (lf 1335431)) (node (lf 12953329809) (lf 1117012567442522202) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 9150512896649229615148) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1044957721042681906) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3260777) (lf 1044928579018293290) (lf 5033385995)) (node (lf 12550758539) (lf 138548129792016) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045589) (lf 9298167921729048674362) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 122609103142986) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 878304192119652376) (lf 882808888305942588) (lf 1220629)) (node (lf 31339772796967) (lf 1008889885857841176) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 9298167932724164952142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 882780298319003656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 1098993765584617552) (lf 14698111123)) (node (lf 139100906021037) (lf 8043555127638289121320) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 1004413777510744084) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 7453331363877431509012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 115454224498724) (lf 10000343173)) (node (lf 1368103) (lf 7084234350616960499728) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 9298239971626505338924) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 134148203995192) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279621) (lf 3252619) (lf 909824986633027634) (lf 10537279621)) (node (lf 11476983951) (lf 702645110390882328) (lf 11476983951) (lf 11476983951)) (node (lf 135804116164759) (lf 1135012667535818816) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 120952655151184) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 837759151358033948) (lf 9002983988851651575868) (lf 702645114753925252)) (node (lf 66524816023607) (lf 9150341751067296202780) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 9298167937122211463254) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 74772159856648) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12684861595) (lf 963875884313002048) (lf 1098993765584830546) (lf 12684861595)) (node (lf 4362575929) (lf 8265006128515753967656) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 122607492284452) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 945837291111841812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 134148204101668) (lf 11208302727)) (node (lf 22542605918217) (lf 9150341744470226436112) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618214931) (lf 7896134305132256542774) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584194641) (lf 909834883244310596) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301723143) (lf 3383707) (lf 103361341259832) (lf 5301723143)) (node (lf 7583834153) (lf 8043555118842196099096) (lf 7583834153) (lf 7583834153)) (node (lf 66526963769369) (lf 138552290541646) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554777) (lf 1098993765584617535) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31337759301641) (lf 878301994170105896) (lf 1044942872669454404) (lf 31337759301641)) (node (lf 94905178124558541550665770) (lf 837755298235498524) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 801715506838388744) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 1098953083654373384) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 16644595832) (lf 778267) (lf 778267)) (node (lf 1613893) (lf 8265105207707556298792) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 122610311200804) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 91263223513124) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 115454224302116) (lf 548869)) (node (lf 4362346521) (lf 131954482479188) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 8855301941074556616748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 1044957720237375526) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92918464454789) (lf 3490145) (lf 9002983976757023670310) (lf 92918464454789)) (node (lf 15570641062) (lf 8043645186436697161744) (lf 15570641062) (lf 15570641062)) (node (lf 51132995624981) (lf 123157785346106) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 122608834707526) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 107212048072720) (lf 1098993765584617528) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 9150449835259330035736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072629275) (lf 963883575726997582) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598971) (lf 666607514057605128) (lf 16980598971) (lf 16980598971))) (node (node (lf 972865490711134344) (lf 13087719478) (lf 9002956972751445442630) (lf 972865490711134344)) (node (lf 35738221912093) (lf 8265105201110486532124) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 81370236092436) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 846758097833099284) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597579) (lf 3260741) (lf 945863679390810148) (lf 1597579)) (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 1810635) (lf 1116987273641623596) (lf 1810635) (lf 1810635)) (node (lf 68727060930661) (lf 122608700391480) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1400971) (lf 3195245) (lf 972870985248866346) (lf 1400971)) (node (lf 1417261) (lf 1080943082922999824) (lf 1417261) (lf 1417261)) (node (lf 48934106587207) (lf 117660629778496) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 1004421477716131914) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980732527781374738436) (lf 107212584943640) (lf 909830484191166524) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 9150548914451132366872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 1080983764853276756) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 990866690986508296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 1098997064119550032) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 100066832859176) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1004418175557320724) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 846758101054357524) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 7248412708) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 9150269686876188377104) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 9297996782744185028662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 891816086688284732) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286289) (lf 3449251) (lf 990889780731052082) (lf 1286289)) (node (lf 11409866894) (lf 7084306412609045069848) (lf 11409866894) (lf 11409866894)) (node (lf 9076798002144061472918) (lf 9298140903429819285568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 7248535632) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 89620667334684) (lf 9003056046445689634876) (lf 5838921751)) (node (lf 35737953443865) (lf 8043555121041219354652) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 9298167939321234718810) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 846751502105542664) (lf 1007735) (lf 1007735))) (node (node (lf 12684894365) (lf 1135012670153392192) (lf 1099005860212736104) (lf 12684894365)) (node (lf 140750441906336) (lf 113260972589096) (lf 140750441906336) (lf 140750441906336)) (node (lf 16443580645) (lf 107758515421220) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 81371108868116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 972868784883171366) (lf 11208417415)) (node (lf 7046766631) (lf 94567664025616) (lf 7046766631) (lf 7046766631)) (node (lf 102158438020455122562727954) (lf 1008906378532257846) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 122608700489796) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892722831) (lf 3506559) (lf 945863679390810168) (lf 13892722831)) (node (lf 1369155862324903952) (lf 9297933715856727310360) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 12691900407449987498008) (lf 16107044948) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905641238745) (lf 1044953867785855064) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 48932092846089) (lf 13087604776) (lf 8117513256112264724548) (lf 48932092846089)) (node (lf 103916399583387) (lf 864776895999770652) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1004410478170505224) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 1044909887589253128) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 963883580894396494) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 9150666016837537234984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 14966161444) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 1044926379994693668) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7248216100) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1080981569252753494) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 11543412780) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 1004411579963850794) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 684626317392527492) (lf 3195235) (lf 846770193803214890) (lf 684626317392527492)) (node (lf 15570641032) (lf 9298023783451228373008) (lf 15570641032) (lf 15570641032)) (node (lf 51133264076869) (lf 1008908577555513402) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 1004421477447696454) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 1098997064119550008) (lf 12013707411)) (node (lf 16443220117) (lf 119856968712216) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 666607517010395144) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 107214598209590) (lf 111057922818122) (lf 6107144219)) (node (lf 11658900736126696767532) (lf 9150593952646429409308) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 106994141370981130044981282) (lf 1004400583371014164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 81369229623316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1098986069003108388) (lf 1089541)) (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 8265123224305089069100) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749317144620) (lf 6375997496) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3342701) (lf 972875381952938034) (lf 13624369291)) (node (lf 33538124898341) (lf 9150548910053085855760) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151126) (lf 136352327729216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 1044957722653294666) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187332) (lf 1008913529116033048) (lf 990895278289190972) (lf 10182981046451145187332)) (node (lf 135801968418983) (lf 9150593950447406153752) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1135030259721961556) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 747672308692598792) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478020867438799962132) (lf 1008913531397734458) (lf 127550597431376) (lf 10478020867438799962132)) (node (lf 12684992669) (lf 7084387486198430908456) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 1044916484390510612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 7969876226739257507860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3260753) (lf 1098993765584617508) (lf 2617319431)) (node (lf 15503532199) (lf 85771570872336) (lf 15503532199) (lf 15503532199)) (node (lf 62128917192721) (lf 8265006136212335362102) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 945859282216828988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1417349) (lf 3219847) (lf 9003056040948131495986) (lf 1417349)) (node (lf 130853293572238) (lf 9150341748868272947224) (lf 130853293572238) (lf 130853293572238)) (node (lf 66526426882133) (lf 9298239982621621616704) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 972892974609006674) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429659287) (lf 981891931620196380) (lf 9002902928456405270596) (lf 14429659287)) (node (lf 11511308769138242404392) (lf 9297933718055750565916) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 139103322218653) (lf 14965792804) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 7748515291257270468616) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 14362001443) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 123156577386536) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 111057050353700) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3391835) (lf 7969840207837843128358) (lf 1122313)) (node (lf 3825541157) (lf 6863008529720864587792) (lf 3825541157) (lf 3825541157)) (node (lf 133605092909203) (lf 8043744286519220420662) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181843688) (lf 1004421477313478724) (lf 17181843688) (lf 17181843688))) (node (node (lf 13892706439) (lf 734172510832263184) (lf 108857020432440) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 8855256894083166552088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136904298930329) (lf 131955757547606) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284696) (lf 1099000919121363032) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107210760) (lf 1116999921246863400) (lf 8560262135479863541828) (lf 84628054252200188107210760)) (node (lf 846779546229620890) (lf 117658213859356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106389051217826615441096736) (lf 1004413776705437704) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034801) (lf 882786895388770324) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 100067101294636) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1004400584578973734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 882798990016725028) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 909830483788398628) (lf 1335429)) (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 14698537163) (lf 131952938975276) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 1004411580500721714) (lf 1925227) (lf 1925227))) (node (node (lf 756688309946753156) (lf 3342691) (lf 8117450191423830261802) (lf 756688309946753156)) (node (lf 12550774955) (lf 119856431841296) (lf 12550774955) (lf 12550774955)) (node (lf 48933972254741) (lf 9150548933142830039098) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 108858899685446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 882808886426894396) (lf 12013756563)) (node (lf 16376021140) (lf 138548666662936) (lf 16376021140) (lf 16376021140)) (node (lf 138003407855771) (lf 9150566958536455831630) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 747672307484622856) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 9003002010946742485066) (lf 10537361547)) (node (lf 106115557187741) (lf 7084324435803647606824) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 1004410478975811604) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1044916484390191124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 108858899480612) (lf 2483200005)) (node (lf 10773348923201055662114) (lf 5756068777307456864272) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100949364644900102929465358) (lf 8855446056262632734764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 122610042732600) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 3178869) (lf 7969876243231931924530) (lf 1187979)) (node (lf 7315365933) (lf 9150666003643397701648) (lf 7315365933) (lf 7315365933)) (node (lf 119311441748119) (lf 981890277923520576) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130803) (lf 115455096930384) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657349) (lf 878294296783290396) (lf 945859283089244220) (lf 86321931657349)) (node (lf 135252212498582) (lf 6862945485923151052828) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725718556701) (lf 9150566962934502342742) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 765686710691774472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020038606868) (lf 1135014320964337722) (lf 8560262143176444936274) (lf 10478164998020038606868)) (node (lf 532543) (lf 105564391079976) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1098959680724262932) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 7748524305053594992660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 1098997064119549988) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 7600815242275805528080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 103361341284412) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973579) (lf 3441021) (lf 103359462211640) (lf 1140973579)) (node (lf 4362444817) (lf 94568200896536) (lf 4362444817) (lf 4362444817)) (node (lf 66526426882073) (lf 119860592590926) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 1044950569250971730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 9002920942854914785348) (lf 14429642887)) (node (lf 33539064487979) (lf 8855256896282189807644) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004384089891045384) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 972852292208951304) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 15033720928) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 8265069178910537269288) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122609640030244) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 9003001981259928535060) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3244381) (lf 909818389563260966) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 8855256889685120040976) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970752647314) (lf 9150593966940080570422) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896979) (lf 1044957722250641476) (lf 7986896979) (lf 7986896979))) (node (node (lf 5435957263) (lf 837759150552727568) (lf 115454224498744) (lf 5435957263)) (node (lf 16308953267) (lf 8043618169236979400728) (lf 16308953267) (lf 16308953267)) (node (lf 136354006220952) (lf 136354072559706) (lf 136354006220952) (lf 136354006220952)) (node (lf 2056315) (lf 122610311331932) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 13087637548) (lf 9003002007648207601732) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 136349911810076) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890961569) (lf 1004421473286946824) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969217) (lf 990873288056274964) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 1135020366734786638) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 9150404810258172526636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 1004410480183771174) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277107) (lf 93465736462372) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 107756703383588) (lf 90117)) (node (lf 4362346525) (lf 119859854393428) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 7600923344060025405484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 1004418176765280294) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92918464454791) (lf 3408225) (lf 1098969576328790054) (lf 92918464454791)) (node (lf 57728185999369) (lf 8855274904083629555728) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933972369429) (lf 8265006138411358617658) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 927831143100301328) (lf 134148203872312) (lf 87970662170760)) (node (lf 133603213631667) (lf 8043645190834743672856) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978131) (lf 136355548954736) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599027) (lf 1099005867393450088) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969714099905612644488) (lf 878304194132918326) (lf 108858899562566) (lf 7969714099905612644488)) (node (lf 33539064438813) (lf 1116978477548601372) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564909216) (lf 122604674187272) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050817) (lf 7969741118750436147220) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597575) (lf 3178821) (lf 103361341259812) (lf 1597575)) (node (lf 15100813457) (lf 1135026963804553306) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 981879282807242796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 122607492759602) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3309929) (lf 93465736773674) (lf 5033517067)) (node (lf 15772115115) (lf 963849490866536464) (lf 15772115115) (lf 15772115115)) (node (lf 64327135043605) (lf 9298276008120105762874) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 945866978798223434) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944596496389) (lf 878307490654584856) (lf 9002893916859104002108) (lf 15944596496389)) (node (lf 31339772796951) (lf 1116976278525345816) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 981902372551442516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 74772159692808) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 990910671452045392) (lf 12550627467)) (node (lf 139100906021021) (lf 8264916056523206393896) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 81370236452884) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 846758099175309332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 118753162035236) (lf 13221568645)) (node (lf 56628540153895) (lf 83572547584016) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998051014) (lf 102266795671606) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974511) (lf 134155384815672) (lf 1974511) (lf 1974511))) (node (node (lf 11611021445) (lf 3375481) (lf 9002920932959310135346) (lf 11611021445)) (node (lf 16040419495) (lf 9150287705672744402968) (lf 16040419495) (lf 16040419495)) (node (lf 9076798002144061571270) (lf 8043744292016778559552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 122610311200848) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 10940022812) (lf 8560280145480326545468) (lf 1237015)) (node (lf 31339772715033) (lf 9297915703657241051164) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 9298276023513268551766) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 972852292208754696) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719730843) (lf 1008911880586788928) (lf 9003002018643323879512) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 8855301938875533361192) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 6375800868) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 972858889278717972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 801731998506172454) (lf 13355786375)) (node (lf 57727112241189) (lf 9297915697060171284496) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 8855364996966898057270) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584161873) (lf 1004413780731969604) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731956875) (lf 3408255) (lf 1098981670956531768) (lf 9731956875)) (node (lf 7583637521) (lf 8264916047727113371672) (lf 7583637521) (lf 7583637521)) (node (lf 12691900407449987498068) (lf 14362001492) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775456473) (lf 1099000918718709842) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 31337759285257) (lf 878304193193394216) (lf 107759387934788) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1004400582565707784) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 9002956938666584981512) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 16913031292) (lf 778263) (lf 778263)) (node (lf 1459221260487139394) (lf 8855419032465845207080) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911047) (lf 127550328922148) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 846767993437601828) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 118753161838628) (lf 90119)) (node (lf 6509830169) (lf 136352529055828) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 9150449846254446313516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 122606687453222) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001325701) (lf 3514795) (lf 1098969576329019430) (lf 92919001325701)) (node (lf 127554691580040) (lf 8265006115321614434320) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158341) (lf 131953878499386) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 945864779774967878) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 963859940119330832) (lf 990910671452045368) (lf 5570453523)) (node (lf 12685041813) (lf 113259898847256) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357961242) (lf 981897974504915022) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 666607515399782408) (lf 16846315739) (lf 16846315739))) (node (node (lf 972865490711117960) (lf 927841589735833654) (lf 1098987168515063878) (lf 972865490711117960)) (node (lf 68723839311917) (lf 8265123215508996046876) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 122605478903828) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 882786895388934164) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335443) (lf 3293509) (lf 972885277557686308) (lf 1335443)) (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 1810629) (lf 1135001672419541036) (lf 1810629) (lf 1810629)) (node (lf 68727060930605) (lf 108858027065400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1663115) (lf 3244397) (lf 1044928579286925354) (lf 1663115)) (node (lf 3020251173) (lf 1116971880478834704) (lf 3020251173) (lf 3020251173)) (node (lf 65426781003847) (lf 119859653066816) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114405) (lf 990902975072010314) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046451145187346) (lf 963859940656201752) (lf 7969903270327254335548) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 9298122867041077215256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1117012562409111636) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 1044909887320260616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 981886984287633466) (lf 1044956066809086032) (lf 1286173)) (node (lf 106115557073053) (lf 819747496795750440) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990851) (lf 1004421474092253204) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7305793440084505690132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3178833) (lf 134148203872292) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 105565330604086) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958119) (lf 1004411581171810364) (lf 1958119) (lf 1958119))) (node (node (lf 1417361) (lf 3506553) (lf 1044932977064804402) (lf 1417361)) (node (lf 15973302438) (lf 92369177608216) (lf 15973302438) (lf 15973302438)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 134148203872319) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 963859940924637212) (lf 891820483728162884) (lf 10268893331)) (node (lf 66524816023593) (lf 8264916049926136627228) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 9150666047623862812768) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 7969840191345168711688) (lf 1007711) (lf 1007711))) (node (node (lf 121508719763613) (lf 13826023502) (lf 121508719763613) (lf 121508719763613)) (node (lf 140750441906336) (lf 11274977320) (lf 140750441906336) (lf 140750441906336)) (node (lf 15638241477) (lf 122608700391460) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 1098959680724140052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3227993) (lf 1044926379994841126) (lf 13355901063)) (node (lf 31338833174537) (lf 774698306382430224) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222074355730) (lf 1080963973643927606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175186152) (lf 945863680263340100) (lf 16175186152) (lf 16175186152))) (node (node (lf 1171595) (lf 3539327) (lf 972885277557686328) (lf 1171595)) (node (lf 1369155863667081232) (lf 7084369463003828371480) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 136904298930391) (lf 16643981396) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 1044957723592818776) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84626873552489231146975240) (lf 927848736896958504) (lf 945863681135755332) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 8265006121918684200988) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800657) (lf 891787499385962504) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067569) (lf 765693303332306964) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 9298239969427482083368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 134148203995172) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 91266713174052) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 134148203675684) (lf 1106053)) (node (lf 10805813401) (lf 1080981571400237142) (lf 10805813401) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 117659287601196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117020816129425576) (lf 909820589593149482) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756683911430455428) (lf 3228003) (lf 846770195682263082) (lf 756683911430455428)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 64327672078421) (lf 1135009369000935482) (lf 64327672078421) (lf 64327672078421)) (node (lf 9224480056519836713138) (lf 990900776048754758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 1098999263142838328) (lf 14161191059)) (node (lf 12617924756) (lf 123155503644696) (lf 12617924756) (lf 12617924756)) (node (lf 138003542139083) (lf 8855401038958056620110) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 7748299118475156291592) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 963877534855512118) (lf 1098989367538090058) (lf 3959644179)) (node (lf 11658900736126696652828) (lf 9298167905236374257692) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1892581) (lf 81370236256276) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 945837291111645204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 108857020432420) (lf 1409359877)) (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 61028331806791) (lf 8855419034664868462636) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788193594314407980) (lf 14965932088) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3285391) (lf 1098976173398360114) (lf 13624500363)) (node (lf 59926403964965) (lf 9298140877041540218896) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215052822) (lf 138551351017536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 111057922941002) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 1080971123154092056) (lf 1044938474622943292) (lf 86321931657363)) (node (lf 100617260679318) (lf 9150666008041444212760) (lf 100617260679318) (lf 100617260679318)) (node (lf 68725987057749) (lf 1117024657037197396) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245757) (lf 8560036922513145774088) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164982626875818004) (lf 1080966176089964602) (lf 1099005860212703312) (lf 10478164982626875818004)) (node (lf 16980091053) (lf 102265856147496) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 1044957719029415956) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8117450179329202356244) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 990910671452045348) (lf 4764803079)) (node (lf 100616656707719) (lf 6346436645261274316816) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756686) (lf 8855301946572114755638) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211053) (lf 1004418178241675324) (lf 7584211053) (lf 7584211053))) (node (node (lf 1417373) (lf 3375485) (lf 1098976173398786098) (lf 1417373)) (node (lf 4362444841) (lf 6715389545532692463640) (lf 4362444841) (lf 4362444841)) (node (lf 48934106603545) (lf 9298276011418640646208) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926621024345) (lf 1004421478253002834) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 909834882237677636) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 7084369465202851627036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353181) (lf 122606687084582) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 7969876220142187741192) (lf 2105591) (lf 2105591))) (node (node (lf 14832607389) (lf 14362894422) (lf 14832607389) (lf 14832607389)) (node (lf 581699) (lf 131952670539816) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 122609103093796) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 8117540251321749930004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541129293831) (lf 3440987) (lf 846767996659007526) (lf 22541129293831)) (node (lf 2751766537) (lf 7084369458605781860368) (lf 2751766537) (lf 2751766537)) (node (lf 1089990970954113218) (lf 8265105215404137693238) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 990899676537126980) (lf 1990771) (lf 1990771))) (node (node (lf 1695887) (lf 878294295977984016) (lf 972886377069330488) (lf 1695887)) (node (lf 11289920815357025861650) (lf 9150404799263056248856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354476007638) (lf 136353804124246) (lf 136354476007638) (lf 136354476007638)) (node (lf 1121531563521933528) (lf 1044956066809110620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84122774184073) (lf 878301994438541356) (lf 972885278900027460) (lf 84122774184073)) (node (lf 1126003273486450858) (lf 119857237147676) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 106390194929471084095537184) (lf 74773166686216) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 81369229459476) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 7600878308063751618604) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 122606687027238) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326257) (lf 891806189405683748) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 103359462211620) (lf 1597573)) (node (lf 10805780625) (lf 1008926176385433690) (lf 10805780625) (lf 10805780625)) (node (lf 15772278987) (lf 136350985551916) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 1004413779524010034) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3178857) (lf 9002893906963499352106) (lf 1138699)) (node (lf 11611234443) (lf 123154966773776) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610133) (lf 8855419042361449857082) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 122608834936902) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 7748515319844572790844) (lf 14161240211)) (node (lf 134153036513428) (lf 7896134288639582126104) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675210) (lf 9298140911126400680014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019261) (lf 765686706262540296) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 990907372917112912) (lf 12550643867)) (node (lf 12685107373) (lf 94569274638376) (lf 12685107373) (lf 12685107373)) (node (lf 1876131) (lf 891794096455729172) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 81371108671508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 1098987168514752548) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 6198790635077291409424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929432590) (lf 9150593961442522431532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 127550328922168) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611119755) (lf 3277173) (lf 882803390747803698) (lf 11611119755)) (node (lf 59927477723173) (lf 9298239956233342550032) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415303) (lf 1008911876090396736) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 122609640030288) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 878296495806578716) (lf 9002956967253887303740) (lf 10537345173)) (node (lf 1107986125593821334) (lf 7084306414808068325404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492374438441861204) (lf 9298140915524447191126) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606975708) (lf 9002812823478508863496) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164998020239958036) (lf 12886237248) (lf 972892975481421906) (lf 10478164998020239958036)) (node (lf 516155) (lf 864783493069537320) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1099000914557960212) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 9002902902068126203924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 120953527566372) (lf 4765048839)) (node (lf 1384489) (lf 756683907872915472) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 131953610063926) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 103361341546556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973575) (lf 3506557) (lf 972880879511109688) (lf 1140973575)) (node (lf 7583834157) (lf 7600833261072361553944) (lf 7583834157) (lf 7583834157)) (node (lf 66526963769429) (lf 123159127523406) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 1044957723190165586) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 945863679390908484) (lf 14429905047)) (node (lf 32439015923739) (lf 9150404801462079504412) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 74773166325768) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 990866690986868744) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 15033983072) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 8855364989270316662824) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 118753631862820) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 1044916484659019796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 945847186716491814) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 9150666024534118629430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 107759388057668) (lf 8255332435) (lf 8255332435))) (node (node (lf 5435957257) (lf 878304191582781456) (lf 118753162035256) (lf 5435957257)) (node (lf 12550824083) (lf 9150422813661565763608) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570648) (lf 138553095848026) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615707) (lf 1099000919389798492) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307817394325) (lf 107213927120940) (lf 1044942872938086468) (lf 119307817394325)) (node (lf 1548349) (lf 138548935098396) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 990866691188293640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 81371108507668) (lf 8657838145) (lf 8657838145))) (node (node (lf 999887088542466190) (lf 1135020368882270286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12027736550504384708614) (lf 7084387488397454164012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 1004411579695415334) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309875) (lf 1098971775351734308) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 108856349229092) (lf 155653)) (node (lf 6509830173) (lf 123158389325908) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 864785692092792876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 1004421475300212774) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92919001325703) (lf 3440993) (lf 7969939287029645459494) (lf 92919001325703)) (node (lf 128104447402121) (lf 105562780467216) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 9150449853951027707962) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 927848735286345744) (lf 972892974139195448) (lf 1204243)) (node (lf 133602945163411) (lf 8265006119719660945432) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 138554572243056) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 134148204101727) (lf 16980599019) (lf 16980599019))) (node (node (lf 972865490711134356) (lf 878307492667850806) (lf 1098987168514834502) (lf 972865490711134356)) (node (lf 68723570860077) (lf 1134992876326518812) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 1098953083654496264) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 765693307761541140) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1098981670956531748) (lf 1204363)) (node (lf 15101075617) (lf 1135026965952036954) (lf 15101075617) (lf 15101075617)) (node (lf 14832722117) (lf 1008900880974118956) (lf 14832722117) (lf 14832722117)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 3342697) (lf 1098971775352045610) (lf 1171595)) (node (lf 15771984011) (lf 981863889644453904) (lf 15771984011) (lf 15771984011)) (node (lf 102762974726248130400632852) (lf 113262583201856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114419) (lf 1004418179181199434) (lf 16712114419) (lf 16712114419))) (node (node (lf 46731190542357) (lf 13087473688) (lf 7969885255928744820796) (lf 46731190542357)) (node (lf 30239992635415) (lf 8043744270026546003992) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1008923970718318676) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 945830694041714696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 102265520816186) (lf 1044953867785797712) (lf 14698111115)) (node (lf 12953559213) (lf 8855211866882985787432) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 122605479264276) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 7748479269057321205780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3457359) (lf 120952453726244) (lf 1220741)) (node (lf 10846928731713944436742) (lf 8264825971336519286800) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1071978770998050958) (lf 8043618185729653817398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 882808887433527356) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187973) (lf 3408249) (lf 945853783786258482) (lf 1187973)) (node (lf 16040419471) (lf 9297861658262689251352) (lf 16040419471) (lf 16040419471)) (node (lf 8191327264458147414166) (lf 8265105220901695832128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 127550328922192) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 13087506460) (lf 990895279363031100) (lf 3691192343)) (node (lf 66524279136297) (lf 7084324429206577840156) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 8855446081551400173658) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 1044909887320424456) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10805813397) (lf 1008913531800387648) (lf 1044953868054364248) (lf 10805813397)) (node (lf 12953551008) (lf 9150449844055423057960) (lf 12953551008) (lf 12953551008)) (node (lf 7852564517) (lf 14965735460) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 990873288056635412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 9002812839971183280166) (lf 11208351879)) (node (lf 3825541159) (lf 6715389541134645952528) (lf 3825541159) (lf 3825541159)) (node (lf 102157552558725185994768402) (lf 963870381587464246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 107757508788287) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956871) (lf 3441023) (lf 891820483057057848) (lf 9731956871)) (node (lf 7583834129) (lf 8855211858086892765208) (lf 7583834129) (lf 7583834129)) (node (lf 12691792317210438565912) (lf 14630469716) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303956283625) (lf 990910671653404760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48929945329673) (lf 11274616867) (lf 1098986069003206724) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 9150422815860589019164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 122604673761288) (lf 1827031) (lf 1827031)) (node (lf 1153058960071049438) (lf 8117540244724680163336) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 86441664369572614215221262) (lf 113260637093966) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459212463387459588) (lf 8855446054063609479208) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911015) (lf 127558314950692) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 91264834125860) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 120952453529636) (lf 155655)) (node (lf 4362346513) (lf 1008923975214694486) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1099000915765919782) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 92919001391241) (lf 3539297) (lf 972870983906426922) (lf 92919001391241)) (node (lf 127554691580040) (lf 8855301925681393827856) (lf 127554691580040) (lf 127554691580040)) (node (lf 46734814781461) (lf 136351925076026) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1004418178912763974) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 1044953867785797688) (lf 10134659219)) (node (lf 16443220147) (lf 10201235480) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439179) (lf 1008919572671791182) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 6936642379230459625480) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 927848737836482614) (lf 990902974870585418) (lf 1269787)) (node (lf 68723839311901) (lf 9298140883638609985564) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 1004393986301149204) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 891794094777892884) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3342661) (lf 990899676335603748) (lf 1597587)) (node (lf 352291) (lf 1135030262339436640) (lf 352291) (lf 352291)) (node (lf 14765605060) (lf 8265105209906579554348) (lf 14765605060) (lf 14765605060)) (node (lf 13429788193594314408036) (lf 122608834625592) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3260781) (lf 1098971775352274986) (lf 11476787339)) (node (lf 4094009387) (lf 1134986279256752144) (lf 4094009387) (lf 4094009387)) (node (lf 47834326425623) (lf 123158187999296) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 1004423676739420234) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 963877532842246168) (lf 909830486070214716) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 9298140881439586730008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 1135026961187029076) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 74774038741000) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 981891933633462330) (lf 120953527566416) (lf 51129237069845)) (node (lf 139101174472877) (lf 8264961092519480180776) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990819) (lf 990873288258060308) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 882786896194338836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 972892974139195428) (lf 1006706695)) (node (lf 12282306727) (lf 6715317483540607893520) (lf 12282306727) (lf 12282306727)) (node (lf 53331750412305) (lf 864791189650931766) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958095) (lf 1004413780195098684) (lf 1958095) (lf 1958095))) (node (node (lf 11611119749) (lf 3539321) (lf 97863783284786) (lf 11611119749)) (node (lf 15973302414) (lf 8264898033328603856920) (lf 15973302414) (lf 15973302414)) (node (lf 1777753) (lf 9298167925027583557696) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 134148203995216) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 7969885260326791331908) (lf 10268893319)) (node (lf 66524816023577) (lf 8855211860285916020764) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980386013) (lf 9298240000213807661152) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 846751503984590856) (lf 974943) (lf 974943))) (node (node (lf 12684861589) (lf 1335380) (lf 12684861589) (lf 12684861589)) (node (lf 17181450400) (lf 117659019165736) (lf 17181450400) (lf 17181450400)) (node (lf 16443547845) (lf 108858027065380) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 7969939277134040809492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 91266713321510) (lf 13356032135)) (node (lf 57728185999399) (lf 8855211853688846254096) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 1116992771199762486) (lf 133605361377491) (lf 133605361377491)) (node (lf 17181843694) (lf 1004418178778546244) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892706443) (lf 117658683621443) (lf 107759387836472) (lf 13892706443)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 119861129461846) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445854497302812360920) (lf 118754504335448) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054144109948558278664) (lf 1008913530189774888) (lf 9002956971651933814852) (lf 84628054144109948558278664)) (node (lf 102816351084699) (lf 9150449837458353291292) (lf 102816351084699) (lf 102816351084699)) (node (lf 70925010313297) (lf 1004411577682149384) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067553) (lf 81367618846740) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 981897979403911246) (lf 1826977) (lf 1826977)) (node (lf 125357547602052) (lf 6863008545114027376684) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 134155384815652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 93462246801444) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 882808885621522468) (lf 1138821)) (node (lf 10805813393) (lf 1117010368419266646) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 119858310889516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621465768) (lf 1044928579018416170) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 756688309476966532) (lf 3260771) (lf 882798990822244394) (lf 756688309476966532)) (node (lf 10994736873683535806474) (lf 9664364560) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 51133264076821) (lf 8043744288718243676218) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 1004423676470984774) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1080953530431176720) (lf 127550597431352) (lf 12013723795)) (node (lf 16376103090) (lf 131951596797976) (lf 16376103090) (lf 16376103090)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 666607518889443336) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 981891933365026870) (lf 8117513259410799607882) (lf 6107389979)) (node (lf 12953559227) (lf 9298275991627431346204) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 122605479067668) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 972858889278521364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 972886377069330468) (lf 2483101701)) (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 9150566939844758159404) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590572) (lf 115455096930360) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537279627) (lf 3457393) (lf 846774591849726002) (lf 10537279627)) (node (lf 4094009381) (lf 8855446040869469945872) (lf 4094009381) (lf 4094009381)) (node (lf 119311441748167) (lf 7896134310629814681664) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 1098989367538212938) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 1116999920173121560) (lf 103361341423676) (lf 10268876947)) (node (lf 135252212596902) (lf 9298275989428408090648) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332555767837) (lf 1135043453861691476) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 747672312182259720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 1080971125435793466) (lf 134148204101712) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 8855274917277769089064) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 81371108990996) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 882786898073387028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 1044953867785797668) (lf 2617368583)) (node (lf 127005875314855) (lf 7084306408210998558736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513262256791076880) (lf 9150449851752004452406) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211049) (lf 1004421476776607804) (lf 7584211049) (lf 7584211049))) (node (node (lf 774704907479498884) (lf 3391869) (lf 882808885621522488) (lf 774704907479498884)) (node (lf 3020234769) (lf 6862963498122637312024) (lf 3020234769) (lf 3020234769)) (node (lf 66526963769431) (lf 13825114190) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 990907373118521426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 7969903274725300846660) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 100066027552796) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1135030266232520860) (lf 127558314950719) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 882780301003620360) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 14631067738) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 136350717116456) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 6375997476) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 972858890620960788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3539291) (lf 882796791798988838) (lf 22541666230281)) (node (lf 7046766629) (lf 100065222246416) (lf 7046766629) (lf 7046766629)) (node (lf 981902380672499858) (lf 9298140897932261146678) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 1004423676336767044) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 774708755769425936) (lf 111056043720760) (lf 1187857)) (node (lf 12550856883) (lf 102264782405656) (lf 12550856883) (lf 12550856883)) (node (lf 123159866687640) (lf 123159932829786) (lf 123159866687640) (lf 123159866687640)) (node (lf 1153058410315186392) (lf 1044957723861254236) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 119307280507029) (lf 878304193461829676) (lf 9002983993249698086980) (lf 119307280507029)) (node (lf 1126003273486450842) (lf 123155772080156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106390194929471084095471648) (lf 945830694914506760) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 945837291111481364) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 7896026213243641315372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108807751488355205487820840) (lf 1004406082137194534) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 93463857414180) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 972880879511109668) (lf 1138823)) (node (lf 12953329817) (lf 1080983768276009050) (lf 12953329817) (lf 12953329817)) (node (lf 15772377291) (lf 138550008840236) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 122607492530226) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3211625) (lf 7969885246033140170794) (lf 2885804043)) (node (lf 15772000427) (lf 131951059927056) (lf 15772000427) (lf 15772000427)) (node (lf 64327672045637) (lf 8855446063959214129210) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681444) (lf 1099000917913403462) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 878296495538143256) (lf 7969876248729490063420) (lf 14161436819)) (node (lf 16376103060) (lf 963853888913047576) (lf 16376103060) (lf 16376103060)) (node (lf 8191345281055680184474) (lf 8855446074954330406990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 74770549080072) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 12483584058) (lf 1044950569250865232) (lf 14698127515)) (node (lf 12685107357) (lf 774711500521963560) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1004411578487455764) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 1098959680723943444) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 111056043720740) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 6346364587667236257808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 9298167914032467279916) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 127558314950712) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286283) (lf 3309941) (lf 9002893911361545863218) (lf 1286283)) (node (lf 12684992683) (lf 7084252369413516525592) (lf 12684992683) (lf 12684992683)) (node (lf 119311441649815) (lf 1080969471202066496) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 118753631862864) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 819744752848519196) (lf 8560262131081817030716) (lf 10268876933)) (node (lf 35737953558569) (lf 92369446043676) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839366271999406669852) (lf 8855446079352376918102) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975676) (lf 846751500763332616) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361557) (lf 12885450816) (lf 9002984000946279481426) (lf 10537361557)) (node (lf 516151) (lf 7896071247040891846696) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 122606686879780) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 7748542319452104507412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 1098999263142838308) (lf 9597689991)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 2751782949) (lf 2751782949)) (node (lf 63227757764691) (lf 136351656640566) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584194665) (lf 891820484734795844) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301739535) (lf 3539325) (lf 990895278289027128) (lf 5301739535)) (node (lf 7583670289) (lf 774702704428941336) (lf 7583670289) (lf 7583670289)) (node (lf 53332287332377) (lf 131955220676686) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955257345633878072) (lf 115455969452114) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7896026202252887867526) (lf 1135014318951071772) (lf 972885277557784644) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 9297978754052024352796) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 122604673597448) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 1044909887320621064) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 16107462768) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 1080956277062533160) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 122610042732580) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9003056024455457079316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098951421958) (lf 3293533) (lf 990883183661285414) (lf 9740061028098951421958)) (node (lf 3825541129) (lf 9297978747454954586128) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076883) (lf 9298239977124063477814) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255332403) (lf 122608700719172) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389081661512728584) (lf 864780748316999696) (lf 120952453726264) (lf 10035389081661512728584)) (node (lf 16308986035) (lf 9297996766251510611992) (lf 16308986035) (lf 16308986035)) (node (lf 136354476007576) (lf 131956428636256) (lf 136354476007576) (lf 136354476007576)) (node (lf 8389615675) (lf 127550597431391) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280490633) (lf 981891932693938220) (lf 1098986069003436100) (lf 119307280490633)) (node (lf 35738222026797) (lf 7896134290838605381660) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976714764448) (lf 1004423672310235144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050873) (lf 1098959680723779604) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 117658683621460) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 102266124582956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 1004413778718703654) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326259) (lf 97861903990820) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 5369167908) (lf 286725)) (node (lf 2214797329) (lf 131952334995540) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 8265006130714777223212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 1004423674323501094) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84122371432581) (lf 3473761) (lf 8560262118987189125158) (lf 84122371432581)) (node (lf 11342758024) (lf 864770298930003984) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045651) (lf 119859250413626) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 108858027147334) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 89619862028304) (lf 990907372917112888) (lf 3422724115)) (node (lf 133603213598867) (lf 8855301930079440338968) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 138555109113976) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 134155384815724) (lf 16980599003) (lf 16980599003))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 7969939304621831503942) (lf 972861642219094152)) (node (lf 68723570860061) (lf 8043744272225569259548) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1099000913752653832) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 9002812830075578630164) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3227973) (lf 107757508788260) (lf 1335435)) (node (lf 8265006124671490523280) (lf 1080987066810892384) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1663173) (lf 1080958476085788716) (lf 1663173) (lf 1663173)) (node (lf 1126030764498567338) (lf 122608163455032) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1269899) (lf 3178861) (lf 8560262121186212380714) (lf 1269899)) (node (lf 8633913990596238000266) (lf 1008885487811330064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761367) (lf 12885590080) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 972888576562495562) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 927848735823216664) (lf 891816087560699964) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 8265105198911463276568) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 1008926169741606996) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 972852292208590856) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 963872585778118714) (lf 118754504278096) (lf 14698373275)) (node (lf 12953559197) (lf 7084369471799921393704) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 945837291984273428) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 8560136008302017871892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3490127) (lf 127550328799268) (lf 1613957)) (node (lf 10847144912192706764834) (lf 8855121781696298680336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1071978770998018190) (lf 8855274924974350483510) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958123) (lf 1004410481660166204) (lf 1958123) (lf 1958123))) (node (node (lf 11611119761) (lf 3424633) (lf 972875381953134642) (lf 11611119761)) (node (lf 16040386703) (lf 6715371531134182948888) (lf 16040386703) (lf 16040386703)) (node (lf 9076798002144061571222) (lf 8265123235300205346880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 127558314950736) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 1044938474891575356) (lf 5838675991)) (node (lf 66524279136281) (lf 94568469331996) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 9150593986731289870426) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 74774038904840) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 1116999922857476160) (lf 1098997064119713880) (lf 121506840682645)) (node (lf 17181450428) (lf 9298023796645367906344) (lf 17181450428) (lf 17181450428)) (node (lf 6778560549) (lf 103360468844580) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1044916484390387732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 91264834273318) (lf 13355835527)) (node (lf 2751782921) (lf 7084324422609508073488) (lf 2751782921) (lf 2751782921)) (node (lf 102158438002440724053245970) (lf 981884780365381686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 107758515519556) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187983) (lf 3473791) (lf 107757508788280) (lf 1187983)) (node (lf 1369155863667114024) (lf 9150359763266782461976) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 12691900403601495457816) (lf 15033172052) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141303956283609) (lf 1004423677678944344) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846101) (lf 11275624488) (lf 7969939303522319876164) (lf 48932092846101)) (node (lf 103916399648939) (lf 105563585773596) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 882780300131205128) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 972852293551194120) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 113262784577614) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 9150593959243499175976) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 7248535588) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 972868784883023908) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 127550328602660) (lf 155659)) (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 113261241024556) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063144) (lf 891806191083634730) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 93465736577066) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 9150449830861283524624) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158293) (lf 138550948364346) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 972886377539240006) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 981874338628845584) (lf 118754504278072) (lf 10403094675)) (node (lf 16443138197) (lf 117657945423896) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 1135020364117213262) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 7231790284410349322248) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 100066497560630) (lf 1044946171204337738) (lf 3959660571)) (node (lf 68723570745373) (lf 8855446047466539712540) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 1004396185324437524) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 909808493555810324) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 107759387836452) (lf 7158066364012550996100)) (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 9150548925446248644652) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 122609103093816) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3309933) (lf 882803388063350834) (lf 11476885643)) (node (lf 7315234859) (lf 8265105194513416765456) (lf 7315234859) (lf 7315234859)) (node (lf 65426780905495) (lf 131954281152576) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863588) (lf 1044946171204460618) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 1008895936929988632) (lf 972880879511273532) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 8855446045267516456984) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 1117015860944044116) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 1098953083654012936) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129505521685) (lf 1008908582051905594) (lf 1098999263142838352) (lf 51129505521685)) (node (lf 139101174472861) (lf 9150404808059149271080) (lf 139101174472861) (lf 139101174472861)) (node (lf 1597603) (lf 1004423673115541524) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 7748515297854340235284) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 990907372917112868) (lf 1543577607)) (node (lf 11342766215) (lf 7084252365015470014480) (lf 11342766215) (lf 11342766215)) (node (lf 62127843434513) (lf 8043645207327418089526) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 122608163618876) (lf 1974385) (lf 1974385))) (node (node (lf 1286277) (lf 3187075) (lf 1098976173398556722) (lf 1286277)) (node (lf 15973269646) (lf 8855193843688383250456) (lf 15973269646) (lf 15973269646)) (node (lf 53332287348821) (lf 9150666030031676768320) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077753) (lf 134155384815696) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 981874339434151964) (lf 8117459212916736180292) (lf 12282175639)) (node (lf 66524279021593) (lf 9150359765465805717532) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101304989) (lf 9298276029010826690656) (lf 15101304989) (lf 15101304989)) (node (lf 115457138689183988937637950) (lf 882780299124572168) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345237) (lf 1597524) (lf 14832345237) (lf 14832345237)) (node (lf 1597507) (lf 119858042454056) (lf 1597507) (lf 1597507)) (node (lf 134155989721284) (lf 122608834625572) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522847) (lf 8117513229723985657876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 846767994779959334) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9150359758868735950864) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 1135007169977679926) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 972885278027612228) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171591) (lf 119857706909763) (lf 1098986069003108408) (lf 1171591)) (node (lf 32439284424723) (lf 8043600154838469885976) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043033) (lf 123159664394326) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315284712) (lf 122610042896472) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84628054252200188107210772) (lf 1080971124227833896) (lf 8117540277710028996676) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 113260167282716) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537232) (lf 909801897895477256) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067521) (lf 846758097832935444) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 981897981551394894) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1004396186532397094) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 846770192460890148) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 891816085010481188) (lf 1204357)) (node (lf 12953329821) (lf 1135024764781297750) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 123156845821996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621449384) (lf 891810589130145842) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 756688309946753158) (lf 3309923) (lf 7969876238833885413418) (lf 756688309946753158)) (node (lf 90068884532266470469812234) (lf 117657408552976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610181) (lf 8265105217603160948794) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 1044957722384859206) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 134148204101688) (lf 14161207443)) (node (lf 134153036513428) (lf 136349643374616) (lf 134153036513428) (lf 134153036513428)) (node (lf 120410684874907) (lf 8265123242996786741326) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 9002677715489687502856) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1008913531129298998) (lf 9002956974950468698186) (lf 10537361555)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990885) (lf 882786897200971796) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 990873288056438804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 990900775847247908) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 1135043458626453624) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 43435743043599) (lf 9298140892434703007788) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314358828) (lf 122609640030264) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11611021451) (lf 3482023) (lf 882803388868755506) (lf 11611021451)) (node (lf 7315234853) (lf 9150593946049359642640) (lf 7315234853) (lf 7315234853)) (node (lf 135804250415315) (lf 963875879145603136) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 1099000918181838922) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 7969939299124273365052) (lf 10537312403)) (node (lf 135252212596886) (lf 6715371533333206204444) (lf 135252212596886) (lf 135252212596886)) (node (lf 68725987057693) (lf 8265123247394833252438) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 7231889363602151653384) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020239958042) (lf 1135009371618508858) (lf 8117540285406610391122) (lf 10478164998020239958042)) (node (lf 9298023808194401632412) (lf 9297996775047603634216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852597349) (lf 122605479493652) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 9002893894868871446548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 118754504278052) (lf 4764852231)) (node (lf 12282290311) (lf 92368640737296) (lf 12282290311) (lf 12282290311)) (node (lf 1513271052884099088) (lf 119858981978166) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211025) (lf 1044957721713770556) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171471) (lf 3416479) (lf 891816085010481208) (lf 1171471)) (node (lf 7583670313) (lf 7084324427007554584600) (lf 7583670313) (lf 7583670313)) (node (lf 53332287348761) (lf 117661569302606) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 1004423677276291154) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 1080971123422527516) (lf 8117477227315245695044) (lf 12282159239)) (node (lf 1531963) (lf 8043600157037493141532) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 9002893888271801679880) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 14631329882) (lf 270363) (lf 270363)) (node (lf 680003) (lf 138549740404776) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 115455096930340) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 9002983966861419020308) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79790579942186610048679940) (lf 3178845) (lf 7969876236634862157862) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 7600878292670588829712) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771729391762) (lf 8855446061760190873654) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 1044942872669577284) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973577) (lf 819744752043212816) (lf 972888576092618808) (lf 1140973577)) (node (lf 12282388627) (lf 7896044216647034552344) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570648) (lf 131956025983066) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153058410180968664) (lf 120953527591004) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 119307280507017) (lf 11544059948) (lf 990899677409542212) (lf 119307280507017)) (node (lf 1126003273486385306) (lf 131951865233436) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 106390194929471083827036192) (lf 1004418174752014344) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969249) (lf 972858889278357524) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 8043600165833586163756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 882796792805621798) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195187) (lf 972870983906312228) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 990895278289027108) (lf 1204359)) (node (lf 15100813465) (lf 1080983770423492698) (lf 15100813465) (lf 15100813465)) (node (lf 14698504331) (lf 8855364991469339918380) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 1004418177570586674) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885902347) (lf 3228009) (lf 891806191956049962) (lf 2885902347)) (node (lf 129205167038635) (lf 136349106503696) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 9150593969139103825978) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 111057050402890) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 8117450201319434911804) (lf 7748434236364146507923)) (node (lf 1499191) (lf 981868287690965016) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 9150593980134220103758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 846751500763168776) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 13087752250) (lf 115455969345616) (lf 12550627475)) (node (lf 16980091067) (lf 7895981175048344272936) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 7231970434992514236436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3260747) (lf 972888576092618788) (lf 1122437)) (node (lf 10773348923200854310916) (lf 6715299469142098378768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813078204559) (lf 9150666019036560490540) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 14966161464) (lf 16175194343) (lf 16175194343))) (node (node (lf 1417355) (lf 3342709) (lf 9002902918560800620594) (lf 1417355)) (node (lf 12617883818) (lf 85772107743256) (lf 12617883818) (lf 12617883818)) (node (lf 118211661586583) (lf 1116998268757901376) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 122610042732624) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 972880880853516348) (lf 10537312389)) (node (lf 35737953558553) (lf 8855193845887406506012) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 9150593984532266614870) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 882780298319167496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 13087801408) (lf 9003002015344788996178) (lf 121506572230805)) (node (lf 1581121) (lf 8043645199630836695080) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 122606955348004) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9002920916466635718676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 127550597431332) (lf 10134560903)) (node (lf 31338833174565) (lf 8855193839290336739344) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026216531) (lf 138550679928886) (lf 63228026216531) (lf 63228026216531)) (node (lf 8657969261) (lf 1004411581708681284) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301723147) (lf 3359103) (lf 1044938474622779448) (lf 5301723147)) (node (lf 4362412049) (lf 7895981166252251250712) (lf 4362412049) (lf 4362412049)) (node (lf 66526426865689) (lf 136353267253326) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775554793) (lf 122609640243282) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 774711505823563816) (lf 990899676335702084) (lf 1253401)) (node (lf 94902964506261946789871642) (lf 102265050841116) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 1004393985495842824) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 74774039101448) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 16107724912) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 1116985074618368040) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 120952655151140) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1098959680724369428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 1044926379995037734) (lf 9740061028098951421956)) (node (lf 7046897705) (lf 7084387473004291375120) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369477) (lf 105565599039546) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 10939924496) (lf 127550328799288) (lf 9731956873)) (node (lf 16308920467) (lf 105563317338136) (lf 16308920467) (lf 16308920467)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 127558314983528) (lf 8255332443) (lf 8255332443))) (node (node (lf 119307817394313) (lf 1080971124496269356) (lf 945864778902536262) (lf 119307817394313)) (node (lf 35738222026781) (lf 981870486714220572) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 1044957718224109576) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 747678905762365460) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 117660831105108) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 9150422824656682041388) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 91265841102886) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 1098976173398310948) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p32131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec952c8a30f4f21fc3d352a38672053c0ab8094a5430f6c2ef8406a2a345448ac843122c90f2610e83a907914a7e3848376a53b189405982a6a537085c1e252998b7217e294bc2cb252b192c32385b089cf12a427343e587a20f92949c4d909ae33fa948c78f07994a3e3b5872aa51b054426352898d061a1c1bc47eb87aa187c3f59288a5171a0c3438372a51308b4051829687d716fc1f5482b90fe20aa943c1e703de0622942c1090072123c90a9283a41e04b23dac87f0f694a061a7869ea4ff20b43dbc8150f6d47762f591dca4fb136c2b9527b8f061d0293cc78f044a0f2a1d7c3af24ef1e0c1e552758ede0f0a939c5590eee11442ba527184420f2a937c3d10b7e0f9a8f9c5bd23e549b63308f4e8f5f1fd43d7526b8e061df43b2526987b6159c2b2840aa4a7088c92945838f1e160a933c0a305291fd646787f48b07158411285828317062c2e285c122f9062e81785bd2061061e0c381e90315499608e847a86570ef419552638f362092930c03707cd0c1601791e1060a0cda92fc02f032e07ea92ec5590aea06cc92dc8830f7f235c3df525982a2062292bc4e10ce11c0e38287030b614956110925381ce040a8eec23123b949463c483cc888b159c0798444a49f2074444c88b11114936022810f005d492e380819506c5492638892458c7a1d9291ec5630e261d92914c4a3020e04ba913c5bb047948962ec805b07f5487e11d88ab80f21e8e3e9879b91a21e8a3cac6430cd918be2d9862f221a172c80590eb045200f43ca9229047d1e5e15d823e8f2b18bc88687d90f3620ac2e590eb07a2402c01e921e8c5f1e547a1900b04f6491491390f70b66443c30d82b704761f543cb88ab244a19743175225a492443c912923d222149263ca8f4321d6402c13d8229248a489c87b83d50b660f9c415879b0fb208f237bc7090ec91bce37b87530de5491601a900aa44f489c1e89244a48f1dfc39d5227a44e491621390eaa48748c43ea5227a43e20ac3cd87d9244d48ee316858f0d41489e3ca8f430b66402c114827b0479487e2d983e68fd309ec11d47998f26208a3cad10f0f2a48942f785cf0f32186c90f47998f2a02ac87b4795a44a44443ca859b0b32402c91390eb008600bc3f482750f311fa633a8677220a04748584799a0161fa47ca8039244a444411485b3047a1f5c3cc88bb244e43ac887923b247f1c8425086a08fd3402c91291110f2a166c2cc922721d6010c0178111216219dc2d9910f24821fa40899105247e121c91d47e9845238e411c82a905761fa486d524184ea402a91fc7d70f3222ec350923d8e4248ee215910aa473196c91bc61b0c61489e805803d07a208a491291110b6648dc0208f95244e486291bd00b007a08a43ca9225222216cc2cd8599005e48dc913c82b0f361f64913523787a248641f58f950916044c882508d8e46161a44ec21d03091ece41487990f6604ba3f4d22f039a043c07f80d48f2b1e5486d859b0b2a38e43f4908d057a48dc15347e9913a402c030906904c6443c115806321e6174c02587e923e91e560309069045616cc8058263221e1e5415d8238a45b03540de81c503f5227644e922d201548de02f805d002648bc1b481faa46b0f9c31a9233904e48c646088aaa45f072408080d4a45b0184834822b0b66098c11e489da016443c3cac06120d2098c2d987d30f2a227403190f30ba648ae32e85f6a44b16cc2e6900b21d60f4401e92250fb21e6c41583e6a44b402c2e690eb007a16cc9129229a0160adc887522784ea08f2912c2750475488e3cc88bb0d414886364815b066d487e887900b2442172c88685b30b26026c1ea90fb0cb6487c31891eb0829488615980a92119487e014801d085e10c420390f2a43b197431848399072233c3e8521b82f205cc0fd52198b8600ec25183eaa42f123c084812ea42b171411f52138d92056c2635211840a07942b987c711c22202907c7d7241b22cc3d9520b8dbe1b943b25209828e1acc903c1710db648163dd888b1195480e320866ca40307ac0f482cf0ebe0ce28ffc643059d19c61de81450d6a0cb436d87ff11c2230a04cc0a901a9025e04c8013012d18de2b085828c671b8c37587648b0f18dc2c386328cd719ac3aa8670a3f7186c31a4007800e00148fd410f821e04340fd51f5855e47d28fec5cb20bd21065b784458c9a11123a2c5670c9a11223a1c7430ea21d12004c009000621028fdc67705e147e60a781808fcb159c222479f8f3e1f9241bc87f106d20be46788388f271e4c41751f7800e00042ea82488fcf233c3f34831906220ea8fac0070006187414a51f38e4618d28f8c15103f5216e3cc885aa3df002400085d307f147b63ca889c8ff31e643fc48318f2a20c2420c61b08291f7e3ef88d10fed1fae20a88410fd547ae41c88cf114d1fa63f48248a3d323443ef48418f3621023f4c7df11a21fa23eec8cf0fb9479e1ec83eca3cb1db43bb862c8f57221c45b87aaa3c705540ac802ea3c3055c0a9802ea3bf05340a5802ea3bb01b412c51db8ac6106422251d9901223844694b29810602240174aab89ba136c2678b2895472aac55384d51545475e3318661222908ee114823aa3ab1d448e9c19b06e947463308663228d351e6a384db09a234da6a3cd47099e34e28e7c47f09223f3a8e6c3d109320f928e5c2110785) (ReplayFast.packedGroup 6 0x1bec22d850aa62b039c14c93138c860b32988c64d05994c3e2f092b6a61b172c2ef8612a617216c414530590ae4c1296cc6fb0a154b5e0fa8188a5a71cb4962c8bb11054ace2a785808fdb1fb43e75285912a220293ec79d110149d610b83cca4cf017402f81faa4c308741e6525d83ca226292bc01d011d49162e192f6a47f190433352358eda14dc2b9522f8c860b2a916c365245320444465227808a48b2908c559242148561e892348bcb08c42f252098d664b5a6a3d2c91a8d473611892b2a397081492e4ad189b24822563cfcd25892a363b9927c8ce30d1c33848eb8b7a48fa474c34724ad239e1698a8c91cb158c96c48e18ab64b4a382c70524891fae05187ea91af2b1c56848d5877249d2468c22925090fae1e883ea919f0f4493048c98c3e499a460c039242922de1149226911700fc917487f807648a211bc229046d0a5e1168296852b08b414a45758ab215d21fac3d307e90fee1e983fa865b0ef4196424b8456092a123c22b048d09261158248848b08ac122441587aa1052194c3bd06510d861dd8360847b08a411e4239845208e211fc229047d0bce11782f2908f0ee48e543c387720f0a1f3c3d107cd208601d91cc87c70f441f1446787ae119a1fbc3d307ed0fe61e983f887fb0f4c1fe446387ae118a235c3d708d511961eb84648873157c21c47cb90421f2a40fc821103d2046410881083cb222c0f247c391161f0a40ac88b108d1eb644587ac8f77222c3dd4011902a00423f9c8150fe51f6e40a87da8f5320543d447fd902a1ff243ec87f10f9214e43f885290bb21fc42e48b5916e22d2422c8b71089217e464885e90cb232443248bb91ae2352438c8d710e1202e46b880a912b238444a479d91c21e72437c8e110dd2186470886090872384421480991c220223ffc8e10ffd22ce45988ba90f722cc43d486d916621b2409c8b31025201e459880690f3230443c484f9182213a41ec8c110791fc646087f090d32344434484d91a22132402c8d110091fbe46887ee911f233c4474791919e1e4242bc8cf10ad1d3e473874e91c723ac3a748df91c61d3a44cc8e90e9d225e472874e912b237c3a74591912a1642449c8930b2122464488590911f223c2c847cf913216423e6c8970b2107963e681e48f971f3c0f247c78f9607923cec7c703c900463ce80108f231e440084797845216f43cb435f87760d7a1b1c3bb06c50d961dd83648a17156c28544b18aba12c2259c55d096510ee2af843a88270f54209441787aa105a208c3d5082111a61eb84688ae715642b9456f8ab215ba2b8c5590ae1473e24c91cea5c3084497043ed87b20fb2984c22525214ade11892b6a51b159494652bf84664afa95dc3df257549ce1079272a4cb1a44932521987a24862925c3bb249548961e99224a60f172c8f344498ace112228dc5630a35108e1ee84228887159c22144478ace111a239c3df08e509661188258854f08cc153447b87be11ea23ac3df08e910261ed84088997159426544c98aca1322263c565098d0c2611a830888170f6c205440787b6101a201c3db080510161ed840488f30f7c23c44c38aca130a262c565098915fe2b0857ea5d319048ed45238ac6148a28fc5630a3d14762b1851c8a43158c290457d8ac215f22bdc5610af516062b08580a56b0f6c974529d87be4ad262ac233253916be2d78c54875f085c1d752138aca484a982c8b90d3d4c0e0b79301910a1ee646487b88bcb09642f282cc8f931f240f252ff80760fa293fd27f07d14bf60848b089003232440052fb8c8619a297cc21b02054bde34f83e925eb20ac45e52f3820e2c22978c21707954bbe10e83caa5db1ed445e52eb8bd2178437742c78eca0b1c0fd52e980da17ac20552e781de03ac01743e987a20fa2972c6bf25c7053c19b52e18ab21dec2b94a8d85aa0b5c54652dd8ef6137429a812515d6496c96e4fcd9f9a120424d84971f5d3f367e6848f09163ec27e6cfcd0946459a954d2e125522b2c19f8ba8a5530d2495452e195fe312c1a18bb888ef0f7c23b52df81ce47fa96ec20306fe063c0da52db891e45a296cc1a501c607ea96bc7730aba4b4c22d886f10e2238446b888110c649f40ec84b08f8b20843e252d5a5aa294c16d8a5ea5ab0b641728ba4a5a70654380845b0a154b4610d8180a59f1c241b94f799ef240a47b88489205915de2ac857687db010c1f652cd8aca158427952cb8bc2184a964c4df09b6134459352c78c7e18f42d84bbf829e0cca5d3c885118f23244634aeb8ab2081429a8572958f2bac5d38ac906822b1a5d3c34d068e2e9a575c34f068a0d2c5754bbd97762ef422d8bbea58b3edc8ba848322d946fe7ec9179091a46fa584c3d1007604b493f83e888ef1a4423b4ad196122b42961c77f0e794b066dd8ee3091a3a0223bc11d08ed4afe1ee86250b6131562d0802304b12ebe0f381ef03011fb640a87ec96132c241a4833f175d2c265e2834318a92bce0f681f703012b465798ad1067a2c2295ed2b1042607bc0ea4d479556351c22d8d3ea577044c23c52b3a5664ada95cc5650ac213da95bc06104b14ad62b1856508e54ace2f485e50ec90bc611782f0a563084c0c052af87be044c23b52ad8e120dd27bcd2ad1eea12147bc52ad893e123482752458efe4912955c3df08ed4aa6576833d15fd4a9e2e980530bf2)) (q (ReplayFast.packedGroup 6 0x9d478e48418442039c0548afd058608cc42093f9079a0f143a98395074a0a9c2d380c5165b478401782f7066d2bf6167875507960e541d2936490832104054823301ce088457e83cb0ea21d5416785af24aa00fc03092b7005e167406582a7033e0bec1ba4afd908202a40738395074a4d94153859d256e495257dc0a904664932420c221079a1e241e280a90f1a0e940738755059e09441ca82a70b2a210430682909587477c0c04841815208841e283a5072a0a9c2d380e7079a1d54167824f04a20e9c1bd878d0f121d5c3a887530ece4c24149823324ee00fc0468b2927ba5084203941f1082305c5618b2d15fa2d1a561cbff169e327c61a484184420f343a880e70eaa0b3c127803f078a0e941ca875701520a9c2d3823316525084a0f825127ba101c9e7808d074e0dec3c687890ea61d9c984927710822b0c67f8ac5a802340a420c08d00e2315414988411912340437e8b75031e4dec40788090f86234c57d872d036e18ac0ff8b2e90832b145968afd10822d5e2258b76965b133427084d509862c3a57ec20515f233ec29b85731102220c40488bb19352be610281910a564c942b94ac5958a082c2708b350aee220444188090f7e22ec57c8afd18ea327c6244afd8a6e4dec0db819118892be65ae8b5728062d62562cac5157e081429b93831102220c40487bf26f606dc0c88af8958b2cb45628afd193f08149e54b35868e509257dc5250a6233d462a8089010608cca0f852107be50840578b2895870a4c5618c9f1a96353c5c886fd26f618ac40488d30e5a14e46974ac3a86e2bec5618b33166a1bf41028537286150de1498d0716f2082c9c1888110124dec646522d8dfa063c9165435868e051435a832ca22b50d488a86d1239150d636686d5222d50ce589929319dd506ea0d8b16a83f31541198523015e068415385a7005d326e64d9433182a2d1c5fe86fb03220d9264dcc8b1936507c5bb54338c56500c39686fd190d50c6315933aa85350a45e6542f84e209fc82a472f8c561cbaa16c15b09954c061059300a857082c0b8542989aa135c58b54278d661b62a12c1452829508e1d3929aa843046c08b81faa83f063c1b2541d89ba33aaa0dc4db1619506611083cca82f005400e8094a82b1dcc10584e12601326e37e86fb1935504e16694118eaa0f32a07c221281b1e341e65277875249daa05c6070cd550260cd81faa80f15142c0540583360ddaa01c7770c561bec294872ca803112c66f53ff8c9a03cc22353fd953e4ff468153df82924f7a9fec45119fd20664058818a7674ecc1f353fb8aa61d029e5c18f0e0214ac1b28617a79606da30ac6150b26185a9fcc0ef04ae0b3a9fbc03f01a949f62ac84d7028e49f42bb416b831e0eec10081b10f821ef43dc879d01ee05aa9fac05104954f8e32693e2a7e7188c15353f1a79606d29f7c04101214fb69338090887310e44228886a7d7056c26453e982a21322962c573258a1caa9f3c24f26c94cee3b6933aa7cb4b9c16753e381e60b3a9f0c19b03a94f7e35b832aa7bb111462a9310883f107c0d28520a7b710649e953d982921adc92e53d7834207ea9eac78f0b014f4e3a887550a424f460f887e4a79f0f343a9875527714f369a081b6a7971f0c4075343831e1bf49a181b6a79316e41f353c7808a02629e2d3410e554f0e02280d4a68f4d1c0db53c185360b329dfc3bb10121e741b1814305da0cda9dec1f10a414eee12682cb05921d7c9db53b9849a0b3c9dbc1f506714dfe2f5806d08110e5e1cb937ea76b0a64988c0f326214ece2fc93b1a3da20929d7c071048217bc14753ad8b92479a9bbc21926ed4eae0209267005d4ea6933808ea74f4b142b953a583e2040a999c70726654e8e0a78184a74321c4441539fa6b60fa22a8c7810aa14e063bf8794a6ff4e0414c83cb03ce07ac9bf539d90c222042bb52718f1a49c29bcc18f26f14e6e0cb8199005d4de61c39378a4ef088493b53998ea61d643a047098f021c243a053978d821d92345c68b0ec94e5610b878d07954e4e2fc9391a3da1f4a9c7c81d271b22242bb538b80c602429c4c7070a861d0294fc299269207c494f5387831e0dfc0db5385a7064d461c39350a70714dc3b68574a7030a643a8875506ee07c49a4537fa6924df63ad8376a6f7063c9bcc6fd06c94dde3c58580a6eb17348f351f18aca47c29b9c78b25654dc609c8133005d4dbe2769258a6531e3c93041df81ae077c994536d833a4cca980c577260205c2969c77725a649ca9b5d1ed11514da6038824105154d9e3c0854d26394d9616482cf0c8e0a9a9b1c5c726c300f49afc3e326bb08f49adc7db10594d660fa8180a6af087c2bf531b87864c6c0b85355a3c20ce29a9c7130a45030e092816e816f030c05b802ea6a3063c29b820526494d3e3df81b6a63f18ec98f534d8e1a067c1838378a697039c9a4c29905994d1e43787bca68b069c29053438e5a4d063e288dca67f088c0748102a67b053c19c533ba5a615d22a8c2190aa2160299cc54d0b014ace10c92b2a66f067429053358c7610e2999c4190a414cc620c8444a65f1064996c1a70e261482995c12503694ca61b2829305994c9e07382cca64b496c0db532381ce4c4a990d24f0ae94c7e06e8438a5eb172430946a3a5ea1a8a98ec2230b014c6e3dd881ca633499c04953178322) (ReplayFast.packedGroup 6 0x559e2b2856308ea4a74ab2c0170b2e479aab1c5cd16420fb4a408af2aac309dc6f2555f8aca159ca994d29889634a2aaed4631b65556e37792ccaab315842b18d270eae1d8477586ed09aa34aaaabd5391b654bf62b2856325fa3b6c2b395570846009423a5557a5fa3b6c2d2929ca5fb3bfc21484271dea39e42df84852aae4bf46d95557884e10a477a8e79090a1d5c590875d2aae1d04188873aaaaf3bfc09d95550e4e1c8472b83111e0555562b08563170a34b42958d30aaa7158c2b380b30c4a108a256d20d10520f92255c7390aa910de25684ab086e10d492e5547803a0352590cb211dd62c8e2b0856509e92c8659195470ec213343ab86f516412c8e26687570ec22c8c3768db316425546a9c8eda81c31b4471e40df81be03843c84d47918e1b6a590d5430ac215942b184f71dd6351c5904b239e06550c3ab85610ec23bac376849b16432c8c26a8b20958315842b18ac0aa9f15942b19536a5db4bb43504b1f866e0ce417c82550b612b0658f8b210a562b02aa1c7630eae550aaa2c13b0aa9550e76386672a865512aa6c56519c5552e272886990d22092aa4c4a3091a3c0caa3d53b1db555162b0856519dd550e2b285672a86159467855438896335aaa0d4ad00fd54fe0308094aa7b044c23d48a191662282a9cc5650ac654e2a9dc685253954e60898474aa6f0f7c932553583a21552a99c06308092dfe2948b7e86ef1c4c0d38376800f170c45c88bd0fea20ac00383e8aa63186ca7cc5bf29f119f633e86fd05e554be1188288aa5b15642998699151a2e9c36c52ad873e4ab25abcb5716dd54ae3c286f48def1dfc37b55298daa09b42fc522b850248aaa4dc5b72935549e1ab82a6aa4b016c124485d90ba1feaa91c467001a0feaa90c6cd09c5547e2da94eb2a3b4e4411d551b833a148aa8cc4fd0d7a13d2a8bc5d30bf15446a88823aaa2b057c27a55138d5a1cf2a16c6c9285954468f487d2aa1f143495d550d807a2ffaa85c3870d4153fe1e187fd0db11f7e17885898fea1f42123d4ff0fa208f42c4858505e21f7c12354ff8fba1fd4a7f47c1836e1b6c46387c0aa13042ca84423f8b8e00f411f539f8b8e00f49cf55098cfe11a2a83c32106a554162e3803d07cd540e30e86348ffb207c46647cf8b120fa202ac7fd0f9d0046115809d00aa0042a80c5950b4a1aba3d7c107007604b43d782f08f3f1e7c41654ff848e1634178469d91721a72a7ec7dd049153ee30e8630a9f30fa49198630a9ef1b3c34f54f5891a0fa2a79c8a50fb608e2a78c23929df490c31854eda3da48aaa75c5d329d3196c2fb54e78ba6539633185f6a97b52f41f354e384f622daa70c167025947be139823a906310c4004883123dd537e2e985f6a6d716d42e9865b0bee4dac31854dd8d0a4aaaa6dc109025953663909214a6bb4d741f354d7989653561a38cb0a9a71ba430654d1806e0fa49318078a92f525c11d54cf850600dc41688250f5247b403d8347253153363d4807a97df0d1c1a68beea9971e9ca6254c982220c22a63c04102fa0242902d20502dd31b619e8c6ca5e7128c97954c3807a530c11e54c580a601eaa18c03902c609dca1854c38fa647b4a3954c180a6058c03d54bf8fb220ac46754bd905a1f6c45b54bb806a22daa5cc7d1047152de9c885f6a96b1874447538d8c3e1052401d38d100552ce2708d36a96319d423354ab8b6e52aaa57c5bb272622daa56c7a3047528fe51f8341148151fe083947ea95719dca4d54a98072058ca3f54a78b8e00f4a4c54a582d201ea9cfd39f047d528e2e983f4a94312d4a4fc06308115276051861f082d526e366849b0d3d526611f94978fb2525641583e6a9271f5c459869ca923011c8f3548f8d0a1abaa46c11d0d220c22a45c049260d5226667834718a5521e6059485867e2fe21a1c677020e0d0c17887fb0fea1ed445c9281a50204b21a1c343068a04b4976869ea90705f4378521d8b6a4872a40c04926e951fe096920f116d51f632e82390faa1f4c91891ed0c62162c2fa547b8ba651e602983faa8ef00e4a3ac12d241e08f2a39c5d3253151c60be8286a8df12d4957546d896a177c204546b8cfe042c2335469847e519e34f946591661f5aa31c04923cd51862e683eca8bf19dc34f545d8b960fb2a2dc6852575327e26c8c9ea8b30eec37e8894a8af1ffc40b5455a8aa515c66d844f1535515e228844b1525515654e8cdd089a33f2a29c03d07c64d6c11d544f8b3e101ca275451846608c4165544f88e2132aa26c78d24c11a2e347868aa8971bf4396544985fe047c3428318a78300bc97393c0a88f00e411b5445840206daa21c2cd059e0a7412885b0a883087c0a8857f0ea61322a1fc2230f1618da36ec573174e1b72a1ec1ef0a4550ee3a9875f0cd110e610780dd087215daa1cc21d078950de01a82770b8a50c603d94258f4608f2a0fc1a70e26147a962c76d2589504e3c386f0a807038c072802ea64b1e1c9925401810e020401753398f024ce29eac18f27971bf41b15343844a4f52992c2190afd4936110925090830884073884128253d1629b81b6993f051c35984b099370e1c9bd9435101b20044064c7584420f12624d02304e63d32622c2ed0d2a0c6a5ffc5c707d1185e0c783870c2d2d761c39342969f0e541e246178c2e4dea57ecafd050209cc8074afd9e8a))) (q (q (ReplayFast.packedGroup 6 0xf5472582b504721f44447861b1d35556ea9e87630eae1d842f786950d9e1bbc744866f0cc6340aa32c5bb04ea22449c8823c9d6315942b395609d2f3554a9d955c9caf519411e4d8d807204b2408c6a90aa917462e985d50ba236ccab5955d1b1a11f423f88110856395a6c6c5d50ba655acaae953d0bde363475882790f9a01142c2858d26c2395c2138e9726ea3554aad88b9117e215c3ed823d000a11a4280842b102155ae2f78d8d2ad354e43e65563807a4bdaab0ce19256a37c26c6c1f703da174409081850ba617546d9953d02ce1d842f787570dea1b5458b45d18ac215946c685d102422bcc27a555d8aca159c70192b51d191746aab85d10bde0c3c3e655578bde21caaa8c5610aca048457984fa9b1b3634591554984f208f26c6c5d12a9e174caaf8e8d0f8e3634aa49557021216142f7815f025a483441495592aa1556e2c2858d29ed55663ab876128c2556aaa4c5d30baa12342478e5728c235522e8d5491b1a1744aabc0391d611746aa485d1164555461f48e568ba336340fb8761066e174c2ea85d10eae17bc0af8af32abe37ec70c92b704b63ac4a3f92cd0dde54eca308e8d091a395aaa4c1f70ec20cdc2ea85d32a7a16142e885ef1d6209e4591815f02fa35b401a823d0fb21e9caa48dfb00f6012c14882589adb15942b38d6d256a357aaa4c5650ace100aa9ec5650ace38b495a8df2aa6b09eca5d47a18fba1e8276dc26304f6357a758c5650ace3b6a748cebf1d623a42a6ccd0b0a66346a6dbcd8f01c236be2dd8d91807a4d726c7c27501c11f363e68db6912316ec13a94e48f9b03846c585bb2a7a54d46dd87cd1b42554c2138d8f085236641598daf007a53623e6cd8b045254d407085bb1b4a54f46c68dbb1b220f544499231112247b432d85f30c5a1f343908d99085636baaa1c5630ace02ac211553d8c3618746d095531b1d54d6a9a953b1b5154d66c580e10ec61d5c2b195351b3210ac6d784271b4214043338da50cb633daa9ac5bb007a0f9c41687db04ea0adc11d47cd91261f34918882b0c5a1a641f14d918aca158c33a86771b5254dc6c853b18506233c9d894e8aa47226c2f954b58ace3b7c75d8ea51d1a196ca59c43119b94e4e0be92b8a6f708b42da94b4a60b14c429b8d26a5fb4ec494c469b8e421a6a976c6750d3d4a4e9c9823a8a1710c428552698d9e302a8f2c4a91c593c0eaaf8dce9dff06ac38b85549deb1754028826f04911fa62dd87e89dd716ec11d44ab83a215842b184aa9db717542e98ec79b7a4ad46e74d8d8aca159c2ea85d31b1a4ad46ce4d2b9a5634bc2958b829d63158c2b3843119b1379600b91e69aff37946bf8ef09d2f15942b385d50ba637f495a8e849cf3163c2c595229caf15942b385d50ba638f66fc92b51cbd38862438675260a1ce26f2c6cf0d9a38e26d9c5650ace381495a8e909aff1b547214d558aca159c70692b51d392c862b285632a7921ce3ab87612ab520462b285670baa174c70392b51d291f1e2b0856502fa13d23d9c5cd07da2bcc59147398a02542233ec30f1b8114f63d983e488c3209c918882910f6118429e853b03fe1c7c21b44618416479421b440f8ac21594677844b19e1038607084611cf21734aae84611cf2038420794611afe058c71e446181c254ec76d85610ac61184aa484851b663bd433e8e570e7254d233ecde50b8e00f477f82bb2931142e02d85d907f11186207815f0ac2159427a8ce319ce135c77541ad8cea4bb490b40e181c206b477540e181c239e4781875d0eae15842b2850b08561182285c7610eae1334376840f0ac24a4a230cef51d8e3bfc39d856b0e4235020d6c40f02be2c8a070cf032aa2038401e8de481c33c0c207815f035a1b2c95c80e11dd506b678181ad0cea49120d6c1ad1e06170c1f488291166208c3fa882d081e35542b285570ac63b6c1ef92651c42555c008c6770f6e170c1e8887f020e1a8434f81ff032219f417982f10a62142c1c3814510e621d440088110f9650d4008937a835b3c0c2e183e9105222cc41687b710461fd41e8840f1aaa15942b184611db60f7c9328e21045e19dc5908ef52a7236cc43f81070d3e07fc0d682f10f8e14dc35047c78ac215942ab85630ace34dc68b8149193e037c43287c69a5315842b285631d2d2c867818829116620b43db85c316421c5c6944e9789b252ca694c5650ac60f7c9328e210ac254e42aa8db3035621fa590cf030aca158c1ef92651c4219dc35044619e06170c1f4882310ae19d4207846302be1d5c3b095590dde4ae222fc06324d1103e77f95631cf216fc2b285631d8e2c84694840f08be3b6ca9c84751b660414584445f9dfe558c73c85bf2a86118422f95611afe3a5c41183e29d2f3bfcab18e790b7e4bf4758861b07aa15942b3882f082a10c474b92b500c63824934822b0ba2223aab0ceff2ac639e42df92fd1d62186c1ea85650ace00dc4678823105e10542188e97256a382411580510f21103e59092fd1d62159c2078cd496433bfcab18e790b7e4bf4758861b1642550caa48e3d1b6654e476d845b08fe3bac0be8d7f006e233cab08823105a20bc3d48417001601eaaa8c4a3091655446d955638856558a694c5670ac6342c2b08d270ec61d5c76386671a51558eab38edb2ac63c0c77f92fd1d621d743ab85631dea1cec280872119f5) (ReplayFast.packedGroup 6 0x10aca308dfd1c02199c7038e0b051a140432d8be28253383424584871b5e37e206fc0df1b7a16ec6f98279025237e4763935e825317bc6de8df304f21d8c3ab94611d2d037e06f8e050bde36f42dd845f0eae1d8470686ef1be609e436794c31bf255641468bde814304a470687fb09ce37e476385b907d220b43db8e1101be38142b08563161204bc0af81ab01424ae44088e06814304a40508e0c82531fec2738df91d8e16e41f48829116610cc7018e1101be381433a8b090d3e057c74d40a18ff6117c2738df91d8e16e41f48827246220b43db882310ae20bc2198e031c22354c2ab86d31bfa140423284690b1e19ec20b84110142382c2308129035e10dc32c871f0c591b4e3fd84331c06139c6fc8ec708be16e41f48823104e48c41e985d12aa6550c6f78e011c1618649bd865b0c5a19fc3938df1061a37d2273c12101be38143d980df2aae3812219c7fb01be3814ab38df90b723b1cab38df90aca1584279953b253a1b2c706867325ed037e22f81f703da17bc26680df1bf210cc09087fb0dda357c0c18165161910ce2b285670f9a54e42138e031bfa12a466b84311c01037e22f85d10bde16e476380df0f9a36f411484332a72380a219c3d3095211fc1f488230f26215c73c888f0cea19fc706830f1be1037e76385b908be354c1e985d10ac215942ab85670ff60fa4411882d10521e4c42b87b7116621b45b88e111d0a380c254846708ca274466b8cef07f619e437f80df00b210cc0b38df2886704a427386d3032208140f2879d1132220421985749d0b15942b183df24ca54ec7424e118aca158c08481071c0654dc6f84b719d8e117c2dc87fb07d220b43db88230f2617442b085650ac638446768cef07f614ac006804b00a62dc40948d5f019e03240af80909c233b1c22f85b90ff60fa441488b3095238447014ec7807a36f2758c00107d138462b285630bde0f7c93295392a7637c470887cc9d0b37c4708d4ab1c1936be2158e068ddb010c3fd84cd0eae1d842f793750dda33ac70686cd1c091fee3fd953b1c2200e42dd8daf091a38dc13c935c9b5f1feca9d8e11007216ec6d785610aca39b42418e711c5209e411e8e850fa647b42dd85d10bf11fee6d781210aca158c3fd8e81091e39b41ef926506311fee70880390b7636bc090845f0ac215942b184a309324b047068ef107be499423a929d1c4a041400f859f0ce61fec178831f04b2096ca618e858d9613ca3fdd4950ff538466d78e111b96128c6f64e119c2254ec6ec4e119b5e12346e54daf9b5e165c94e85cd08563a126d7c42b1c2236bc09087b31d0b3a1477d848f1dad3a1625084891dc538462b285631bca11d26d7cdaf2a76384477d849b1dcd384625084951de136be6d78db3892a12247694daf9dae120c7734d558066530222fc45f10e715942b38ec688bf117c6b687570ec217bc2dd827b1d0a55747088d551b5e21cca9e86ef05221b3c5ef4daf8cea00d46d7848f047a51d43eb815f02ca22cc6d9869f1d371b2c95c48a5806a16ec91582b7114a1f6c3f44e118bde1d8c3ab8e1108be35b413d88730cd215942b38eb1256a3a6c32e8ce89d6317bc3b187571d2f19a41458e0b0cba2f72708ce852aba048474b8e11091a36cc3d98e3c9d2f117c6b6827b1b5e52a4a9e4e859d0a54ec6aa4e858aca158c1ef92651d623a1474b84a308ea4a74ab28e3c9d2f117c6b6827b29761f5c45994ab1b6600d433b85bb0ac2159434f947f0d96057c27d4e858bde55a2725c6190c36550c6fe4e3d8aca159c71e48738b76117c6b685d10aca159c43992b51c96397c74d953d27623a22725c5ef0f9a54e4aae85670aca16ec43992b529023554243848b1d2a10ac72f48738bde1f34a9c955d1c96355424088731b65392e2f787cd008a117c6b685d126ea37e4705953d276238026d7c109020e36bcaae86911d6136369078d8c9c23126c2418e9688bf557c744955f1b9e557c22f8e4b0cc617442dd8275056a52dc11c445faabe117c6e785d10bde0c443e6803928c936be2b28563020a042423d955c964307349e1445f88be16846aa8daf2abe2c826d7c5650ac619d433b955d24ca3ac2590cdcf045237ec0308d550b6e117c2d185a10b3e16742e885ef1b5e52f43e6827500822c84aa1955d1d0a0f5c447861f1c2202a401781050222558475854bd9b9e35542db8121007254f43678279047a0c643eb954f116655acaae4daf8b6e1f446d78039047a09e4a9e4daf8fa216dc22f85930bde1f3413a8041047a00f48f38e5e88bf117c6e7955b1d6254f413c85bb0452553caae83d708be17442f794bd1c2236bc72f84271d0a187cab687cd061e355433a888f06161f4472582b1047136bea9e82791b5d52f6aad8eb12a7a09e42dd845f1bf6018411885ef29ea1f340208111015200bc1ec8e5f007a52f2a7ac45f2ab63ac4a9e82790b76553caae8039047a1f64415956d29ea397aab6d55b1d62553caae953d007209e42dd823d0fb21ed4a708db30bde5562a70c10909065382ab5c48f0d3d556e22f8dfb00c217443b181f903ee1d84176833704b2096c6e782cd0b76556c6aa956b020e00e411e87d12a76557433f9561aaa63a141ea822f0152558415e95278fea08bc44782f30c32549aab5cdcf0b76096c11785d10bde1f34a9c955d0cfe0c44ab0d5531d0a)) (q (ReplayFast.packedGroup 6 0x4044156827f07823fe4161828917864db63319048a6bf2fa416d8bc4a6bb1d541e3902320224d161e08c00a4d340442f787550ebe41843779268a667039c10a8102a62f007404847a180a23bd43d08078a3ef198c60c51f580c6101a5f1c6630b2a16cc8fa82af1fde0b0c7f185d504d22f8c80a85f71136228c3ee882b23ee0f9a5f1c42b084e2f8a8fac663174a09a47f182c31fde187490e88a7115e1f9c41591f511924064213926f20294bfe3268a38a5ef197460c52d58baa17da969c2db05ba4b4c1e5822114c60e3c5254be38eb61d543a0901f204619741578fef0da60b0c7f1826924fa2fac59f8531268a2f8a969cbc7071e2cea964c2df18114b063918c40a573412415c901aa56b1d6c3aa9512a53b4a7415c82ad21454a7689a82af212149f606492d525e22f0c52a82dd173106b624781aca4cb1704a785239a8a24f02915d29528854856105927c860b16ac18252098b7e48527a2c5b729ed15c629385708d3716f434d4efb8b6a53a26afc7691abd3b9e2da922a9daf171ca294439889a10e2763c5b929851cbe3b5872e9d4308147a24e9b89aa482245bc205116d1f7e96487de89cf14ac273412989aa04a274bc03904793a462dc92fe9d0b16d491c4e7989c25072725c52f262d2a362ac8a8c91d31dcc4744df1850a37c2129c15704a51fa601a87e89c6713b4a204e1f870e4f52708c219280d382e10293829c13151c9994e07843e4dba702c54926d9232611688c8918308a446048478ef6211a1e4c783079102860508e089c0316e44674df995fa09c413f8f2a9beb16e401e95489be71b249f54df18b921ba49654def8bb617743b24daf84521e443e882369b07097ca834d718a6e4b4a6afc4db2a59354e35a832a9a8b0a641bb4d3f8a8a4dda689c0a9014a0b3264fccf51532113466c4bbd833a147a5b8c2190af92cc62d085990c192b1603584049557007c0aa944e9473178c20349d180ce07ea129c253067124b616e82e5180124ae2ea824891cb159c07481fa916f14ac2b948a5925624b42d84879840608341048a3890c31b2ca19485990f22162408c5590aba34fa3efcaab16622aac2698d3e8f8f19142d8471f8a82106437fd3db0b02079c0f585210eb61f9221dc0dd089e18ec21d46ed8d0e1aba369c0a9054d19f610d88e52802158c9eb467b8f12498232cc48309361264740953b1cd9139e0c884e68ae3133c47093a10ae1139e10281b6881f080c9c341af8cee0bc2094c77304164e7464f40df825254ec22f842b01be109c3b187570aca159c2f78667035e3b0c76b8ead1df2196c21884a91a2506be0d787630eae17bc33383ef0aca159ca5a84a90a02335c2078ea0835f15942b181af095233b20d7c7630eae17bc33385610ac63b7c75d865b0ad6351206fc0df025210ac77384271d5254ec769850108be0fbc2138e911d5104be30c861b2a863aa2094c5ef035e1f34a9c80df025e04a223dc4a928d504be097845e88bb073405482bd278504be3b085ef0eae1bd42dc845d1bba3bbc71c803d04f23afc097926e88bb1d8c3ab85610aca159c2f7866708ba1b546798cff158a12a475d445d8ec61d5c2f786670aca38dc71f8e330952196c67841af825216e43fd803b07d220b43ed81af08ba553c23d81091bb222dc13c8e3688f71fec2dc8b0888bb06bc09487fb0b722c24082845d08c304240838e1e88bb15942b1868508f506be09487fb01be16e401d83e9105a1f6c22e81af1bb911763fd85610aca338c26b8ce68867059c0b28d64825304a406f85650ac61174736868508f6372c08287fb0b7600e42198e7102ce38a222ec12908be037c73884a90ff65532219c27528e904a606f8e7108be17bc3e695391cda12a473887570aca1d842f786f51c521b5467940df81be10cc73e80df086604a46e585bb08ba1fec01c953b1cda04242b085652a2a51d222ec5d10bde1f343e388a51ad110ce2e685ef086610dea3187cc886704843d9412981be04a413c82831b9651846ae428d90c2230a06fc45f2a76037c14687fb007610cc2dc83e9104a47b42e8827f0bee197476f443381be54ec71b428d8b7215842b285ef0f9a54e46ec8e37007a09e411e94c3297e1b2c6bb817d09ed037e06f845f0b720a3412d84330ff600ec1f4882d0fb608f46f444338b7215842b285ef0f9a37a401e823d29861f6436587a709ee057c0be94c51b050a3606f845f0b721d5c2b281ed0ac617bc14687cd06220c3c6f48e3f0796388c01e8279177a19fc085823d29860d043ef428d81be16e43fd803b07d220b43ed8de9035f09d411e40df81be09fc094c2751b89037e22f85b90ba217bc06f81290f9a00ec1f494ed104904a62dc9361025200dc3e38d5c825f20948f694ea825316e42e883e9105a20943d491ed0bf21b2c95c87c702be53146ae40df88be17bc3fd84850f9a037c2b08563006e00f46ae8de12726073c40840df8b720f4c2e880df02521e4c097888f045208bc33e412f8b72174422e867f07f6014c1878d631b824e4c36594c28253208c1f340df8b72186430d95431ba6530c11e86cb297e4e4c6b840a188be0f4c2e885ef01421f346de9539045216ec70180df025237cc13c830f1be219fc0978df91d8e08f470587d11c96223a097c5ef014236f43e695391c06037c0948df304f21d8c3ab8563084e) (ReplayFast.packedGroup 6 0x419a0ddcbb50eaa50645d241b98372075c0dd5485807208ea5d2cfeb17494b260ee81b4976b2ed40ec50398a6e382c92d81ba976b294c3aa83c7079a0e541d381fd07520dec81c864d25922ed299dc44d25fd2ed6529930928aa34cc5d28beb176a2cfc5f282b725ff1bf429b933aa593294c3aa83c720724c24326945514da34ce13882731e8129b6a428b9a94a7239c5298ba5259229b23d7c40701de0b22163c06d25fd076616387af1a660762a4ac395054d34ce3aa92611a65495e00083e69a6750645e1483799620b6c68142498bb2016c41b824883b3495c3d782c71a66020c07f810103b2172414285990b2a1d8c45a94418da62bec8e641d98f5e34cc92b808d03b2417c144824d05865104a41ccaf18b60cfc58a4d33a8360762635cd33197a0d04635547f85b60b74543545385b60b745475441a0223fb61578feca70f067c59452578f5e07643aa9441295147361b38318a07300fc1e69419043a495c4454ff38eb61d8c3aa875f239a01845964ff18eea40e23d7c1d9058e1d547f8930928321ebc143947f0c9a51523d7cff30b9617243aa83cd283219340f593090b2a514c16493870da601141b39455200e3c8c82590271fca3dcc7fe816309460c8433b87aea8a71d54a0c864d26120b0ca3f94952906514c13e94bb94be296497bc44b14b93fce3aa941920be510a7f8c1d929760a1c14885cb28fe525412d85b30b26193412782c3080e520c7f892f71fe5475e8eb91010cba43faa29c5b32022400c78e82af1fda0b0c7f0826728ad4d7e03482589e3309f41328f18a6374d7c16982d7199d40e6104931a9fe33fc48174ff39fe60abc81c541ba8a6506a98bc0a7262d4fb6369839901312f0e934803f262e49a43b1803f11164fb2473cbc311ce0b6c16e8a54a97752a40ec4ff1855e3fc2a5bcd03162a33f42708d05195e33f45bb8537249d52a6a5594a8a96b33c467e84d7162952ae16d82d717713cae78c82691e5552a65e982d3195d525607d82c329053fde82b82af1fed521616e8a56a71f03ac9c754839e5a3c6e1578f1aa8ff0b0ca3a53d58eea08249ea5475a0920abc7fa546587861ff436d545780a22feaa29c2dd05b62a12a27c1d301a912f603584bd0811510e5e982d51539506e54e82d9195d3f6e73c941a95f31dec57c4bc39786239c52f47a180661e827e4c65d22c53f1e7e48fc690c321846974fc98cc619847ed4fc79f9219747e35441879a506410e8096a8671ad40a2925ca80f3cbc07d904aa7af004caa341d983b230629b6c4e109b230b29a2cae71876135c61753178382035282fd3d726da417a6b8c2112689173e4968a6883b30b1c1bd875503b20e541d483a726120f34a0c81eb043a4a149e085cf1ae20a149b29269802a4c5a6b8cd710cc2401c56c86611e4605a427e90429ae330745348bfd168e35c460b45cf85220a2403093d70122010c93485cea50b2e6c1718a689ae31bf46b841d99fd6501c94281d8a3fb13b49f441d9858e0dec7f593c123fa501c0ec828724fb306c600834124f9076680892850cbe172c80185c92026096c2d982871e3a306c326824f03b24a8424b9005125a014ca6841d9848217bc93e86b50db607646005407a782501ca0ecc1b069a3002a03d0110cc2401a9ead43528ae0f0a93ec24d17e147f69e0927d23f94a164968ad9011a29a293ed3d724d34db493e51fd8b9e4f541489269250a4f5c8fe53eb86822b4a8fed1fd0d9e4182942d285011a2b9a934c5cf27aa0a24126926927af198432e9046a4d347f483092690d9e52129ead0110cba403a9e0c7550ebe1aac30486ee87f71e4c1fd53b181f65342461c0331e410cb6111863683b3230c46687ff103e0cb40ec83c2906f1f8c41b9224a73b0da4153536f84124dba9c7c0a905914e1e0f581c901320b229c1d3030aed4dee56b82e514794dbe2709344a49f4b849278846a68b1dec9c78846a54b4a9403c52f780a62fea960c6cf238d4a166058fe385ca29ba5f1c70125092d1601280d4858f16645f182c725820ae4157902120023fbc2e480a905860b1497b8b4505720abc7f782c31fc609945e952f785724bda960c75517c60b1c1e3875b268a30249b783c1201e172439e92c120254dbe3aa875b2042172439e902518824dbc5d28609187e1a64613536fa0021d541e38c090ebe09f41a4834b1e3e2b9461f948306394d163aa83c70eb64bdc9b785c90e7a4d1460e537782b6093419c53458b921c8c9a29012a6df1984823535d849a4cf297bc66120354b4e35a86da9a8f1ad46a352638e7a30725fdc03717f5303603192a097870b6416a8bc294cf1e644674a53981a299c1708a529fd730041708b9a981b0b8c1728b9897f701e4443d263119d0b1e5f185990eb61d54811927d0e7a0f1c82f901107820b1c3048887055a3fe405482c505862d16143803f0ec60c7418a8111165200bc02f9226910f41846068c0b0d323012163cbe3204649f480883c10eaa0f1c3ad873d058e0ab47fc82c31fd609944438bc2858f404483083c10eaa0f1c3ad873d0ec61d7c6068b990e4a0c7418a827d04ca416c7968feb239a0bd41978bfb070e2d140e381bf058d49f62e4905e916b039c16448878eaa0b5c93e92d28ccb221c45a866497c717bc9ae92f705720abc7f782c305122f8c80d535d8eaa0f1c2f7935d2046)))) (q (q (q (ReplayFast.packedGroup 6 0x52435a820f01ba13542bb8439110a22042068865112a1e742588509031a11642918ae082531ddc60a864d1bf255ac900875524c230cc1058577110a231c1e383cd03ce55b41058577111215643ad863917e62fd453281290d6610e422c840d0a462fdc283889907760e545f65201a79e09349004c158c9a37e4ab5875524c2191c32581bb0ebe4ddcab2924d24a207f40f481eb042e0f1ca4b8c170eee3052a4bc407003a093ca4b4c158ab2132426584cd07be15dc4bb8c0f15b22fc45348b47110216c41de814501ba11b43ce81911829559660d864d2aca55ae60b844b181d559660b95650ebe37e49bb875524c2193456c941909c21dc41058577110a220446388432ad655b61a393af974a2cd49d792d2aad7299421d8bf2aacb559460b556987520f1aab2c4a71bf2096c12487710ebe4ddc3aa926115b22e945f84addaaae30a456e555d8a821602a13c03f01294c0e35286eea4831adc0a4875b0ebe2194400955ca4470be497143f3aa8e2214463888109c2156435983f3284e1b6c44a87a50b6e1c64911510d89ba082c092930315d537e63218df918313fae920910c9bf337e47f5541589ba051c0949427091e4e0a6fcc8411bf112ce119823111690fce1059547110a21943dc84e10d66051c259941502de0fcc0198078aac3478c264555d89624f7c22c82ed0d25555e26f84db15c537e6321928518312bf66fc827d15f951d6aab9474aab7151c29041558992055426150a98a4607bc2654ff7a1523fdaaacc72b26834d040da43618dfa0d829d3d3a72895555e15582b721454dbe1a6936ea1530aac15b90a89e6709d412e8f32aa9b0e345a542818502099c1398fe89e730aac79c41bb8c8606ea2a5c54b266d552690286d8aa8f1384aa1c7730aed550617a9220a72b0e9c9ca4c3998722f92a9ec149096154b69c79364a67729e46318c7d188e4cec5ac47a18f424e0aa92d369166930e655a82d51871544e105820714b9496e92d8572a8570c2418c5285a50a29b616b8a6c9197018c3a247bb828a1dc459a942b0cc61eec46592d2aa230b7454d5507953e0b7460d54fd8eda14cc2b954f78a8215eaa7ac389223953563af87550ddd530626f8ce898f70d3419f8c7aa86b14dc1c6924e82ab055423c5425849a0a22423c847050209d47914d53828a354a990c5210a3606849554847a08e09cc7ae477b8ef64c84423506d8ee62e9279bc6b309651ffe58a8d0318b633f45bb943507121ffc40b8846974b082c0ec48038a8614820ecd43509c2200a0ddc59b0eaa2e94a0c859b03762e940ec808d1e6e41b4856cb1518130b6c57f41d99e6e166c0ec906d05560adc60481baa13f509403b4c098c9a0a4414385c90482093c16190ad181228e4847943700a6427aa20c03d07d13cde3aa859b174a506479b81d920da0aac15b81bb28820a24161824d211e32bc19f8c5aa8831d54a0c9441050a22d42e4808301ce166c2cc85950ec604049c786d315f62ca40cf81fb022a0c62a20c291050e1824161824d211e316c65783411a0542ae1b681fa9e6f166c0dd93c120da0b6c2cd81d905560adc15a8ba503763cdc85582889e6f17242e58f37050a530445a80e701061d54a0c8c4b29aa16642ca876321c20404a2054c18112166c2cc875f06724e3c8f04f3781ea096c2d982870482193412782c3181228e479b909f298208f2a78c2db0896193465246658eee19942bb4c2989ba1384614527d806a5502836d06d183143b608c81faa0db166c0dd93c10eaa166c5d29419037641b4144927d23ad41b63aa859b174a50640dd94f1011a096c0ec85b30b26172c1428ad9283a19348fa906d0cc243b2a78d4f118312b0e2cd8599158553c62cd8ba5037607643aa925329da506414882870b96182412d85b324fa43c487354ed982e53ae225864d181d53a625384fa87fb17641fe54c3834e067c23c54c180a622aaa5fc15b0671075e0eb8ff2a97b186c93250eda1e243b2a4bc39526c949b601e823ca14353f43e84bc3803e02425d2c1bb03b234cc5d282ab056e1d549308bc30c9a0a1c98482c328aa428a5d2c75524c22f0c5d28c1897871d545e1926925e24fda5d2cba50cba198415b825b0b66428487885cb0b92096c2d9926d22ca00d411d87d10faa1f9c9189497212a52e61618286a92f16cc30e88c90c6a454c390936d8852457a850c25b05163d741618035214208ec3e887e71192463c21390f122c12e969b682dd05561934a4b85cb174a42069849454974b096c2d990a305862e948405497851642ae16190a30cc642aa9b6c5b30522172c326825b261251548b190f1807a525a79bc035007a3cda699d41b1a6541b6873906d007a54423d5c7ab01f941b683390f11fe71764a924f358b920c72699c5cf1831310609d93c298674db49a247ef8fde1f4c11d4c0384060e3446a4bb59fd630620ebc7dd297106ee0dd81d7176906ee0dd81d905560adc5da8c0304e209741398c09017200fc83685991fe5302679c82c31e69300e0dd94ab17a52e967af945722c506ee3aa81bb28322ed25a6c67b0c29075e3aa9418837707640dd8271176a075c7f58c0901922d345d2936718812e9610187550ede0e341e1881d0f864c742928541036e064461941d783b206ec5da8c1905c2301c170864d1806112c12e82710b3202e40628d331fe6) (ReplayFast.packedGroup 6 0x494c5fa863688b305b40ec864319f905b60b681b526ce04a416d832d03b232b2181d2050db505b609482db065a07643aa816d036a225c65641b582520cb4321941a82db06ec09481d9065a0b5c16d845902da039c321891d0e36329c5fb8b6682db12cc323875f19962dac4e28bc1199a32ec0ff9295071e137c09286990a721cbc46c88db0f721f0c0da81dd02de05b41a380710606314222cc12905ba0b6c19681d928a62a2c5488a4f28fe07fc1c784df024a1a6429c872f11b2236c42f87c3094a06d422c818f032229fc5448541283d0cb6420850703b2190c1969309165d141e32181d90a0e1ffc9848d4a8fff210409482dd0a0e07649848ab68a0f1d5493a93090ffe07643aa88412ad2141a3ddc7690f75141e321864d0eaa18e461c8b8f1a3a353455a920103fe157c3b480dd18ee0f1c1de86b5028a0e542838c9c8fff210419647bb83fe137c092869924c50cb60ec93092a2204a20ecc1d90c862c5419681d90a133024094432d9082190c0ec8b1503b204a416e8a4283b3190c0ec8d0303b204a416d8cb11082541c0ecc12903761424196898514de096c3dd81d90c8629c425984e10c9a316c65789df028a4a543ff80711fe20e240648b568fff32bc0738569020603240f380c501722d5c3ff87a107120904a5b92ad26c9076632181d894e30d1c1a68c5283b303d462d834703b2316a3ddca6f03761eec2844a6f930a190c536d4a902510cb60dd81290a122614a5582db065a0d1c62587bb8966039c3af8a6e865b04a44c294f105b60b5c28480f5065a1eec625432d837604a428484b3130a29b419694aa94db0b6c4df9294930b2104284c6430252506c32686430ad2515427087730416192c09487550ebe261453692010a120f341e384fb042e0dec1ca83a921f60d1c5388a7894db190c4c294430251261632686430ad25154270820b0c9604a43aa875f05ba29b49008509079a0f1c27d821706f60e541d490fb068e2612536ca6d02511e862d685ab05fe0bf49f3802e83b3082caa38885118e13843b9814503b21e8459a4ba7855e3fba5acc2b705563e1253ec39d14ed1eee1059547110a231c27087770f7529de17e91d28607039c08181e9060529c66318b592676311c63e9303055e48b2526c347174d261653b8a4d14e229f4225862b25fd248e49183471309271e4e382db14614e0e26e8ad8a6ef13c4a1f536f8bb618429a2c1350301472e8e58186a63b08c41435303841e11342bb47fd84060e3446a87fd0b9d4b4e0ad84f8986b0494104838d0a72235440d881d0f721f0c61a52c99472132a931c1450d6a552292fc1e9098d49060fa810298770f7c2654ba78416551c5d384e10ee64eba614c5392ab12b7656e8ae7185230ea56ed55715ba30928fec63f0c25472e0a884f28e37088c022871a9f8f1d6c3aa93fa9abf082c6af4df9846208d419a4c35a59205ba619c55d1c961bec43888de985f14e470f8387031e4fc248ec5db0c190be617c92208f8f19243e3471985fa0dd22e7c7690d321b62196c75f067504a60948643183104a609487550e32133419685ce8e33247409487550b9e088c38c863709e22b6238cc1290b9e088c3aa8637037637e4094891d0e32173a44bc54f26391c6e3b1810f02811c6627584b317f230044bc8c130ef24a549b3864d181e157c10483b90c721d7c60e86a506762fc419f86b72482206c44b83c30e361c6488b4c218d4a504a5fcc22524a129be1268a6f066924760dd8df90252173c5fc891c982b477c92f491d844612cc3aa863724a602e4046891d17eb2fd427c4bf982be190c32581bb1bf204a42e7860d044612cc3aa931d0a9e18dc92980b9018a13e45fa802d127625ec0a08bf7824a3f1a5fac64d0ebe4a545558b2897e7306c56c84df18212fbe8fe91f51c0d173e09493090b9d2fb6127806e867709345f641298252305a181c24d067622d418186d2862f01140a04129825237e43b18777062e173c07384b329da2b6410d808d12f2032405c80c5168e477c0fd8181031a0484608853523952fb617c833495bf1d543af9302862f0c5c26e8c1087e7131c2618159080d0c5e09483f315be2e940dd85cf29da0c5a5d2cc01067e2fc218bc4b304161ddc323864b0eb61d545f881452706048460089791ae216c41bd86a5062e0bf45fe838124c52b861ef83db09852b7e6fc81bb0ebe093419a8339046a07d453743f387e61ddc6fc86430c9606ec5f894eb0c1a306ca928ba4925b2fbca4347bb828a1eec5d287a18f424b4a1f9c20b0eee04a46fc825b0c8e192c32681bb0c721d7c1268c0112f225dc607941d29d624b460d83b926de16c4aa38673110a231ca5f83f3182529be17c82f5252a00a49b243f3a82a0fca532c23507be1a442d84509a4c20f1c1e681e903d6525c27e84c882531934ab58c150252305c3aa92610eee2b6428484d7182514266fc92010ab249440fe857711022fc43aa83c70c720ea41ca8c13183a2ff435b9458825304a460b45078dfa063c92e4129982a19346fc956b24021d5493086390ab21ddc0948c2f15ce30849a28bf9028e082c1de86b70aee22144408865112a12c422c8507283229ba283c5590eb618e406e84390f3a1034284818d0a4630d2094c8410eee30543268df92ad648043aa9261025215643ad863915b62b4c51e8adf077a)) (q (ReplayFast.packedGroup 6 0x1e1c31b41318b8e12340849476825704c4002812aaa0f50340f591fea9e3186c15b921ca9db176ca694b3987022ce2641c3a524f1178e1ed85e297632cec5e3838717612d8e5b18c82a9833404656838d16e93a6e2938e9aa90f073ca434a4f840e293a401c707100529de3868a76a97f1e0cab4433b8d860cea6a9c3471aa52aae3608aaaa4471b0c9114a7d8e1a29f22a5c7070a95519636494be99e75304a328cff099e33ca665cccb29da0d141a58c4aa9db317419e8cb08bc7178c2d854eb8ee615ca843c26504fe421aa71c017003e0252a32d4c109b65192a60cce719d613546714a1f9426287c22d8a08a6834d0494a54b78032008404a4be780c628e2566cbe717c213645665489958e3f3424c847f1fa13dd665d8b690a5632e26c8c5c71b2131e663c94891ef931e624584a31ee91a8e2e1803b09461a8a5e0c84d1152161a5d5c34117551fb65e0833d069631e230fc61f0fda2322665cbb917aa0d045d44c5197722f541a68aca9783332c1a28c50975b2f045d6834117cd4e36108938ca95b1aa427e54ab893a0fa29c6c20516cd028e051938ca6b74d6c11f46a38d460f9a968d1df25a1525e7c58f9d09163e4aa21c109091a2c227b1c31d28860c52799c48b24893cae2dd91c885030a047998f2a9eaf00dc9224f519ea2128c24691089ea343bc24790e89e273d447878f1309163c5a7a8cf51094612347b14f519eae123c7a85489891a4142a43c0451ed149de33a86a09ee340a47b8848f206129b622d81251f811e8632192770f42032c536546589a233baa0ec4fd09e6054426552dd933e24944ed89cf137e4b744a253e797aa2f2c26d8bd08f43032c3d0816d0eaa1d7c9f354159eee058c80548ab806a22ac11e53c1a3be06228ddd1bb22e645f4240916aa37746ec23f8497238146ee8e3848b237540e611a90388f434d9c3ad875501721e8404680ff09fa1aa4a0a873d050a0e7c9b24c3b8076128c92247a1818a02e49b3875f0c9a12cc0738291050e093c950941d0d524f0442f8b8f25f21e8461d84f4a83b4d9c07392f909f94c6e348931aa7d716fc0c54b5f9e9a451c8119121006e38049ad94e287072d7c5b38c01070631fa56bc92d15ad472e681834118b52d7e5af838906fe2ff25afcb4706fa2d7a63bd1cb03012b9e49693eb15cd318e6318c7719d6134c6795205a83a2b627e7cfcf09163eca3d0c75b0ebe4a5401787a10d26044ca244fdb8862272a283cfdb0a0e2c4a491d205069a248aa21c111028150563aa875f27f71aa437753e78d521bc2650cf690d252c7e6fc8b1e96c732841c0838d16c53286650837f17251cb637e818f0e594d061d9829905fa4b3a396d3410e594f3e14c839b057d4e9e1d9875b0eaa1cf453d86a7252948a6705922926f1328e26693a696cb328c1c0838d16c9328e5ca837f19454a16942831ca77f022c14853af8d32136c29992c4a6d3016c125532ba77e22027f8c53926551c6e38d93789a9b1ad41a38d4d0bde05141a38ff126d24f529d3cbe310c14e96331866123914e1e2768184949f08240ff8a4ea68b43fc3669102a34b43ec8d486cf234949ee1d6927aa67722ec3945039a07200ba3d5c7ab0ae92fd63ad8bf514f64b1a98dc11d08f14bfe53884caa5870e941e352b582764ac2956c12106314a161cd942aa4b70ec409d831ca4831ad41a08d4ca45b29241434a7b87664ad2539c5c721e10ff602d83fc949300fc0484a3f949228fc1a6834714e529265478a49067e29ea90fc1e70b01484610c86369eb3136c54a47ffa95a01ea283c15f1fb6141c3ff4c539eb2314c87d48e98cc623a2854c75b0ebe42a2902c9230682247a8e9c537274d40e63b1811521d93fbe0d193869f0b1de41e14f6b846a046459447758eea0f0a641cb6b19060e1c6664f69822605027aec38116bd3ce62f1840a9dcf44d432e91329cf339e4331865d1ebd39e67ae86611ed11fae074874486b30d643f54d4d8eea51926a5c0e500dd34762e98ee6993b00d490f4af195e20d045834c7b98f652225fbd00b221e2fdc8754c7d84a62cb263bc4df09b2338a631cb0d161e134458b4c5382c63f0a623c5c9123930e62f184029813410c8d3915d17ef17048784bf587661a9c9614be395c255825c7c1e924812d5e01e953090c31f7c7ed8860966b1dd43bc8d02965f081481c49c78b7e2fea45bc0a7014a07ea0b6c9c7116e05b409487550c8649844734a89808e035253fd285288529c6033840694df3ce479649c7916e190c0948755283252a245bc16d0c8604a43aa9261116e506a4e2c535249d26168ef9345005d22de0dd864302da023448e8290832f084c09d92bd03aa022c0428197033200bc11a831290bf079c9d247ff9cf233fa3ddc02502811cbe1a387ba8a130d34284471ba3b2512a284c4df18690ea61d492788a0f137c67344a58ab22f8c45b44598a560644908432d87be507c51241d99ed60abc7bd41b58a6e496c750416d825206ec32181d9065a05b40da8b07165e0b641698a47159e190c49984a4836b05b4196850882db05b40da936708b105b61968643025206ec22c81b502da271c252931a82db06ec321875502520cb40b68459036a141c169834d29821c6c3218755112e12944ab8a09186a28d238dc34d17d62f7461a8897167d141e3218cae894b088c25987550172) (ReplayFast.packedGroup 6 0x377a3c8c55f0aba335a039c2970b6601cc2458f0110b620a41f1400390661e4c41e88230826000c1f34073852e00c429285970b66157c2ae85590f22528c1f5807309464864412884d08a6196c76e8eed1d3212d423987978a8234921f5c55d0ab2125c36683e310d2138a039c5970b66157c2ac807307c6209442683ea8f2316cc2af855b0ab220cc3c9884f107a208c22983e70cb6000c2098f0480e7165c2af855900e60fae229865b1dba36d4776946f1d3101ce2cb85b30abe156c425884d105e20941f3800308261f04ae284291d4651bc7414031852e00c4472882307d620bc0398d812b7e10a46b74073904a2134411882f0abe15643c895bf08aa114c03984291ba101ce3cb80731b211f062148d9e8f2f00dc41687db0f2e1494414886d0f6e16cc3a681e103b61d1c2ae85591b26128c46094311b2218ac03a86a31b5a13943e04d93904603d441795bf105a1f6c75a94371bae364c11f82a91d1602ac0548e129d6b01d46c84e8b839e4f0a6ebc82d0fb656f26d6c4a3025523962d988cf1b02356c01e926e87d720a443d83eb1b0235ec24e8e4087d7208c3c985970b66157c2ae80371d6a0fac24b849d09463b9476a8dad28de56b474943eb8b660faa3c8cde701f6565a1f5c0fb11c900c601882968137156c67240318136165c2d9855f0aba00c4025806307d60f8c41188290f2620bc42b887b07ee56fc7808e411d163a0c749950f2b850fae01880630096026c2cb855f0aba125c24e84a309161e444118793105e570c1fb95bf2b8a37341f58e8a8f2354146ed8ddf1b1236e46eb403181361e442d995c71046541493783e3243200c424b8d89012205f46ed55c790ae571c2458f00ab8f026c41795bf0f22165c2d995c3008202440af817d2b8a0f8cae38828ab8b125c24e95c4ab8f21ec436855d0ab2139472095c59dca3b44a878ea6ab87026c2af85592b86362490c8825109a37aa720c55b0ab23902ae1c09b0cc2064aadec2b3047d026e2d98de7007a3ad4acb95050326208c416882f0fb61e4c76e95c3013656f46da409b8b3616642af855b0082044c017809b082602ac75955c38abe1574025806307ee3a62ae0c25b1b2156f616e88c09d6b122cade479181ea165c2af855d0ab2570424b84a309161e44acb8455109621343c9882524de00041fb8dcd1b12375ca378dda8f2303d42d9855f0ab23ad43c883e6ab8303d42d988e4ab7b0fa49858f009e0b3bdc2148eb29e03156c2ae867508c53ad601e8de691cb157c2ac84552b1e0f8a42cc10111c914ee2ad855d0cea121c29d885908c514ee2ad85590e42121c29d4e97815600ba73fc0a7116e486c0808a489b3702a401743eb807a156c2ac8d9b07d6208c414882f10f656fc74184291d263906390853a9b3712742518e931b3636e60be94869b0b215c43342979c820a5c780827f1b710a5e14b8e7f2b7a51746c24deb8cc2114a6dcceb51b72157c2ac8f050cb616d422988550fb63a5c6f555bd8abe1564ade8e411d6a36e40b188550f5203ec13e807cab7f157c2ad861b082101e603c87a910a956f607d8454a947157c2ae94a2ab77209442695b6ab7309e474b55b58ab61574084846490ef20bc43b4eb5852e39fc75a948b1e0156be32d84529d6b56bc75a95b51096157c2ac95b78cc6114aadac55f0ab620bc208861b1e0956ce089802eab6315642af8cdaab5f0a5c2138e7eab5b014c1fb55978abe1564a828791ab1e115214bcdeb0b8e157c2ac950503262094426845505ba0b8c87841938abe1564acb409f8fce027c14b81930f2156ae33f82f0ab531e0c1e354cf8a2211e423a86c127d1105e30d8416a7eb17540288823299e1f749fa55a789de01fa30fc22d0c3d1dee108877aab4b1afc3b2559b80da566aad1c21f0af956861da8742ab3f18142ff85b0ab3b1af4377559b8bd6101a9f9c6c509910dae1b593f2ab3316742ca8612a8d31714a3453f1831e4fc49bc468d803a03ac12c91fe8d131a343448764a053121c814504f8916413aacbd5052b1e114aacad2a10bbe29c403691fe8fdf1fbc17355938bc20962ac8c7690dfa4de48ecd1d90e55563e4278826ab1b1a0c3408764ab171bec2968728ab131e143ca55879a820e0464b558586ea047c389870d08e538e671c81fa8d771aec35c85b0ab071e2493a5581829e087c35f92e5030a0c3ca0946db8d66136436d529184464a42abfc6bf26b93cde0a384d91e6d15de3bb820f08a215da03fc6bd099101f603f800100f950161ce9404aafb011c98355798b3a1694abc557b8b26165c1f981552af311e400f8406aaef37bc3065575aad6185261cd37f059e193461c41998f0e13c42bf4139827204cc97381fb03324dc25f4d451005e4b9c03082ce978b2f1453082e517d141ae12e827120d555ce11882d0a41f140467b4bed810a2fb2093c039047a483c09354498b565122ab8c0c91a6551262d69449005d55be1ee83d9085955ae14385e10c1951fe2cf860c984f55aca3f82e505b2309aab5d56b150d55b69b980c901a64ca46994c3f95720b6461f556b95520b6c535547f980a51fc65e4c0b9816514c667497792ee25e401755698b3e29c2ab2ca9519d20b9465355618812019c3f2555980c6024aaabc75b0ea219b2aa3c6050bfe1c0aa98c6010c0e1c0a06fc0df01c1549610f84f12a23))) (q (q (ReplayFast.packedGroup 6 0x2dd464487c709de1a4c58982ed024a30ba43ec03105f2138c419855907be21ac25a846d088627643e3486b8aba1564677483f88861d143ad93bc8a37146c28e875b27a120ce2af855909c6336a401c1a726a51f062a3851a8f2f138c37fc55919cd15e623687c689c70be42af855d09c61f0437f85790e3e342237fc7970abe157438f8d148af31bfc3c387c11c22549427182f9099a157c2ae880303ce07a40f58579044a148428e87590eb611dc3f2833716362df465a8c61067e30d2401c7c10dfe1e1caae47c189c621a23cbc78110051bfe27182970dfe15042ad855d1a72153469186991a751bfe271886905f21bfc3c884e3852e13ac3cb803100e60be4271883310d61f0443e855f107d21f63f2844303d60ffc2c0878b0c1921ae14b803100e60be4275879709c6156c4354833852e00c403982f909d61e5c271855b10661f04435c5410a2520ce321891c89c7153499c87c103d620cc43584e30fc921ae2af88558ab63362401c543243e200a429c4430fca12d41ff81f1109e148a41fc83f19bd214685484428f2f156c3cb854119c9213e385870f0b611e5e03984cd09da13ac9a18796909719043f2479799d6157c66a8b0d194e0d343cb807101f64cfc54a43038b8a121c392927685f315742af83030832335c18184190abe0be442584eb19bd212e2af85590606106466d42f986061064ad8830308320be42af8cd510660a5c2af883f8d323382419c7810e0e1cea181c2f9099a156c43488330f7613b404d8b11268601cc14b855b0a2633e46558551069a2dcc092874d03b6078c3a38302906721a42ad855909d633d23e0cef3093a12842f9ce7728c636c217cc55b0aba0be4676855f0aba15642a084191a210be617c82970ab617cc17c87bb8ab6156467a47978e9a076c0f18747240d17ce275854d0a27339467d869919f1138e320891c85f30be40398031052e17cc289850d07ba157c2ab85590a82151c20c89f11a1a3484251848b0d323b6476e8da71a3e138c39186eb1ca237bc18586930b6117ce289850d05f20f740398031052e157c2ab8559084a15042a384191cee39ac73d89f11a1a3484247872309c61a646cb8e451a3e0c2c37586931bde16c229fc0190056050229dc0150f75138e2ee86c10b610be620e82f887d71dfc33642f9852e157c2ad85590836345c275854d1a16346434c8d1a80e70be403982970f2e0fac6eb82b38cb60aca17cc42b00e701cc17c879700620fb46bd42f98f2e196c14b80310abe156417c8deb08a6214443d8e410942479c0248d8885f300c414b82f909420fb46ab42f9852e16dc3cb865b0e42390443d887d115a22f491d4073852e1e5c1f58e73052e1e5c1f5853b1cd6138c17c865b0abe156403984530b3e2154a5087db1ace54d46e444e3852e1e5c1f5865b0abe156427187c11cb9138e3cb865b0062157c2ac83ed08a6212c3c994a31ad637ac6e642f9852e1e5c1f5865b0abe156417c82b30a7e138c2f987c1a9461f0441945f39cba1094741453f8cb6157c2ac8453109621443c9887b294639042498e8e89c716dc772853f1d250be614b879707d6196c2af855d0ab20be4427883f0be614ec76886cd0926114c43584e2909f15742ac8e6f1cd61b342408d8509c520fe17c87970cb60acc41f84251d4d20fe3cb865b05660a5c6c98481084a3a8a3e0c84f08a517ce7728ed50902367a17cc2970f2e0fac32d85b70062157c2ac87c10d9a0acc229885110a621b4451883f0be617f424985d504b60be41f68d6f1af735ec6f58dde9adf0a5c2db87970cb61f042af855908a61b3442988a30be617f412d83eb0566214443685d508560be641f849b092639847398d971bee36b4286811323ba0be423a47c1852e1e5c1f58e6f0f8210ac77247c1852e1e5c1f58e6f0cb616dc390862d084e3a9a1f5c65b0b6e239415983eb109a209490c83e3119e12742458d6f08521f023cbc2970b6e36e473d83eb1dda1e5c24e84a309163bdc6da8edd1b0212d474c94a300063c126c0c1130aba156423a854119dd1e5e2db8e7b07d63bb42ae855907c6208c3c9885729463c0474c8edd096a21a43cb8d808007157c2ad80029aaf518c6ab4db9884e3acc208c4111bcd364e14b855f0ab2364c41f486b909e21aa6cfcee51daa20fc6c2cd851e0135be7558ea31ade3a9c6dc8d9e8c5b186cadf91eb0c5921deadf88771c8137ae32d855f0ab2114c42a87db2a690ace2af85592b7e114c426883a806300c415985cb0cd6198c2af855b0ab2337467e871f19ed2f0600f8140907f15742ac95208a7f174ca5186cd0f26548a159c0310b96378c77e85b3052e157c2ad8559008e10ac2138ef31d5e1c84adf883f107620bc43d884d114e14fc22a91fb035603d415482b301323852018cbc10062157c2ac8e7b1c26212c6f54eb5857647ca709c82f2b7e375e2148e609b5b15742ac86cd09c6126c2408d972a1e39aa5e0c031052e39ec6e48e730e42157c2ac8661056e2f042294d9390d6213cadb44118abe156c2ac866308a6212c429882f114610442c588909183213422a40738abe156432d853b08a639ac42588510f2621eca518e411cba12842498d9728de39ba018c297006201cc4604d81885a10643c848e58abe1564ad748c18b66157c2ac95bb0f8121a62ad855d19d91f06a8283e3093a) (ReplayFast.packedGroup 6 0xd043fe407382aa067436580730062156c2ae85591a6e104412a82f91712108435785cd083210b2210c6830d0a2ef217cc55d0ab235042ab853908421904ac682f90d5d10862ae85590ab634dc3a581e103b634f46a08695265e325c1c3842084ab01cc2ae8559082235042ad8d3700621a543a581e103b610f42e4923f1a7a149420c8549171210841bd8387192e069c401847704a910f6292819d0d9600c420880730aba15646a0855b1a6e1a543a581e103b61abc3418685083215242918803171207c464b92e9070e34f4210d3cd251d10462ad85590aba01cc69b80310a8e156c2ac855d1a6e1c1c20c93210d0a146a12ac71306e906760aa855d00e615640ce8b8904aa2c9c40880310d52350429c841108420e349778cc4884301cc0aa88110ab215740ce8b8900621aa46a085390d2a1d2c0f081db0e8e0ffa208c55d0ab200c43548d410d2a1d2c0f081db0e8e0dec1ffd3cd0e5506760aa855900e6157412a8b27027606741d8839d27b90676109855b0ab2157469b819d0a92075212ac07302aa2044018855d0ab210445c48a0d141e156c69b86950e96155c0f081db0e8e1aac35486a52b0635043e38cc507fe108491e8c97087a234c46e8809103e0d8c46a82ed06920cfc5f08c732b4a0cd412a884e887b1cac2928419292210b2210c7591c090ffe2ae85591a822834507855b1a6e0decac3838b07fd10462ae8559141a283c2ad8d370d2a1d2c0f081db0e8e1aac35486a51a821f1c14b837b070e0e3c64b83ff985a0ddc14f86bb2479055638f81548567177ca4f415590d201ce2ad807303d60acc0aa87bb0c6e13ac67c41558566156c2ac815519e90be62e4866682ab01cc0f58637099a13b43658155056701cc2ab8031084256340fa81f108321c7c704844307b60ffc159841109de1af43b284c70e1e143c17c842c882300c435785c90cce00c42e485cd0ab233fc67e81931cf63bf46f385f11b21064e01885c90b9a196c0c98e768567108420c807303e2382438f85570062563415985070d5e13f42e685c91cde064c77642b38842106422183ff07b601cc0f88e090aae00c4ac681f50e9607840ed87470ab21af491e87650e1e0be415984c70a1e10b2159c3ff07b61c7c20c8695096a146c2a484110565108603981f5006215643af86490c8a110426484cb07be1a1421084eb13b20aca210c75f00e607d422084cb08de00c41ef84c901e203b40f581f10e3e3824210802f008a00fc63b84fc80e701cc32691da882328b44978953082226ba210c59b0b5a1aba14bc539052d104629c8387052f4f147f8407380e6156c3dd84eb052e33e217cc5cd23ce00642d8429789d613b426681558062156c5888155052d08962e486ae82ab05541a68cab044a0c341e542978ab633e401886950e9a076c0f18747052d0ace35585b0852f552409292b316e505561a3922118ad01ce018855b0ab201cc17c875f02aa1a1426381e90c6e33d20aac75f15c219140188155087a0a5c2e691e70032178a14bc6410062156c20887c70b920acc0c9829719ed0be603980310ab6155c2ac87e5088e56341ff82f90566104421085c90cce33d42bd92110c6e087c2a685830ab62c446558b7319ee33ec092865b0a1236c467c92bb0be510861ee84e28823156c4ea42f987ba17348f3801909c50ace73d8eed093211fc6da92bb1db901ce8ed807308320aca14bc65b1ced01ce01882970d0a1d7c57086450c9201cc2d842b3806217342e482f9032639841598e7683271044adf8eaf1ba2196c0c94411905e208c41d884d11ca54146f142f98062172475984111df90a5e3af88a3106501ce2ac871f13b100c617c8513084253dc28984210a8200c417c851308422df43a882970abe15f40f3852110fa3352018c2f90a261084617875316fa01cc01882970abe479c2a08013009215f40f484c925422c6c66a4c2f8abe157466b8b7d88421c7c2894b1b9dd2126c6d841a1834200ba43ec87d092e124c2408e730a1a39aa43ece6f09161274768850d1dc91b063be86f08d2710742a3842c8843157c2ac842119b515e623686c107e5108628982f9006215642bc83df10d611b44ec869307fe16c421084448d271f1c2218447084207d49f985b08af3144c20c855d0ab221f428982f9052e1a4c2bc852303e21f943af87551a4a1a6437888108af3144c2ae855910fa2834507807300620a5c3ad884f0886177c2bc8d2490fb144c17c883310fa1d7c451c75b087a50f4263487d8a2621f40fa91da90fb0be44198513098e1d64429d1db10a307c421f85229067131426181f50ebe111a2f9d5110d7a497a289c7bb05f20a5c2ad85130af61e1c2f945138a261eec17c855b0aba33b43cbc6bd2825144e3dd854d052e156c28945f38f02144a271c41b0b610be6271855b0ab20be467a45799db2122c24785f28977110c3a2875f03ea132a17cc83309c60be4018855d0ab212ec3cb83df10a2214c6a08a2d0af1214e41982f910a6151c41f485389c61e5c2ae8559096a33ba428c55d0ab21f9422181f1096a38246a0479790660be427184bb0a3615642a38d008d27146c2ae85590a8e350225dc4e30aba156467782f910fa00c427188330ab221441ed84bb13b2214a25dc2f9106621f442884bb07b6200c14b87970d32138c01881db0ab21d6ca8d89d919fe)) (q (ReplayFast.packedGroup 6 0x557c03183db1a1b07ec057886b0309342e17082e315093426344847899f300fc0494cf78bce1b24a4f4ced81963062675d15d2352128c7e14ce582320c6266fc0b10845336e3208be699b3088ca884cd7823200ba205d3e328ca3ce420582cf0bce4eda661ccc305c60b845204cd195760b7c6684a8785c22a1a667c32f21552c1e5838ace8a1b14342aa471b8eda14dc38d42a5854a191c9934bdb97b611345f24cc583d61d541664b07948e0b7c5834cc394762b241728ace997b1a1423c4cb587564a6a61fcc3f0cc63f2261fd1610cc245ea605d2c123892f1668993f6951f2a3c5e24139842604e40c24a8f98160b8c1708a8e98172ae416f8cce97bb302c61f94531fc52aa65548bdd05be32f264bc2e305ca2eea64ad1d11dcd2b36a148acc990f43a424090ee92573edc2498fb2855f0abc4954c578466018c1ed803f1b3524ae30e892b00160a52627c2b921190996132827f18ad09961328c4f1fd109961328c56964b16945924c73874a50e2638c21f0c6d3186376831298af313c7f08269201d313e13a906a986b02ec29d4c2f81520afa614d059203a0c447bb4be19b22541416b935a978f09c49b14bbd84e236425c4c0e7059d03a6074884a970f083caa14b7d829e4d7a5b8d27f02552d26094866896674bf47004b278a1a4c6a592c29d252d2c6e2ea9528962305a4a624b0b80a209aca524b038c0a1aea577c59f0b2e1832573c25900ca0b3256bc04100c20a14987809525ca184a548d4cb0fb129ee12682ce94ef1afc99e4a45831e0e1c0db4a2d8f124bba506ca0d14c60b945e34a0d85c20b8c54849d9a6ea0c624d7c5a508f1254e2b29396925f167c2cb861291cb0e541e348dd8d160c22466c78b0cd9231653d93409147063c1af487d87363512438cc7b166521ae02095b290d30ef40a287ca8e931d241b148638f120f1a42ac78d078d21462268e0a90771c3438c43ad875a56a2419c5532b41207e7a8949690234c6ca1647fda44213e23f4c10b2b551eee08585892b551e462dd82388f1f182c335474d8c0618242d8474b8b46166c3064747a636516c18a457d8afa2b5a38fd0eb220a12347ca470fa24a44bc218912a8dff16742ca860c8d8308ccab946678f16190c3b246498c1654aa322c15321da17ce35f83368bc70bdc1994247a58e19a2122c2470fa200343ee82448afb0efc57345578dd24bd22a2c209041a291228dc6a90d81144e37484f289c73784761851b01c2138c2898e750a8a3a54aaf8d7d0fd21f5491884271d5a3a1477c45458a36363c07085131cea109c75684e31df23b0c418951e8a37146c2898e75084e3ab427185610ace3b0c2a18e9508623be4a2a80cb0cc2307a2a1c5650ace095228dc7630eae19b2289c5c7007a138ca4c450f8b8a395c93b44e3856e3be2234c67508d111062dd827b0fd24e44a8b443da14208ea210c78d0cd10a5e079959a83c714dc10292c483b714b447041a590e2218a04dc64b0ec901ce18881848063157c018807310a900c62af8073013615049a18ca5013615049a180311a7e034cab8419d861a4882018c09b034a0a5c27680730abe06740ed803116dd076e039855f19a90676039855f161500c604d81a5052e13ac01880730d2a1d342af81db03c61d1c0ce8cde852f01cc3c842558bbe100a0cec34d03390696039855f0ab6336404d858300e6157c0d28255052e087c210857b0f0e33546708ca519be142458544218a82026a14bc09b0a8215f212ac0730abe026c5b7854516e106963c085430af506860d281a083c300fc74b419d824a137caa441938426060a04dd5b100e700c404d85c90cd6067420c843d01361084039855919fa00c42e6819d0ea21a543a581e103b61d1c9e985250e6a339c0c98d011c0a3bb43948e7b16ea236c24c87c30365026e03984410842067404d87550ea200c42ac93db0832381439a84430fca095435784bf03e207ac3c48ce71a021564210807316ea1d4401886950e9607840ed8747052e0484187831118520dd45b142978ab2108421e8b75030a2c4c21080310d2a1d2c0f081db0e8e1564a60829688831084435443d8842067404d80730eaa1d4401886e727b6106439a84430fca095435781eb01da12d4a37859309ee4aaca5080171585108638f819d8ab6156467a80730f16156c67b80730f020674365809b00621abc2e486610cc63bf20cec19d0f751046111857c833b01cc3c3855b19f1026e039855b082210843c38cf9084210f4018869500e61a1c20887870f021e3c266819d09da156c04d922108820d341a08aee88832c0c1a38c4e813701cc2108781006210f4208878f099a026c2ad8cab0ab633ec3a687470d2a1b64466881f03b61dd41bd855b0ffa0e2c1c0844114ee4a2c14c8b488883156c643419d8ea61d342ad81db0e8e157469d8cc31a721104a7f855d0ab6330c271819c887b104421e886889c70d049718c708883156c2ae837b071a0e045c391d5192910f603984210f021e2c3c3841100621a142cb859f0ea6131c909928d0c1a07a42be852500621a543a6874b0ab61d1c6728cf919ee33ec62b8b11068e137c36c8ee9118a196c99d44218f761046018868500e61d543a8841904ab110c42887e480e7095403986fe85f3511c01c810725050956039855b0e3e33920cec55b0aba330c1a68b2482ab) (q (ReplayFast.packedGroup 6 0xdec063825b15f225e453980cb1e4e365c4804af985b20b6c48089df019250fc4a28af913b525de1ab8d9b1e4e031c12d8a73055225da6cdc3571b2e24040658977805a008c01485a7003625dc1538ff69b2f031c12d82d901f629cc82140c792d20b7c17082d31202277c4bc9323262a031c4cf894506fe0af480e82731e95364e16c80749b1f0b7c03a4d8986f60f0443189be8c930adca5e462b805a008c014801b12ee192419f834d131218ac4f0464987b23d4c1ed914d00a62494a1b818722ea04ec18894f5128918ae014802d0046006c4bb83d90d7e146c32489e313be18ac8b94d6b8d7e192269fc78726ad29162e194d0910f221c03d4a318eb21d443784a298bb24da23cfcff30f3e54124cdc3d907be3f348ba896b9fae12348de49638eb21cf24abd38113c525564cd942d143124ee266948892730f6c1ee8d20923705446c748698a6e08143b684cf1c964e842b944e78c86233226cc4f52a32132a0dac7a1269501d603a8143908226fa03ac9bf028601d40da9395128906d648084d92846255c0da82e3127106d66928947089e4c244aa8a4d12b21e2496181b489b32404a11891b12ae31cc0dac2dd127501d60a189bf120206d469283db07be139ca16920110d2258c4ab896f1426560c1d3927500ea051c51892790ece13641a78a291aae4c024b1c2e3284624e2434c0290b4e190c42a8d0b281a0e540f58d3e836b26fc0a181b509cf508c49f41b5937e48040a18901036a246c49c821d281a0b8c4ab41b5a84626fa0a1c9bf2ade24042928d7d09ce050c0da83971a4a0f6c1ef8c8310d227ec4dc899b145e03741dd818f285a342c2268a19146a1ddc90a48699a4a21a44c692011a1625ac17189f690d321a46418963132e48046858d6a92c7080422689219c16247e44187bf148921a61cb89832402342c4b141b58286139c1cb89010402149469283dd07be0ef40a28c8310d206d44d189b10abe03742268e0b11021e740c68191135a148c3a892c2836b08042928d25031e0e1c48f89f30eda06d426e89e6923f063c0a283bd0402157c06e879d0f7a2912434c3a5040227ec4dc8a2f0abe03740c78869111a49cc42a8a348287139c4808d250286037463989268287349442884e7072e24041008525028631cc49b891f12421bf41c3818f074a320c68583c7126224cc3a9932b24e5050e6928851072e050c0c78c73124121461ed83df0ab215742af89f3124e27ac2768696828734940a1888d18e6249c49b8c8310a224c20a1c3bd04021f2c0a181491b11363e1ed83df09da13126c4c5ab0b32169c2d083db07be31cc45284cb0ea64b0a273c4e712f1361601680230052006c4bb44e7a612240469289db139608044f1838f0a4a113470588830f7e291427389d787ba0f7c4cf880313ad36061ca92789afb52fc4df4d7b932e50b45074d6f9ade28ac3bb8a309adf1dc43b98a2892c7258c17189b49ad725b41718a289aaf113422889f69a8b1e24961471b870e1c6a69fc2a7059934f6a068b5d83d64c4a421d3511c151a5e0a884c48c531af4570461f852648a22ebc387031e1bf41dd876b0c76113c06e855f0a7229145ae83ff0f7a18a44048843112a1a5c9bc93350876175c30f4199843e066269dc6bd09d62b8269cc38728951f061ee83df0e0e1f02692c64d07b60f742214d2383de07a40ea4d218c82110a68fc3db07ba18e431d844913cd346627084d71a32282c35e89fe9a370f6c1ef8145028e264268cc4cd09ae2b844ff474581e61d1268bc213027607524c8c991285a27fa68ac6bf066e07a49284d118b26167c2ff82469a1b1a6426f92629a170e9442a4cf9a3ba4f8a67bd1cd0639333e52b82d917710d86440880906c10b1e1099408852f0b1cacd91dd052e4f74aa08cce858f0b1c03192df19f12ad653482df1801102e9748554852f018ca13806307b60b1c66d945108160a5c66791dd19ee2ad49894cd787024eba205c2c72b12018c9f192df245e303420380930532164c2cf801700824bec3bf840b0d5e50aa40cc8191805333e9bf93e32a650b1e1638c0d26224f8c98785df293e488417b8c568bd7198491442c78bd6018c1ed82c727c603cc988823126fe477467b8ab5956a33e2163c2c700c6101cacd8a390b3a2a0c16580eb01ce2aec639949528712aee5e98bb905ca295a55cc15109de061255ac21b010e47c40578cd725c52a0e9f18a39059d14563b285151a1117ce66785f2913b0bd42f942c7858e17ae031942686bf563c22b42c784ca566c988829326fe47740ad8cf7052e08c4aaf83db058e05fc97181fb199e063408c80af28020d7c1d5cd0b153a0b7c657435f85da13b427784cd24c250e4a5f876706f617ac1d5889d19fa083c645835f101e2224a7e8d04913b2ad455c8a8315760d7c37e86990a6647621d5c2d705c62a6c1bd8a69153e2a0455083ab0d3214ccac88a508bd733a41718a94858f09949bf91dd02b633dcacd9311058e0a5caaf806307b6131c68680930bd6010444e4d0d8436021c0fd9421015e2fa22f5c5eb1a222aa22f5cd1104ca4dfc8ee815b19ee131cacd93110bd60a5c118955f00c60f6c686821f0436294c971829d14ca345468b8a8f09b633f268bc6ab0de53456a17862e9a230b8c1708d1104362a12688c26526fe47740ad8cf7098e566c98882970462) (ReplayFast.packedGroup 6 0xbb418c41b98dfa27843b483870d321cac46d87c3024206e2252c7c10c5612923dfc9e107b60f7c4c8462b87b20f742a6842c894b129438b8956894b277c6b784a51406286c0c8862b12a22bac44187bf00ea14d4207462b8c560b9416d8911019625f2252c4a513b5195622d953c894b35bc4f08191100a240449484a50c76279c74d852700ea22941a092e1110a19546a344a5894a273a4c8c6b30d6a2642252cd6f100a2404252844b0e02156c1dd89e103220f6c1ef8e9b0a4e15bc44088950d6a2624a1689d2894b24a41dd89e10322279c74d88a50d6a12940648946932710c44c9499b9f96122c7d6499387b20f6c7dd848b1f5526361ed83dd07be3ef47e084311f7125fe04880768fef0f6c1ef86b30fed25de0738a7a92e3039c97c49618d6a264a4acc34b286925361ed83df0d661ad46bd4935873a4f82494c3db07ba1faa482c34d180522fe1728900914b0f6c1ef898d285a27aa450c3db07be051c0a289548fef1ad44aa4629a676220a2c1c3cb137d06462668583079e06444948191099a160c1e78629117d064626683db07be160c26281e903222b843a9857f079e18a44988a2b09be2412315c3af137d160e3fb84cd032218ac2c18d3f13b5160e2c189d28fef25644e9462b832213342d585990b4e16843158935114a283c3fb9325142a137c4ff47f7926a25342d385a10b3216ac4528191005a0f6400d83df13fe050409291cf1f6611f47d7462b92c2274a0c8c8a113a625640c889da8b0718ac4f04191832222844e995251269064645089d30a4a13344b887f70a82160c2a68a21137e28dc50581910406392c1c6934692e3228431589d292df321c24b847f2211258626b8924917f137445f49299a3224a24acc4cf139d24d649284d3139d228645089ce920b346450248f381ba242245fc4db1269228626686291142137c4f048a1899a0f3c492480585ca01d23fbc54f12b118ae26889ce8beb49e44df45898efa1aa439e44598eb61cf21e7c3db07be1a5a122c1f30ec9001e122800707b20f7c80590eb220a444401e867f1e6509160038245079e0c4486d43cfa0160ad40634245800e0f7c80583d921d61c7c122936286a309d49b14007800e091622c80c6800f01d4003835105da031c03b802300360b6c12285890bea0f3c14289048beb0d4400382450b1201dc011801b07b60f7c82690350fd21fdc8f6880528e60d4c82a815f050a0252122c3db07be091482688bf206909162e3803d048a49b22c4c3df1fce42142e387e90b1249b2003c0c70046168418f807505b20b6c00388f312de16be12c92de800f0c841a88007018e01dc1ef833f05b60f042d7828521123f9c842907102620c447c145af87be0f3c82690550c56042c2dc8b0918510f3e06382a90052169c1ef85c7055649b43e887d30fea47b42d791b9214e042c33f83ce8b5f031c15480290b4e0f6c1ef94730bea461c84e858d02160f3e153835705e50d4606382a900ee00a41e783d907b60f7c8a691672056042c33f88a106a20c7c19090770b5e0a1403a917105560b6c2e985bb212e17d4a93889a86a30f64450902b07be459c1ed914d05da031c03b87e90fee47a48f6880514520d4483b8961050a45c42e985bb05b617d24b0c0770046006c482c97112c24b9404a48a187b209c48154007818e001c22cc2d300e9001e00386770d2a0bb41ef89710de60c6445084590b8624147f3908524da122ca33490580ee16642d08ad688b301dc2cc83d90b421162450c2ed04820c844b083358d7e0cd2003c00700ee0f641ed83df04b622848a6916722e20a1483b8321117f25fc3f448a184b6001c33b80770b862284245869f117222fc3fa87db0fd20c849368fe7050a4152450c25b00ee0f6c1ef9187209a46e401e8285047a42143e883210fba28a2003c6770d2a0bb41ec83db07be0c54003825b1142461c8b38ec72099001e34a82ed0bde1bcc18a837b0cee0f644b88279210e40ac31585af1e8a0c7c00348a18d2a17bc379897707b6096c482848b11423d1481a88bf0fb637d2482c0c7055201dc0148905039a4fda450c48b28e622847a2497f8fee47a451449779336282a482c3d907ba45541ed914d22ba1fac7ed462b87be4134246848b185111ae2ae855b08d503a61bd80e888b32b5c83b42378eda1162074c3c1287226fa063c0c7294e361406583db206a0f7481f90430862031c692890501d2193c82b85bf0c3618c445388af105e20ac00483e681d30f6c81a83dd207e410c21889f71aae27cc2c182e5137d031e1ec902b018e03a4138896881d30f6487540c787b240ac1ec917304b60f641ee915507b6453403b861b0b82499411c865d0fa245c43ee82851fe641da03bc59907b216841ee80c722aa03a412d8077046e40ac148860d0c9e52f48b94237846e03a406383d9055240ac31580748e1f00d42e094ef047508de1ec80c721d501de03b829101d101de07480c707b2182c81590eb1b12447403b82b722e501de03a80e904b60f640638f53006a08dc3ec87a70fa21fd43f383db229a014c1ef916707ba4554387807705ca25fc46482bd212d1c3e0b1833f1f621fa418590b881d30f640638f5312d209cc81540c780ea031c12d897701d229cc80e83c1201503a61ed83dd05b20b6c48089df01d2272c38780c9071225124bbc97713ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb40a884cb086b1d7c3a9866c87bb0aa442880e8874706dc4cf432d83ba0644011801b09fa25fa0eec62b01d3278c07489cf0a5a1292074c443096212ec2d585990d5e03a44e789e10d320f7476583a303ba112421a87690abe0f6c1ef872b11a6225435a832d285a262225dc5ab0b321abc07489cf13c21a641ee8ecb0746077422484350ed2157c48d84a50df61cac25d88d3112a1acc4b044bb87ba16ac2cc86af01d2273c4f086991d960e8c0ee8449086a1da42af872b11a6225448d81b713c21ac435992e305ea26a2224c3db23090f764e789e10d321da422481b703220f741ef89b1129a200c50d86fb0e56236446385cf00ea0d041a6834b132e24c44b682f5049a2efa221c44913b60dec2fa84bb139e278434c80e90b56166435783bf0886246c491910289770f6c1ef942d088511264f1844909631bec252c1b713ad11264f0819113c603a44e785330ade1dcc22483db07be1294a168883117615a42d585990d5e1cac39484f3096112960c889e101d2273c4f185330ade221446381b7094a12ec4c144a58322278407489cf13c614cc2b78885118e129425dc6b50b9e0d0403a44a587be0f74401819113c203a44e789e30a6615bc44188bb08921dcc4ca86fb0e5601d41c6838b127e034c4b9444993c225ec4e741dd939e27844bd84a513b6273c07481b713c206443b989e30a6607742b788831176562c4eb41dd836e275c0c889e101d2273c299856f110622ec44288c70ee6077425285ab0b321abc37d872b06f612c422489ce8963064406382bb20b111264f0819107b60f741ef941d09e61ac43a9875f285a173c2248989068207ac2c141dd894a273c07481b713c206441ee83df13f6268c4f9876910061564299856f13de2214440888311121bec43288c710de22ecac5872b06f612ec45286b308b612c40ee92d889771da40c883bd0d6a1b5c44c85cf0ca20d044fb8855137d12964e789e1088612943974443939e03a42d585990d5e06dc4f083df13c6241434c91a0865b273c07481b713c200b400d83dd07be0cb434c89b9143224dc40184a5144a0504536895c865b273c07485ab0b321abc01683d900360f7c8b291a1091a12144cd91af0a9e0502074c9cf0b56166435781b713c2223419680e912fa110c25d84f70862251a27bc48d036e00b400d83db12123eea25dd56f01d206dc4718554888725f4ab780e9111a16ac2cc86af036e0f6c1ee83df231210c42218555100626c44d189390fd623ea221c9e113c61da41ed897d0b56166435783df231222342188ee101d206dc1ee872f13ae272c4a289d308861acc31c8c3281d355bc19689e10a4a153c07486990916128c51784bb126e04ec4c689fb0192244225dc7f703220f6c1ef820b11422a3444287b910ca05bc258834712a903a62a7888d0b56166435789e103220f6c1ee83df107e46f48c4843111e603a427b84a7097622944fd89f30f7e249a074c12107be0f6440f83df03a603a489d48f38b56166435783df107e073c7e8483f8a92153c196888d0b561664357848d121a23cc22d883e921b0f6c21881cf1f750cb6196956f0a9227844bd890c922324e448c8451146924362d585990d5e0f641ef916d065a55bc1ee83db22a223cc22d854f107f20fc49c89ca907f272c1ed83dd07be24a425d890d107e283a479c3db07ba0f7c4f7854f125224e425d8a1b122220fe2288a1e865b22342d585990d5e27841ec83db07ba0f7c479883f1322254434c895d065a14bc8b4914f08b610c450c84bb13f525461ec83df22f245b428089510a720cb24c8c5ab0b321abc0db89e107b226e44d686990a5a45e241fc5ab0b321abc0db89e107b20f6c1ee83df100620fc4dc89a30d324542479c5ab0b321abc4f083d907be23cc4bd916c91e716ac2cc86af036e0f641ed83dd07be23cc8a889910aaa200c4d189b1125224e447dc8fb08a226d24c8c3d90b56166435788f307ba0f6c8a881b713c2251e482872f87b60f741ef84a70976246c45289fb128e1cbc49348f3911a16ac2cc86af036e2784016801b07b60f741ef8699091e26e44018a250aaa116c50c84bb123627ec0a08992911b16ac2cc86af13c20f641ee888d12f64562446c5ab0b321abc1ee897d11e60f7c8cb8485111a12340e78fbe8f7f1ad43df497d92f62782479c9e111e625ee34c89e291e723cc2d585990d5e06dc016801b07ba0f7c8cb8485091a22347df85551213050448d890593a6116c4eb48f3836e238e27f89d6911b0f641ee83df22ae465424591988adf1dcc2b743a387ba464a0cdc19b0746345a428c1b7073e0ecc4ba41b98f4219b20dbc1b9094a06dc4a247bf868e357a0dcc9cf13c206e44ed80750ae71bf41088cd683b719540d281da894b153cab741b9894a278a0dbc4a513c606dc29c89ce836f06e40db82050406080450289bf252224220dbc8f31a4a21440dc89e70f7e2784471863b036e06e450489e10ed20644446857309ce28120dbc387031e06da471c3870ed21bf40c783bb11c606de3e281b691e706e40c783bb12f6346c0ff89e11a4a01d44f389050abe20740f280cb11e525ee0dc87bf13c21da437e8357077600a42d382a712f6349403a89e7120a0b642af8817121222540738d1f264628220dcc5ab0b32129435789e103720e1c34c87690dfa1cac46988091c3e) (ReplayFast.packedGroup 6 0x37fa298c0311c6114be0188dd489ef00c476444bb80623a7a259c0311d7112c60188ecc895f00c474344a580623af2225c00700324b9a008c55b002110ee1de943286bb0e1c396435b841e1eaa19ac76d23a50c9e0ff8ff0864b0aa453f4323857a4fb2182c6c306090a2e35c8c20834b0cfc9ea41958f024e22015c23504620cd2013c1512b4d006600c8195096600ac013844d034a24520cac019064a08d411882330966514491782c90ebe18e43aa875b122a035c0f881eb1bf20de41e6877711fa065416d88f4832b23f410888f911ee15640ca828b0766245c19183b111e10c8e37e8211077a15640c78e0b0a6e22043bd88090f3a0c8c1b1428b877a08d41188233216a4244145906e832b034c0ca4325864a26eca28823304620b240f59410864b0b940d289dc804f009c1188233245e27d200cc019034a289c11882330966514416489130eaa07ac17283cd13850a2e1ad835d064a0c9c92e41a5846208cc917402b8032009c0d2802b1225069600c802708a2113c4f8419591fa23e41bf88f08057112c481402781e619343604019846208cc259922f004e008411880192ada0244145859b0462168c1438610804f51441198231059207ac3aa93e3004e16a4015955d084500ae25988ff28a21d541198231059207ac0ca875b03e215fc26685210ebe37e411a83790056250c4c386b713aa27344ce86550a5e0694470402ba8a208c49f18233059206543ad81f1004207d42d6802b0a4211e425289fd129608041188233245e28444768235059207c4a28875b06f2269c9f189e90966009c00c80d50552175c50b82e524f627020cac4b328a208c49f18233245e0b240f5875f1bf208d40f8875b06f207d43aa85ad0056008401380190a4a18dc26693390a8211e425284b10976035415482bf06f606544fe8a17134e23b44a5853114210656a288231046648bc164875f1bf208d40f8875b06f218e40ca89ab095e25020cac2a90abe51441188233245e0b2406b875f1bf218e41dd819512b628cc4cc8a230402063c21d86b702921c0432f925c832b0eec2af94510ebe37e411982310592035c31c922f0dfa13dc5008a071292263c0ca876b04024f6227bd4510ebe37e41188233245e13dc477894f143a14c610085d689ef23840ed819510ea24f43e294448977245c47b88f9121e241c0ed890a896327e44c589e513d226840ed89ec895f26044d289b3136e0ef435b876b186510ee172843b1906272221dc18f077608042af86fd0ed634e446d88d3102a079444a84af0875076e35b81da894b1d7c964428b85020a2c4b34449974e408a1efcd53101a387a195c74906550f6e11a8233073e4b3a1ecc00711890f3e1d8831c82df1ad40a287b91002231c0b78d530db2048462243a38bc20a1495b437d896a4dfa1a1c03b0b860d0a146c6db051a3cda1b0c6e10dce1d921accd0116ea14c467a42e18baa16ec13185f883233f34563893b12d505c6021809282870ac41ac40e9800e1c34388959e818f14bc29c85351a91025627e8df280532aa464b8a8714b5008e6618b068037093c6a54007803625e407480071a8a26fa003c0cb117e001a00dc00701d20b6c22483ce800f03a4003844313bd001e074801b05c2001c4ef8901004616842d7400793be001c01483db07be50b403bc4e709e901d615e836a805b19d4799401b8c16277a003c0750052006c49983db07be50b45098147032201dc038802d01d2031c35f820902e21ee4003881b136a0df428d88d51469001e0c8802d01d21b2c00382f52161006e0c8807701d2008c00d8d6b012900a6074802d0322008c01485a700364b940a789df028601dc0638d6b01260aa410d932301ce0a9c1b68e38828703a427889db139e0d84074814f00ea227495a899f128a0dfc0a1436181d2273c27889db07be29dc1d192e5029e01d412082ed005a008c1ec801b02fe05f4049881f2646039c37480df0be60d821d1d57f01d10e662789580828700b40c889c4805b050c0748399249a26fc0168925011a12944bc82db0746277a252c0cb07310e8e30582908733050c0748901100a1e3c4ef414382862404170cd8f12d1050e0a180e912d2262419e8448828700b407485990b421afc0a18787124a4ddc27886110de9050e0a180e9005a24944b489db25ca0bb417a89cf06c20b844ef4361933e0644991829312ae0844a7e838106c100b61d1802d12d20d240a1402d874603a492689bf067e00b41cc4449a49a26fa221c78525f506d62a08714805b0e8c06580e902be0e8c0da802d249a032496e402d874606d40af85a7044603a469d87870ac200a4153801b00460254016858101fe225c2a081a903f64eec0ae43dd8efa4fea1d1c3a300ea0d244b443a38046006c0af809100ea0cfc1ccc989065b093414341b5865a06d419f8988865b06d41a480e905ea0cd4126896883bb1e743de81b0836f0e6497841b5937e0e5443180e8833700dc44340e983360e8c07481b713bd03a607481dd036a25e20eec0e905b635f20dbc64307d603a20cdc32d03ba0f3c07481b70aa6034c0cd8974879f364c48041dd83ba0644014801b079e13cc06382a901a90f3e014801b01aa110c1ee80e90f820f3a1eec90113be0b8c4b443cf96620cb41e7802d00520f741488289057e05fc1608299035247c2221c3db07be)) (q (ReplayFast.packedGroup 6 0x376223ac61b0c3a374caa98dbe88c315942b18e1b2a6e3a921d3c5650ac6388ca9b8ede84df553c6e0412b84c64d82063c8c716f501ce0958073018e15842b286a909e506b67388ddd14e6049e15b8eee80e7158c2b081ad024e1d5c0f683cd1eea07e40fb81f3074e01cc45e8e3907823952039c12b03f207dc2b0856503da07cc230807304de21841a68e3888c306b409385610ac634aa21bc34b18d90e9e09586a9018d09ae070826b01bd09be0d68127158109ae1208edb04de35720d6c12b0ac215940d6848908fa09ac1d385130b9a518c6d543a7825609ac2e681ad091210da1c2ce1b1c3a10c470c426b835a1214244875d018e1d5c292874102560c446cc41ad8eba031c3ab85250e8204aca9d81ad1cda127c1888da8836f038406f826b1c0106b6095953b0b9a06b4a318da8835b04aca9d85a91b6504ae3ab875d0a4a1cec063c127018e04acaaa40c78ac2158c06381ad0a4e14b45c941ad8ac615840638b8d0a662e2a095c1270ac2158c0958b7f170104ae2b085632609049e478812b2a76049c0d68db31b5611f46d441ad836e0e9c1da80c9070a15842b18461035a349c65c82d911c511860db83a7076a03241c288ed155906b60db83a701920e142b08529154e0b6465d412791e206dc095830d2a760ed40d585610aca238407087cd01be11840d685bb04c6545409341ad83ee1d8419b85610ac637046ec8dc509120c846378c670a5231a2095c8f103ee15842b281ed0ac606b4479812b0f9a36ec27a84f30d9606046c583192a6e36a433a847528ba366223ac5c32ac504ae34d81ad11e607b447881ab03ee1d5c2b085650ec2158c27a84f302be1b2c09581810dde4834a2e8829063211d490c95370cea39b234dc1ad11e623c40fb87570ac215940f6876111ea483441488f709ea13cc0c086ef28ba1a6c6f648f7807237b247ac1ad11e606ac2b085652a2a04aa479c8f111e61284244849f1dc6559c74048f39b76121c24e8da92ace366245ec5610aca33ca34dcbff1d0111d63da88bd0d3e1a6c2e28de888c315942b1810508ea11820d6c1ed11e206ac0fb87570ac215943b081850de221847788dab0aca158c18c8ddd2a6e171401c8ed3035a1c8477748f1839a06da477c6f110c1238637492cc870b06dc2b0838511c223bc29683b1076a30f2477c8e1036e15842b183b1186123861c281b70ac60ec41da845a870b06dc2b183850762308a1c2c1b7070a23841d88c2a91c30ed40db4385836e158429483b1184906de2b180d311c20e140db845b185614a4611445b8a66149c61b41b791c20e1406487570ac606dc299852711c64bc416c8cc8836f23840db83851c9e032422d8529155a1d5c97888ed85b2330222dc7570ac634b41c5927519710e160db80d311da116c1c28e4e88b715842b28563185a30c422d8c24870b238447688ef0eba15841c5838511e2140429688f31922554ca0248f18eae15842b188f691db06dc29281ed03e60754a9c8eba836f238429281ed03e60754a9c80d301921d5c2b088ed11e2394c47c88f5184a06dc69848f98eae15842b18c311a920e2c47bd275198d23d62b0852d1a0123c647080c911da15844788ce691e715840698c250eae39340dbc385071632440db8cba91e323b447785610ac6159c2968c9e91df15842b285631a82352422d8d3091db159c47685270a52343c2268aac91db158c2b388e3089a5362471caa50a662aca470c5250eba1d5c3a048db803a024a46cc2091a99234e45f86f0918f3d745b348c5807e4ea245fc6ab0d4a16c23d9c77f0f6619b245dc2bd03920262452c03b07c92286084848d08cd22763e18ea08e27540c8f5949c8307199c0c1406b80d627420d3c1a70e26507c23b837481e303c40174899841e4eba44bc2d901ce295a446c4452b35222622792f6910f014c07d92a529cd220e15b8a728353168c2cd861281d31814074884f0351200e3ab875503f6344c3334705a83e10a440145fd8b621c1430645fb8bc208c42e486e5241656342c2c6230b6104e62fe85850bf5001e003813890eb001c688486f800e4f92435c007274d21960038b0290ab001c5924851800e21aa3a6c0070e99078600381e0909f001c4274247800e091a0d0c007034120fe0038be8902b001c9cd480d800e54c2402c0072a8d1aee00386ba8fef001c9aa47eb800e567a3e3c00727811f1600392d08f83001c81c47bf800e2c7a3d9c00717e91eae0038fee8f1f001c63e4787800e26123b9c0071ed5065e00381968e93001c3e3467d800e19f2397c00728011cb600392388e57001ca014729800e48aa38ac00716591c0e00393708e03001c57d46db800e4a5236cc007275502de00380b68daf001c96346c1800e4a5a35cc00724d51ace00387028d63001c8f04667800e477a32fc00723c519560038b28805f001c01745b1800e16c2195c81b102e2004404832a8ca3001c6898c1527ed18de7778ebf1ce23aa415b866116ad18ae39085868beb22cc9069280866b081419a401b8106006a2f9c3a1253d09ae13593f48af3167c2bc45e381de2fb22d6c5c929d90c162d683048baf1c1caad45cf8f1a1e522d7c5bb2b71151610885448b571584333415382a6178a2d4d4810f6501d605480748b4f00c46d145a18062399a2ccc0311ae5160e0188ec48adf00c4760454f8062) (ReplayFast.packedGroup 6 0xec9e4882523da174444841ad8a8600ec0d681b7279203820dbc1ad036e150c01d83e510424864246822b11c237b2115cef12a763b4a0d6c1ad04561b2c135882523da01ec2a180e10ba216e4a72422b904a47b42a1822b01c2174494c422b835a08ac135c82d0f6e208c3c981b70a8600ec0908ded2a76376424688f302be09ac4708ddc84d7159c0168c0d1b9e15842b28acd08d20a146de422b835a20b43db81b70a8600ec6f6953b0dd237646ee94e11b8906b621981b70eba06b42a185c310460f44016847d1bd211d41f882851b7a08ac13543f1836e11f42a185c310460f442b2856717922f344b283f1111d10ce41291ed0eba06b42a185c300f6539c07041ad836e373a0d5c82d10521edc45981ac80f701ec0d585610aca13cc0fc81f703da07cc71c8ddd04e206de6c88542835b150c251803b00e6138c2b08563242e3bfc93b41ab835a057c2a1802d0eae1d840db86f102fa06ac6d294430b7e170c78341ab805a06b43b08757036e1bc40be815f0d9615942b181ab08e619cc6d2854318763b3a0d5c54300e6138c2b085631dc636a42e186a30076128c38b81ab16e106de0d6815f0d96150c01687570ec254ec0db80e10dea037c2e885b902fa1f3401d94431c6e09b49d941b78dd2146a0d6c07b0a860f8459181b704b606b20dbc1b72a7601ec5918ed30a8610cc2468b230a8607e40fb81ed03e638e45e38ddc88672c8c3ab87610dea06dc03d802d03f207dc3ab81ed03e61d843748e391b5601041e6953f06724aa20dbc7570ac215943b084f50de101ee3ab8761099a1dec03d84a9036e54ec3789539099a07dc2b0856503da1e6a0dbc54307c215842b287a31b5210cc47b84cf09a633cc0db8b128f47150c1f0865908651e6e0c28860886713342b0856519e6339c28d84328ef73a243aed55f005904ae095854280f701ec45e44ab871a1dea03dc4cd0a361594671854307c201cc27188f708fe1964a9d8da90956394c03d8e368a3701cc27181f70ac207b43b085630a36155409d81848a8701cc271842b0a8516a62288bd88a871d8c3ab866d1cd239f43308e690ace00b4aaf8e5f121e398c73e856128aa10c40658c1f056e372a23dc59f0b2e1842135c5d9111d06de03984e30ac2158c354954480f71d5c0f6807309c612ac1e5875d0aca07cc03d81b716020c3c354837516560e0457b41b78ac2159426e8cee80f71d5c0f6807309c612ac1e581f70aca1d8465b8b1d061e0cfc19b8c64805b01cc271807b0a8601ec0db8d7903ee07b40c487570ac215943b088ef0f3600f403d802d04d6097c6b681b71af254ec6bb847f17fe208c41688570f6e11eca708d63061e3562135c07b00e6138c1358543885635a2135cd910f3506de96685610aca13d4365807b0f362bcca9c8d77036e1ba4a458d871ad223fc33a87a2836f1b2c03d879b0eae1d8407086ef04d617442d494af007a35a20d5c1ab0aa901ee016879b04ee36444808e69006a01ec74085c5047a1f5491887d90f4e01cc27185610ac639f4487890d1cc6038430d85431d6a397c7238053298a35540e988ab02be36642aa853b01ea0ecc745407b805a1e6c13b87a500f652040db8d911ce106de3cd802d00f6520447080e1036e2434734407b80e6138c215802d0f3609dc6c887a50f3600b47388d9911c2058c03d47a592061e6c016807309c654ec13b80351b2210ac73687b11b321e9490694e0920713340fb81ed031201cc27185610aca1d842b188610a36073c2aa47b196162c4471e479b805a01cc27181f70ac215940f687610ac6357448981891bba05a43cd8d8b120a1ec4430851b0d56155409f8b0d08fe479c6e547b1922637740fb81ed03121d5c2b085650ec223ba3cdcd5d0066244c6ee802d02d207dc0f681890aca240c6ec848329c21ec43cd8b0b10e62c72489c1f703da244c09081811645244e48a86cb1aba362c482891301c21ba4a458ded1b9611f42458f56922b15843b0891301c2150caa88d8b2a725072489cd5d005a0a0c2e885ef00e6138c2158dcb166606dc3678dec922309cc455490f80e610a4271490d8ba235a413d95350fa647b477d8e7c921720b441287db109a08fc484cbe105aa115a483c7d323da537a3d1c03d0f4524166ec95391b1523de32c88f71d0236ec23f95391dc523de32c849709023664a9c8e6c89af32a426b8afe8867135c586402d83da07dc0168121030235946e281f90aca07cc5918e3911ee10cca9d807b161e38dc2a191e492071d5c2b085650ec254ec477402d9b8a35940fc81f70ac215940f681f31b2a240c71c802d09e501ee07080df00f654d2016cd952a7238dc01a86cb120a1ba4a458e43005a38a2482c03501c2174413d94ae920701cc27195391c6e37140fb87570ac215940f68761099a062443086f10956389c4808e2908fe4e7c15d8e3e920301cc21584e291ef07e40fb87570ac215940f681f30ec21bc447b48ff9b0e35dc2458d6891fb170c97947a39ad249146c3407b8f4600d4028826100f523eeaa78e2491f3009415348739bb212a4439412b8b7604aa47bc8611c7123d607d8a3e895b12b409648f39bb2536c6c548f186421fa2476c1671611231e15b82730e1d1ceea9b8e8c8d37344c017453d8bc21842289c03b0a7911a62549224882f105c007846888fb19d433b826f84de))) (q (q (ReplayFast.packedGroup 6 0x1852226c44d14d117d613894468be302bc3b945d1822a05722c8cc7b15e221c22c7c7270e4a46d2226c44d181d161609482ce889b113460b45678b8217147ef450f8e42143a2b2c6610c91158e32f84c48ac30c6411a87730caa150e08a80568a330d0457f40e98f420eda010c01f004200742ff80e8848b1464122451b94ee184c2ee933c8a2b295c2268bc8882f213c29043d58b7a186c1ea85010cea224c2c8883d10b6105a289d271145a185226acc1b1826135460b450b8a6e14a45b941a38346067c01744e384e6220a269c1eb26b111f60a7805688eb0ddc98d4469826a04f422544618436039c02b445f8542068c9be82cc88a71e042a6857e8867087c0a89386882b112c168441380d2019402b43f984f64d8a1fac67511410fc662c834716250f961f283f11fa212747d743f1890a121c7db43e59f9e3f62061c4df01850f46057805683c71bf41c381e2874f34540d681270b090e161c283a702d205947b643a79e3a059c7844385a82a3c9a1b0d47f0d5d01ae2e082388017002c03543438016231219ac00b0bf50bce00585fc858f002c1b0426f80161942135c00b0a29097e0058d088487002c16340078016001a11fc00b0c6508de00588dc8137002c04d422b801639fa0fdc00b0c8907e6005957683ef002c45b41f380161a220f6c00b2b1906de0059318835b002cad241ab8016486a097c00b1bdd04ae00586f6824f002c345410f80165022083c00b0e010386005942081bf002c36c40a38016499a050c00b244d026600586b880f7002c905407980164922039c00b021d0166005876480af002c0fd402d8862014c03c84568023002c0358406801f1984463400b8016003c03d8543005a159c4878057181a00446d08d9d086201646c8890b2a0901660078d8a802300b402c817d002200b402c817d00e6138c2b18561039e155438b95390a86026423f8d9104e238da04cc543007a026202cc07309c6158c2b081cf0aaa1c5c2a18b23002200f402c80999dde04bc093920880b3150c1f085610aca1f7c35488f680af15842b2805700b213d400840599b6e150a02bc00f0f9a54e42a180e107c200b40fc81f703da07cc0be80111b22098c13c80df12de38e2008c00f0a86241423f8ddc8017150c016890f0016171c01e80112a72015c070812b26c62ffc06f8279105222cc02c817d1c6e390c6bf92ec80b3015c070800b0a8604ac9b1825b014200b401f953e80af159c0168c0d121e002c00895390a8600f401f876326c62ffc41187f500ae3a3412e8dfb046201841d1831f0fd2016470c40578016150c01e8bff10461fd49b1890f0022015c04c8dfd04be38ba04cd539121e3a94016803f0ec608c403083a3063e1fa470d805982221a6a02bc07b0a86002c01e8bff08622094426939f0552243c008876303f20b34016807309c6073c01f807b0a86026407a8be108ad00462a185c7001e01ec01685670f9a368460680111b39002e2a1800b0b7e37a2005c90f001e01ec2a1802d00ae03843e685d12a72374c1f1882310521e4c41788b300b2117c06f84311bda0fd4005869f10e61b2c9c98ddc80b3150c03d83e310461e4c4878dd3005a142c78140578ace00b4606890f007e003c03d85430ec6015c1d1831f1b9e374c6c5890507c610c441187f5105e1fa40518dc11b7e0444054883e80af159c0168c0d1b7a373c487807b0a86374c1f187990a1500469b0939f288210c4412884d1211003e487800f0a8612340088567005a015c606807b00b23adc74e843119a9016602c8543001e123401d83e5105a1edc0838ea929c238ba083c5430076003c24683e5105a1edc2b3802d00ae303408394e11c5a150c007848d00760f944118857105e1e4c03d84a90862002c45041078a86003c246805907c218dc6ee405991c2015a007c0110ace00b402b8c0d0a8600ec03d83e1020e16fc93788230f2620bc48780592a763a3475284310a16186c20a8e03001e37c41158e370cb223b202cc90f0a8600ec083926f1046004475b8ee300b223ea083c0111e0e54ec76f4059820e01ec0088567005a015c6068e9d08621e4c3fa882f0a16002c706805905e1002e2c7858d0015016618f83a2802300442a185c30076128c0d583e8802301641d385430b8600ec25183e9105222cc41687b710461fd402b85ef035a00b403885610aca158c33b88fd020e0d0c0d7887f05e630ec35083bd2a1607fc3b4801115a234a419a8d3680b3150c2e1803b09460fa4411882f0ace00b402b8c0d00b206dc116861d046e243c03d85650ac61184051838508621cea11bc5430b8600ec25183e9105222cc41187f5105a015c2f781ad07a219dc47e8107035e30ec350888f077a1da412180111a5219c20dbc5430b8600ec25183e9105222cc41687b710461fd403981b70cee23f4083887f05e61a840ff86168017105400583f8836f01642a185c30076128c1f4882d0fb6150c13782b7047d01662a185c30076128c1f48829116620b43db882310ae015c2f781ad005a01c40848675242e49dca2185f5114230ec0ff871d15a1015e487826b036e03840d682691aa201ec2a1803b01c24f24412884d105222cc411882f0f2616e42e881ad08be037c3fd84311bda0fe423e800b001a016402b949b18761a8420985130be208dc229426b9ba606de070807b0a86) (ReplayFast.packedGroup 6 0x12848b744958932126c24a91788caf3e5c889848f220d13d636386c30b6104ce00c802d055204cc27a828905224c241278591007e292498b9261043a200a2f8ca4305ba2c520eccb5903b1164607982c10b135154a3a45439116028c52444f58266506a0d2c0e700e613d42c483190d520eda099c1a50522020c04480e70032040409981070152195427a89d8834b21040d244f58be2150a1c1c073028106960d2813380320aa40999326834b0a440d280c90106039c0808107005a0234154828904a200641c1842d0b120edc3be86a90de656742a684f48b1300641b382a30adb22fc18c43838c4a315445f91cc834b0aa40b68b89049a0a44120808d005a0dec1c190ad106e475c0d242db85b6069662d81a5195d0b6e16d85031895144e25184a122ed141665682db19f9135e26b82db2969135e26b8cac8a0723a48364465901a1d0222bc1eb03ea11a40c043dd80321acc2c443cb8c8e1b6c53e82a685730ae41e591490da244f21e5c6cf0daa45021c1c59105b6535c57f437582ea05ec02b42e19f363d1c0b2910e8573438c86f86cd21b50ab62c4875907b904e60b481631fa904ce0dd816d15be1b6a027c71d199d013612c88150d62015a016c2ad01520aa41ba804d007e00b49f1804f27ee04e4a2a864323fe19ac3369589107e07c40f581f501de30343a981331492073c0c2941d023a0c4a09cc03f256655b43aa8a490207007c41f404f805a013415680a90552039c08092df2a5a0b3c3aa804f079652a2016c04d007e0ab4054801905520b0416180610eae0ab4161804d007e02a4154802d0cd656242f082850e025664153402d809a00fc016810305b60b5c82f82852a7e144c5dc410398ea040c01694a9195e02341268b1518b60cfc8004103805a210415c8caf07824042026c375055a02a401682a902064f8c09c83830c8647fc33595570cda173c39295950efe502c300804d05c23c7c35180fb15250e0e9f182a90cb10dd601692b88273040c00c82a901ce217ca9682cf0eb606ec38c86da82070ab401682c3020619b4ac485cf0efe04e438e804d1e3e406c07d8a9f150a295c1268a7506824002026c2b91e5a412407d804c82734ccc15682c125f2217c07a8103058619b43c5877f0ea6173cac495570c9e00b42248f1f2046406c09c8375202a10ac2138521203e11141ac850b19c10dd62df835f119d04e615680a9003210bcacd80c509fa328c1ba4103820604e42f082a9055a0b0415a8d33078e1e2479a860c8273040c148832482070ab4160925525f24ccc09c82ad005a0064a54824d0206408c80d90010cc2520a081d4a9049a0aa415c810308920e0c80882db05462bfc37b860929ad04e692a813883ab07c40f581d488ab1d643a886ee8893112434d8b6688930e2c1c48b7a86eb00b482b82b920390b86312842304de145c17042eb88de1552170c62518aa09bc5328374855b00b41568448856b02a417593c284df02a43128c550e0a108a09cc2912951040e5bb8389195d0136550838b150900b600c82a9056a0aac15b9093027209bc073802d20e60b3c12e81bb009a1b6a027c75b003200fc08080830f561f041ba404d81ce02a49b2804d2242517442f883a809b41cc9f180f50b8e1ceca2b8f4c805b09bc07a8139056e0ad41559093009a448489a945d1e9a312492a8035084e1114896959b224e10c401682db194901361708c491e9a171c16180e701ea44d408181fd0ec610bc3f2844726fe129c2e38e591cb610a43ae950517f6451489f8823104a0034027804d06fa215c426913908aa115c242846508ce15b432b85030a0a19e492e475d885254148a288250ad62302170c2c301ce02a401f8061020220fc08380e11f5244e43ae827121c109be09c82b7056a0aac84982a904de4f8c89a8765224251742138f4d225a03ec32c8a932b2a0b823b2d07304ba4f8c2e3873b1e9a01443b0c0fb17f51cee606879f224d09be00c80a905820b0c1378c491e9a44d407d8d912242109c222912d2b362a4c170c431224d09be01f828500c24fdc137808e82730adc15a82a9228e09d409c93e320e61cec07382cf02da1b2c3b087dd11360b823b0cef51fe63d345f391268e7704e49f182b5056e0aa489a866b0cb104e609c82b7056a0aac84991470b7609d43b08f4d006a1cec8908f4d228e44d44439127084e22323b1cbfb2b36014c893473b8e761d8616182c1228e09d4054803f00c220fc3358101226a041c07086631f5244e43ae9121085645142448ce88ebb12349b141398cd604e23abd3f7149209be109826e8e770f845af42eb815202840e28069020d04e615a82b7228e44d415481392242109c22286588273198c1208275056e0ad415590932a0a20b441287a90fe647b409c873b1e9a03ec52f807d05d609340d28a788e7702a415493f7253634ca392c71d112e2ee238ec2d305aa2a1238bcca705b22a52380c0e702020184a1392b7107e067c23e46f78586178437b4133807e07ac077844b03aa04cc52446f78c1a1b6635d80988d730bf418a4659a8aa49e469942ad855a1962351d0190862405a34dc38f19651a2e24f93608d1305dc0bf80568ce322fca6a465985723fe2328c111005d19264308ff68c8b0174465463785f607dc017463394ea2a7c1a08a848c2f3634a2345fd8342147a2fdd24d281e)) (q (ReplayFast.packedGroup 6 0x4b8a1a1c1ed0d5d0d0601a909e86472d0459b83411675025604a84fa83f754fc0fd42d983460eda16bc5930b3e1aba16ac6490f8d0b4e1af926e85570d3c1a48cb083f7505c3fb41d98ebe4a8a0e9c667005e01cc0c241bb8cee412a0dcc62300b106963c28875287619a4377816d8c7a22fa057c0af054e067c321883e8273013458b851915d904ce3bf81b8809b535c19f834d18b900b60808470803707dc5904007803604cc003802d009a2d3447340e9815e4e72027c2971be60e8a016c04f055204cc003801b005a05b43c483cd034a0b5c0ec8b2103a604e407486e300ea06ec02c41d9800e006c0168133009e05b43c483cd034a0b5c0f5801d01524e3c26b85e50616345209cc007003600b4099804f02da1e241e681a505ae0aa459081d3027106960f58789003218142ff8643262647fc1d388bb0026564a0b6c04f055204cc003801b005a294c0b68643012e344c5908139034a03a20e9c88b068505b60b682d905aa2b220b6c01b14820b4c51d404f8266001c30a804d8b9e001c00d804e800f006c154800702da013433d8d32809b04cc0b68007003600b41548543050e013498481d3055607642c441d38036001c2f882a9005a006c2a181391642073429d416d82da4c24026416d809a0aa40b68007003604cc01681d3050a00fc16586ff0645074e143802d009a0e54154816d000e006c09986ff0b221b4c166404d800e006ca0d400789ce04cc02682852a0e182c3038601005a0aa491791ff01d60dac9f181f502da040c00d8019178a074c2a1803f000e112c0fd933702a6133400d802d076a149a0fdc529257d013627385cf02660aa4016801b0c1605b46898b2103f6061c3038601050e134c1269313005a0aa400d816d1a262c8402682a900361334016816d1a262c8400c81330cda1d4c3bf83b705460d9c2d883190d0a5074aca93310a4d07ee099860b09fa00b400d82a902da344c590813900362bfc16c8a4283931e2c63841c18c4e16c2026c1c918ed006e099804d003617ea026c01b026600b4154804d038207ea324c045030d07ee10d80e725f200fc30a81bb059e344c41f85e103f64ada0e0c21b01ce4c8c96f86430bc22df402b83eb0d450136073801b05520064099802d0c92085405a81c10182013416792df037501362f084130099192600d82a9026600b432494a8837706ec9b74649a5be178499180c52a7e1e54ac48b8f0ea61dfc96583b70b920d9c18c83371782096226bd42701d1006e420801a88e303fc039865486f3031405c87c4860f170c2e393eb20c107e62e4873303f10b8624a8fd885b704f43c3401b80360b160468970856f058c09842ab80ea0b0c11f41d9a62219340d2c075047d04e61c282b702720b8207ac2f5076d006e00c8133005a0aa406480b900360a14080865508e2180c0d288b4803702e406480c506f20064099802d0552006c07a8609060d03d692984fa81d30b14155816303b1006e1bc813305b6039c61c8609017203240628019005a0aa45c7801b005e03d407486db29724d3207ac0c50c920de409982db01ce30e466c860904b603d45c49327066a479c26b871722e6364482b46bd8ebe1d5437843798192006409980c50172197c1bc82850106040407f865508e21af40708a83099511c6154816d17110de623882db018a04cc30480b9003200b4154830790be1b343ad80e9050e0b0c1bc86db049e0c1c01746cd8c121b8c3018099047e0edc282c70d0e221d32238c0b90032031432f81330d9a0b6c35e807f0c1200b4154885f08e203a43aa82870de2566c16192890e9111c632f807f0d7a02641db828708e24c9a16dd253055205b4324802d06f620dc28290ad1712093412082da8d9b177c9f9407980f21bea324c2a90266182c0b688cd0266182c27e82a90266182c0b68649050a2e22324c13300320aa4305816d0cda1d4c05c80c50eba2f8c36686488e2f0adc3ab8f2700a640d2366c2a9005a0324099860b02da19b43bf871706ce217c5c787530172031400c95570c0e1804151801b0b621b34a24475d82660064154802d0192182c0b6866d0efe1c5c3a980b9018a181c3008507171e3fdc23882868eaf0adc9f5902b17f63c9a238d37f00da0a8c263802f08e216c22a1c03f262e49a42a147418d1249a239dcf9121f2440c873921926160fd2392c77f0cd10aae392908f05564042392c2b71fd90d0e01f931706851c660f992aa8e2f503c1db464989f6192216ec33f1ae1055635a8154858b29bc15b8f1a82670b741629323026634f4027442183d611a48fc432580ca096216ec13306490b5e16e82d505ae291a081c01d02050b1639287170e760b1421087188e771cec154802d0e2e0e54a96473b8e2e04cc1618421064b0c94392c8410e2f19ac38b42dd94760b74567471d8c8600643c286bb00b11a2e2e3868a8e3304cc1924717826652a2382c49f07c91c061f284a3237d1bee38685b08207004c08146c592a61b142d84527805a0dec38b852705b232b46598cb119561bec44c45278c66149a099c66b02651bde8058d9121d51b361888ca08a4f2a6c2938a848a532aac2794527a49e238c293852915591b1e1058a40827304e478a81671ecd1b0e88a8c0a8d63038495546a386d207041db41d383a62f1234dcd2f1a6a14dc5c14679972a14cc5c846598946) (q (ReplayFast.packedGroup 6 0x203492346dd90ea0a3a135c4b704d50d3e955881e85572e9456c428fab120a3c1a7828705550d3e6858287051e001c1a74473800e29a2147c473051e13f40b6447389fa11ca2bdc1b90da511ce143847289a348cc1f342dba1ce3644803416d8cd60b6c268878b003205b2268c2db039211cc16d9309055511ce16d878b240607242bd84350a8211cc317957b18c511ce16d91fd119907ce0f98472871b07b411242dbab120b6a180c38d06023cf407d90d886032a8c4438aaf09a22ada16dc6dd030e04d409e87b30bc22df40c48213289a164423087b10b920b6c1808cca85b7165c230862f05b60c0632187a285b711849f380af26264f3c149876d07660c0416d82df1eb22a7a3d8d2cb0f650e361c68b6309b61ec23d9c6dd0b2247fa36ed5890db91db618a94c906391b762308d0b055611842f785070c5e3d0c88792cb20d2099c68580af00321ecc87d80fb14ba298451d8a5514c650d43b6951314960ec486d87270e461b7213ec27104fa3c8a444c6430f410956ab08254910f136c2678ab090ff435453990008f632d943d8446190fe001c230930917690d3e1a78b9a90ff118443ac78b025219b2439cf4102ca3e420b6c66d0bfe05b435e44c189821ac2435d59b10d5145628a8bd090c308cc430446188c221c60038b9a8b2307ac96b446195fa1644438800703f6178494384610cf62ad2438c837000e150a102d35104090d3e56c834f183516462c88007173620de313883704fa189a296d4a721d507ee29681fb1e3121be09785b090d751942018ac50bce0ce2432c5e115cd13765658bd109ba2f2a430c8bf10bf1884311807a90bb0454184485b80e60c5a42ac053148912b6256882d001a533241bc2711e4d1ec641b8c85070e334a170c2e109290e361c687b119820e1c640484d97ae2ee41c08bb2871b1ec41c6837f192520f663c8f70837706ec7fe483b893211fc7d2483796ca2db20e5c1cb0386015a399c0970196538ca0b803f025220fa37dc1a10a45111e399812e823304a45c44115822a04621f2c42d088e337a099c13307ca128437d48258b764a4a2f2c5e5116920664d78422900709fc13890468ff716eca8e46cd8d9a401a39fc77d0e7d1fde67c93fe858f188c1634745a62231543a247efa7ba566a3f4c3b305591f7e35f87148f9b4884593942c83c72f5c5d98bd103c62cf23e2c8bf0d7903d618e80f506310dc61ce822685fb0bf4a6183708f830e3463f47b7a23a529c80e47b196c22e141c08b688a5714ac60047aba2ba529c82145a9a9762f6ca5d88890b511d263a484468f4b1b6c16742ab855631423d1d3f90e590d760ff81250a720d722f2c06101ce1792116c769045908ae052822a8cb3126c32c404f850a013a1edc49f11490f661ed83d88f435144437479f803221aa3cdc00716911dee2ca88548e53001c90e470d80321ca2360c0190d810ba600382e885cf001c17342fd8e1a0bf2102c2052469117e075845e8ee7053c95a444f889e4c7a2f1c14d0bc51d962ae93d8845b0d1c686422b803a08aa04fc22d013d1d8e0cf95848ebb001c3f7475b8236533a3abc38727e11c566fc87148253001c0944717980a2e7416f8a6a85c3124417044958e2e125449544ad807612b238bd16f22ea12847d844378e2e3e2c24190e8835300640d44345886e31341a28cbe85c3125c170471788fe12647c94711a6c64572382c01511b51c06a84885d0fd11bee244870522d91bbe7a08273200d1b5e8038ed721cd1b3613a90fe8d8b37e43fb46a3a0163b5c875467198b22c4c19f8cac8cdf2f7c5d58bba8233046402b46698bfe1e1443288d28c7b2cf45eb838d177118a63c286ee8bf72db41a28b528aeb04d40c245298a522ec41c6837f176d14a65a18b3916750dce17d837085fb0bf41b943019a022dd4656881916ea4de464442db9962136c65342c58cbe131a0e0c37f191d06a636b81c0826746fc38092db07c903963b686290ae902be06581a9058a02ba071d31d04364be407180e505b6134a057c133000e02bc09488cc815f02bca078007240a02bc294940f000e0324180451d949a2fc2057c5fb015e001c28e45fb8c1606a228ec7850cde1474a97895e8be31b1402c447d8f0a21d2180cb47183a305ca1a8c008353001c5cd80af84b606a4057830125be17845be847c88c32df4230452d83f63c741338fe088fb217c23043498a5a301a180c0af15f907ee12e827304e23cc2057c1a9010e020410d825b25be07ec33595992b264c8c07380af08f907ee12d92df0c8606a404380810f0a07ec2ff959316fa4c8c23081ad0c4602ba0fdc7850cdd06a6ac4834904b619ac0fd8b8f01720314acc81a9086a4c8c96f82570da600bc1808336818302d4060802e83f70d2412d94b7086a00fc0fd43498692001ca078c008693139cac48007069217ec96f84fd0be1189e7a18273201517eeac4800715b917c612d862f25963faa1a4c349067a2b4a2c8c0070b1330449c18c168a87304460b84db1835030e0ff80c28a5b553461e413f826e04fc017452b983a0e345a34529800e1334a1f8adc8a4f04f409a802e81c3038423c40b188fa02c439742d9902a0b6228ec63d0c7e19c2285c52d18610aae1558aff06962c5a1acc3590a162dec2958cfa8a332f5c5e885371679135e0d0851c88e30c24189435f85ea) (ReplayFast.packedGroup 6 0x14c8698fff04e6001c2e08c9d01f6433a110c06d062a1784003959b081242cc910835701e602a415e92ad1f0e2c84083808104420aaa47dcf3b11f30a1447bc06111e700fc04948ef80c2024a256c17b095923b62dd8907290909ee2dd827b0dbb014c39744ad81021b721edc08302fa025a019c49f006612b41ed44d18b7e1342474c4272185239e00391f691c702bc676486f8826564a398c5c90dd21cc4112468b89fa141c8058f9521d61a2c885477d85820afa39ec0190efa180c304873c8e6b1d4c4b147318e6a1cc40f6886e91c302bc965809702d9232e1448732901b21aca1644c1808206121a1c4c100ad01662e48059101a0d0a452d3e32b29228614293e29023022c22543d58baa0f523ffc0810e651ebe2e287ae8ac317142e390ee8107020439980ff0106182414285610d4a168a2b0c0c901021ccc3ff80b90ac11ffe040874b81fe040442d4561820203fc2b040898b8a08e43eb88b30d3e517c33a90c4810702e4057874b01021ccc0448083005e0a1407f8101005a04540578b89188e0c621b0c5c906c11036206844e8f0f025c23040938e66020404947638c1633cc63184cd03911d6e16082b48e5f00d43ff42438466199c153844b04851c7e60c8a6908a2305a388cceb0e211ac600b801f01251a5e16f8a94877b0ef41dc8c4a8bcb2ddc52882e516cd15d637e8764897310ac3a1445f982e493c600445991422292125c00704950a9622f802e849702040578bf11836305c56c85031831086e25c86b08357140438940b18baa092a046c75508b1021e0a585748103086c4b8808101ce021c058801903a606ac10d89710102039c04380b10032074c0128697011a4e8c2f282a505421b4a34bc019016d06ae05381aa886f10dc38f467d800e30422f4ce330eb61a5a16cc2fb0ec5038e2f4941c8163032c05780e3011a02c4003867b1769038623b83188163039c071808d015e185400380b104620382058c21b0162038c043817702fa4ce40fb86892612020439782d91195046608a83188163038c0bb84f301620462070c26512bd02c6073808d0462020433e80b104b247742cf85e901c2132a058c231043648841bc811501622232070c21b0cfa03822b8cb99173a2e8c5cf8b97174208442b8437990224882071c0e30cf602bc463931d04360a1c1bc804502ea07dc127878681c7038c057861515fa21c20aac00702a9236e46d85350a662d42183c511085905566088bf11802306c5a381551839062e183818a91bb08c4036802e91b730f429c8b4a91a71ba430a473fa8ca29dc27946b380321acc39f48cd880237ca465c1150625231e0038bb48a8b16ec2db85b520c10f2e2a283ca90f3151443c82071515047e0fa811f01d921e62a283cb16091b1e12693e28797083c36340d5803200bc1e580d490074c4c19282ca8ddf21e455e427d84fa1bba366c8030d99071e3a981c6902b0b5ca47833c8f4b3c347d3827b1edd1dee0f581f508d20612328cc61063917e62dd94f30bf111068c08f5b208a11048d543cb902a047a157c233079509a613482ae85c3133417045a380321e9223ec5a308f90d1e00c877a846b08d4328416f868e05ba1d3c789074d02c610d80b083f31cdc0fc4637846a18da1eac48707a91d961de87648fdb1fb45d648c581a60c5a460c3c7198a0f1245ecf291e5e127479048bba232364480d438f871e016245bc16702d23c421a5c6d70696440a362d3f904ae1d7c36246d1a34a1b449a247bf8d322a3a368c6d10daa46ca27ac4f50f7d22d622f83089143228425084871f8105c60308170891f3dcc820848f209522ae5068cd117d52296450919b091e3f12450cfcb234212248d7469b849e1a6a396c24f0e59158e089856291332a8465982e51a09225e00b8bc2911f0a6c16447118e22410a445c53b1ed20b123d7d49304710d5e9888356880b30e407780f308090d5e1ab959b0b261eba3e0c1eb0b011b661398a728593112c164469b85861cb233cc69b0cf214d429c8d4e87b30f642f943ab87562aea360c03700763c220dfc23304a20b0c36c4183837e18c2066c0bb019a084c381818286af4c44acd86c12ad20b220e0c44b0599031e06381c10f820d5c1c380c68cdf295c5e9845117a103c67d68ed71ee503b607680f08bdb045411b41c78eaa17b20dfc1c7037e015a2fdc66f0bf640a481841c1838232ca337d05d209e40b22f8d01f294e447a1bbc7530be10bf61bb931b05f918c60098bc08bf7127424290508be31d643af85f088eb11d4a4644d189a218c21c7c62306de23e411b438997a22ecc5eb922916790cf6427852286470cf41914345868a19ba1a5d0e7091643e219ec5fb06960cf45ad434987120d221c5c55502650e261c48ccd071e2daa1c4c38b07122e4a223c4470aad05b60b6888b111d1cf6359873c851f1dfc14748878276221a449cbb917aa2ea45eb8b3d02aa2f2a447c16d09a647fa445c135027a2222443c0cd0176199c95843d1815a0f4243ac587248601aa40fc01716891ece06780bd0ccd1b760ba852b83ee4f0a224c4490a5505b6335958902d911961069240851f0064232416d850e0a3c0b686dd09f251943c5866d0bb605b42ab84f9240610d400c9373017e034432f87b31ed20c5c265801f14711ece49792850632007c08e92a10995161600385848f63))))) (q (q (q (ReplayFast.packedGroup 6 0x4c489b41d999e6031c3db41b982aa026406782d7057a19442e685c9043e02a406881b702fe0c4ca1c81b904ca4adc03083310e2906e604082bd0cd64f9c31e866f225d06de15e943901020a4457e819d8a320af415482990a5217c42aa93310cd616a445d415581320af432885c901a2165c1898081015208cc3338ac306da0554017809b0229055600f8085020601840ec8308819f034c04c409b83e20b0414481b6813302040548c4101520264a8086d30102026c9fb80cf0d5e19441ca9223030e13340aa40cf810202a404d93f70132540436982d70b920a44067839506ce172404093d715fa061c26682d7037209640ce831b09e506e65df8892819f020405493f70522061c26693d706260bd412c8281112608746c08c7681370264a8086d30152033c121839d05f60c4a04cc0a904661aac04c82130f66043c09d82af030a0b1c15340998132020405493c727ee061c37386e1013618840dc409b8d561a9411988bf0db6026c1c78075062505c624f888a826707d497f40998cf605c40998a770132061c6b588f6813302640998171063a1ba43c2801924461aac12341718d7e04cc3c292e5061e04ec25686f082670204099409981020264099d57f14a50266094800725ca0c3435f835f073229dc00c87850c5218149758099076e1dcc53b80810276084c55c937f25ca11dc17b86bf06be488c9ae874502e2159c226834f026620f413885490ae11d6645b8c52888343f48d784410d9e46aa03cc75900f11cb600a80250a6d195600a8025111d18de0c3808b03a5189e1d986a9063914de39687a082a74d74126875f050e0b3c0a98810895714dc25543a7800e189c5fb431b843e47e2080c64324a20e9c5ae40ff803200b407f81010caa045418d436d86da028c31b47a5892e1264130470f8ef647fa32dc73301021ac441d464188fe4d8a2b2cfa91ede196c7d38fa30aca19047d0861b11f2003c78646418c82109c7cf45659f023dbc12e86411f3e3e8c7d48f6f084e15947d0465b9f463dbc4488f0d2a6a17bc44887a51f523c347b7865b0fa647b477d858b000e1c3a448c31d0c8251847cf42698fce1f74134488b893a0982320cf89177a3dba12ac64104aa348243cc40527fd209612782c88ddf518c2cb946e83ff07fc52786ee8f7f0214045802e8deb12d4279412f825e1bd2233c4b529b904b609684668b4703ec55041b58b46026c0f581b48d2f329c34b8bca8cb3125432c82e1093e470a350c5bd093a1c84350478f800e2ad45cd43fb8ef60b3a000c5d32a2e209444d800107f500a601487bf11550d06a3b800d06811cde25b84f2855b1aa4156402b80561e3a2f4c5bf246d0dce27685e8833f067c1b943cb90f215a41e540978106025a1f2c1f107c914fe29f888a84d709ac38c44478e6e111a1d3c233074d09562ef8254906316c420e81a8855b0ecc156478f8d7e1e3a38bc071110d07fe0ff8201040629022f3d56b0521131626384c50bce101a2cdc25b0e6515ae5a388db185614dc6124567800e1c5a228cb131486114458a44d7995a114465744118822411c2dc9026882316ec2e3916087db0c7419bc52727dd09d618c8cf72919098613a82611ef909d67be827304ea2242130c007113e55f47ef85671e2e010c7ee83371f96196c2158fd907da3f5c2b5826119fa1044ad1938a87db159c78b83ed0b36164c7ee8fdf1f96196c21388cb08563f647df8043066e0984a508fd109ae483a130c5671e2e010c7ee8fdf1f96196c21388cb0126096c7df8f7d1f76174c418826091973efc7e5833700c61914a598fba85070a0c36a8169254d159e2b380fb1f95159e7ee8fdf0cba001c4718a9d066f3df419b8f1704e6001c2b3803504761f549188fdf0c9e232c91b8fbe9197232c2138fb691970cdc78b84e31fbd227e5398fb6866f0cdc33548919e2e0cdc7ee4889847e118242ac103012520ee44483aa866f0cdca2e8fb6866f3df45de8f9c866707d419b832482af055c19947fd8b7e066a3fdc7850de11da66598bd705be2a823a5c04502821d2c44b450b8fbe1ff222dc45b0a1630f2225ca4900c2232a066c0190199043e109810f0276061400c87b285b3006406f87c6821f084c00c810f073a04ec0fa84ef019e0b64225410f8f66043a380ced71e3a401442a90128a031404380473d8ba20c62156c73d055913060f581f50981120e41d848322351d869bf93fe89870ddc26145f783d607d40c241c999e6072463141b58b3e167422981b50afd0ade2e6949084ef09dc15b428d8bbe098e2e494d2825b19d4084920d116649dc096869f0ed2058c146423d8c2a4b2c0b642218b8a00d413b823c80a3434c3b08fff00a243442dd822120ca175413190cf0cb617dc44f92311ffe00f485e805121a2433c0038e8511d11d86110906500a243442ea8fff04c6433c130c0070ff62242028c22120ca23ec79d80511ffe09848678903217a171c3b04903a9160c62480c0832ab123fe00380fb193923f6020817d1ed108868698fff0442434413a800711fe23f485f90cf2a3e20c447448fd91fe433c21390c31ffe08848688275000e3a1445388fd116123fe7ff822121a209d42dd800721e242f247ec82f0fb6566c004ceeb085e002247dc8fb28ba42f400388fc91f73ffc13890b28443088447d48fd94e63ffa110c221217e) (ReplayFast.packedGroup 6 0x51842d04067839e0adc6b3404b894a002e05380670016012c24c8121099a03060c383851619029e05380670b31029e005804b093205940fd40678a5e019c005804b09320d442c14067807e019c005890104b6012c24c80071dae14ba033c0030016012c24c8dcd03f6059c715400b8b4e002c17a81ce807b000c257400b899a000c0e7803d0d0a169c02292af00ce029c00581f70182054425f8e49039a3da2005c045039e029c34292af0032044c017800b24b20b6403183728017006402280a7290e3da42bf800b0ea62f8a060c1cf0d0a4abc001855f015602a418781f7097e373470b8e0f02863a0a053c21f04323da2033c1cf0d0a4abc04780190226516c0228067014e079c0e28f6902f2087418880c1005e02ac2668559017e175c1a484612b82371a060d3d70552529c29740678032044c0228003014a00bc03384ae814f073c34292af011e0064a2d8045099a000c06081ef014e06f40d0851101423da4154925900c637347498491273d03060e78685255e006402284cd0006156402b834323e2056425f865f0a7e521c0838dcd1d2630d40e68e0f092239241588c24811f044c02280811ed200640de81c501821cac0ac8056807b169c047803d02d214c2047c08f046600f40af82208467166404185828443166400193ef00c612ba04dc019066d00f6297803d013612ca0fdc55d0ab2552ca86409b8aba156423f84e50ab61574433886d10ae20a43e78462811f14bc047803d013612cc2cd8640813716e42ae855902be0f9c414886d09ca13a423f86d51c69023e0e7808f1aea11fc6ad950d1046215c123830f1ac1023e2dc855d0ab200dc04783e9105221b4272816907f2370a047c47f0965000e001808f058e012c25285830b3216e401b82830a61023e0018583009607ec047855d0ab216e42e994a3106a1e4c436889b0b4e14c436a8b1b253213a42a7825b02be026a0fdc04b00060b1c77494a30f260bdc6ed408f858e12940258003093208cc6f1804b093208cc00185c70442059c71d404b808e1682001c2c7008e157c2ae85a1094a13dc2df81fb000600fc04184bb085215bc24883e30442208c0af879305020fdc2a7804b050a023a0fdc0470b4216642df8a6703f5000e2af855d0b7e56fc001882f07ee208c92b42fb814a029c3a042f790465412163c0470b420b1c2cc803705ed0b1e163879310460bea163c1cf0502528c16342fb808e1684a82852e85ef07ec3c9882307ce16fc27b4047808e4dd40e742f5a9021682163c54f1be2160a157c48d2b69095ea4784b2848f19fc085846a8467091c74842218abe15742ac84e510ce21b43c9882904ad073e25884f704660abc16384b305ea168424b84a3094a169c0e788fd0b3210a4298852f097656fc41c822085eb10ac11942c789160b1a157c233055e0b1e21585a0855f08cc25884f70b7a14bc01e83e9104620bcadf829f885212ea119c4b109ee15bc14f82af0b42390443d882904650abe2b7829f09ee12c4213887709750a7e27b84b10e4216f424e84a10b42169ca458583084e12ec32e862c8503157c2ae83fc84af3ac41fb42478f32528a121c4eb0f2d08cea86852e844b56fc8f585e883f7157c2ae95ac83c7001c8f741dd80a623fa0c9c409087e47c20a6c5cb0521033609d8193029a03320ecc02f08de17f20e3c0cb0cf906e635686a70e1905760ae9490836b04a4166419d8f821d220ccc18f06c50616a9a8035152105769b3854d0b9617343a183a90cd60ecc6994131824210ca074c16102c6077204dc0412a7d002e0de813f038a002a04cc2910b92524404c8233033202642e4806f05ae5404112948f0d061a041b080af02da173c04d82bd0ca2034c2d582c1044e216a04dc5cf02da02bc12d82330da61d6c53e85ab0676093c1608651103e089c27e850701d2015c0ae84c307e62234998842906b21a2c7b288f52345026604c84610dd206da04cc0d3053a0a6415e806f0152026404d81fb019f0b0c19a409b8dbe1b9437485c90d2a08cc35288bf0bc206d426e81e28133172416b8651044a183c0228631060a564c0b6406f81320af4067809b008a08cc0548667010204c42938185037211a4a1c9481036e2bf40ce8e07043e10143e3806f099a095c44941b988d250e4040806123fe0eaa0dbc92f0449061604d82330152149c042824f050d04c604d8131036e0a440428184836f08cc0ccc85f0d4a1d32098c23302621ba442f85c90cd222fc29e85db07f5061605482330a4d04c6067809b01320af41548299088604c41328afd058201840bc810682630484a1c80810a5204c421484452a4a32542d48b3f17ca2cbc5f541318d96066428c9143203e45142dd947c813704c404d818709e202643748291019e2bf415b82bd287202040ce409b81320af404d8312825f155421486fa813708cc054803f0cce04c404c8081025e06143748299013606da097c131013207ac0bf81b7053e0dbc17d803f015208cc0178c5700c21aac45f86bb025e1b940e341b78d0e00fc09880a9046606dc017830900c229da0dbc13101320204358868702ab1aac3864131819e026415e94390552057c05482330ca20c4c2e685c902aa087c06881b702fe06e412d8085005e041417d82f7023a0764946943b018e159409884830c2e400481190210cba31aa098d01d223a)) (q (ReplayFast.packedGroup 6 0x16327808b2afa01b4097813300ca139c305818b01ea02bc0028037025a209c91894fb0b0e18ac7fd8727204a501c15e8a68825b0fa40b385fb0dea40ea002c4e70c16193c045957d00da04bc0998643031603d4303860100090196273860b0c9e022cabe806d025e04cc321818b01ea181c300825b0336064c002cf2f117a18ac45388af10ae20ac1f49219000a3c240329471025a13ec79284a72961066e045957d00da04bc099818b04b64184796849d00a64ec4824413389ce01b4abe808b025e03d4794860b20b6062c12d864f026640dc0c9c053006e0f9c268819b1046162c0af879329d251e2099c12f00da022c07a8f29006e416c327904501f60b4c2179594825f096c539806c825b0064089812f09f901b607a957d0116096c096902f1eaa05dc7da806d02be04cc0c5917d0a260d0407d9162826701b40af812d2afa05dc7da860b09ce190c00380f522ee40bc12d813321760be4279848922d612dc02c41338c1603d4303860100321a1c2d881332a0105de0458176825b022c096817780ca05b2096c1a92afa05dc0c5860b09ce001c07a808b099a181c300825b015e193c2f7842d0f2a4afc3c686730342064c3eb87d511661fc4918812d06f60af417481cb036e1b1c22641cb9f5a4594475915e825b001c2c3812d22f2313c88f41a1aafa03d4057801902ee1ec404581a0835355f40bb818b000e03d4045825b0c9e06a445887db0fe6064c7909027038703ec17441a9a9f6161c84d8721213106868168f212062409c39085a2832708eca4280351e1d05de9c08643013104be3c5812e82670c3414740998c0e182ca47808b071a10d43c58098825b1c843939122821319d4084812c81eb139c07a92030efe182c27984fd02a2022c0b680652562134c20540f58c1613f4a2684f30c0e180400c8133101a1b2443583790e7e1f34237846d0a22094c42785490bae019440a8831015200bc06880f482674e04aab84350c1613cc27e81510116181c300816d00ca566c958941d0aaa523c286846d04ea06a202cc6070c16006402c877f291d04be135871904be105c25b824481175174321866d0f1604cc03680d50c1618041f5808b010a02bc00c82fb005e10d4aab80d302ee13cc2aa846f025d05de0458085005e10b40bb817f02fa0214279817b099647d46728192826710d4142860b0266519499e84f8826702bc1428133298e01742c2413383420354142860b0c0210d432187950f1613ec16593e323fe09d409941b797e2306c2328c00834305f406a831d28ba139c30584f302ee10d414281a1114a132a0d0c0d5011602bc0d082fb289d06860be8085003210b40f0817b823a0c620a1c11d2509029656c8c1b17e241b460b40738bda0c62032c0a5003a05d40bd81f7003201cc032852680e7182c02280af003a02940a180d302f6139c321817503ee522c1ba807311ba10d41f5941d0342145c18341a188f215542d283e4828705d40bd81f7003212b405080650e05047e40f8316814b0074036c60b09ce13f200ec1a10c0e02940f481eb003a070c0228019005e044c26282c50286212a00ec04500320074036843517c5029608f8045050a496405281f1070502960228019036e02940e1c0a9262506de209865f005e015c08980f30989047e0d080d3015e047c3ad8356823f07140de84130032190c08f41a1a9160a1412d876326fe001c095c12b14e63d4c8b9914d0b82014c47f8c0882573c9c8159057206a014c4e380fb1811047e0228d130ac600ba06acdf1015e1ba42e480d507b6155c49788e10d6206dc31f85dd0a36111c095847081ab1ba406a878b023e190c1c6411f886a180400c86e90b921a9c17940d58c0237c400c86e90b9213cc27e80d502a2022ca3881a10dda190c1c6948f0ea61d44a0e865123ea073c0e1811f0395073e429855483430fac3af81a081ab073c14781a1061a03520e7cdf10dd21724376948f01aa2294a0e41a18c02006437485c90efe0bcc02c868519b6507206acdf10dd213f4a388085011613cc0a880af0ea61d7c25b838d06260ecc17d80d482e31eec0354099a83a02641ab416b8dd216b437f8aef0e61059e2e194aa82b302a49fb414386ee106c26240e980321b6a01ec03d01d220cc35383b502760c4c2a9813b04260ed49cc8d2303aa24d495e81f710ba00fc38a8061067103a6399883301a61544a5684608007000c074413f800610ea09bc00328b1046e001816a822f000c3e440df8006079205ac0030f39029e00187ca8123000c3a740678006237a025c003112900f601e8553076a4e6402593b8807b20cc3548007075e034c01e855100ce154c2be8019012207140de8137017a04fc06f8413050d024612d868a80cf20cc356949080970ed47e3403d876a00f2023c17d052100f62a981968063017c9f7402d85c2125432c81711fa5002e2e481ed0b61000e001800b2afa1682005c00b094a00b4001803d039e17242ef86e90c1a193c27b856f000e089414f402d8a5e000c01e85df039e155c12d85c90dd2183400387951dae1dfc24282568007000c02385a10a5e01c401888471b21000e2988599009600fc2c180670006073c257852f00c600b42d385af0fa2215c15784b3096a119ca9981170236111421f88590d120242016c8f302fa531c00c874b016a00b2033c1cf00ce) (ReplayFast.packedGroup 6 0x2dc253948d0c1219cc3478243029e04ac32b851f06b104ae004814f0a3e04ac1ac80392019053e2aa833d08321094a2a873a8257147c1ac900d28d2444a062c1170bc203142e4807902561842062c0730b9207d438685a50bc208c445f816680e703142f0806900e6001412c832f027a053a062c04f00e755f40f481a924a201cc0c986bd027a045c03481f503360b3439e80c504ea064461340c58d7a08c468980c50cbd06a603981170bc21834317800717e5064e0d481f5032506a62e481758bc2059a039c0750bc201e409e819b0bc201cc03c813d03ea07a40ba40738bc201e409e81f503d208c43758129025e01cc0cdc32f0631053e03c8318827b043408b806903ea07a41188045020e00bc61a81b4822f04f408b808103ea04a415a82cc827b17845be8285030e04f408b80050296053c0fa81e904620c640ba86eb025204bc11b417586322bbc42e8cf7036904f62e481170bc207d40c98166822f17845be800503ea08c408b85c90e1a169445f860c822f17845be8285029e001412d814b010207d40cd86090e1a169409e818709e21bac18c82a90bc2299408b864d28aa55f41a5413d829605d435e813d0a6d066e2f08b7d029e052c0cd800503432bbc942419b82ea17845be81e9050a08c405f82d4832704a419a81b481d303a4166403b807600e4461418b8b3a16540b340cf819e0d5a0c4ca9f15422a6c542895914a1060e3a8858082ef0af403a41678c2600143064141810655d2099c5c50b7a416a097c505047d04b69bf8286812f00fc42a404f800a1e543a9812b009e118404b8151099230349ee835f0fed025e003804f0f2a04b43c5801d09a9013e02780050f2a1d4c3c6812b025e1c3c2f08b7d025a1dfc3c5801d0c861fb404b886523ba4ad49c6818705260a649f4832302420d1426d84cf0a6a32643ab8d42825f04b409587950efe1e343c58753000a007432180af009e025c2c8928723fe4c4c9a4886f23ba084c9f482bd0601013e096812b0f2a1d4c00e933d025e013c0e4412f8c864fe400c812b0b22061c989829b0a4d04b609587950f1a0014057870f0f1e04ac3bd8643025a040c3ca875326260a6c1d1803f0e2904b609587950efe1e34002801d0c8611842c891ff26264d242f08b7d0312084c23082bd106e14a47a5901d227e44bc2e084e303ba4474986912482570014399846101a2190c689812d000a1ccc3ca878d0ea6007409583a7025a1e54321801d000a1d4c3c68d13025643ec399930d27fe43cc097842721ed04be7a180fb000a02bc218883714b104b63ca878b003a141a095c8d727f21c52093c5c90479045e09393cf0611025e002809707461c3a080c18f01be203c1b2401d888617fc00280af003a1afc3fd8861262648bc199877b061a0afc3c3401d888618142ff80050c8602bc00c880310c228c438e829d003a1e1c1d1885509820b3a04cc4ef2555002604c8f8b2afa02640048f8a81333e6c04c8f0b1eda220c12d825d11ee3dfa04cc3e101323db2076c5df00f100260768f0b0086002412d88ef04c900267cc84271f3616d47c88663000e3e3c30d8e8526d6229c45888a91f1a20bc3ed91ed25aa3dfcacd80091ed903b67cc8f910cc603ec33588e701962a7204cc0070db23e2a03cc263000a155a03ac007173601d404c82e308e501d643880f501da01e4a26873300ea13f423040f5800e3062076d30900f1026642080798f1e02bc463401d8f0a18142ff8889100601e4311801c80eb03b404c825b26221e241e387f700ea06b2076cd45025102663c480ed013235143cd40998f120f340f583c701da181423e825b0cf61ccc080864326261a346a2809881db096c33d87330f125064984945504f902868d68723235d02661b5888881174d3c08b406d800a19aa032c805047d017e24392ec80b305f402e805f030500ce155845e803b1a341534011912e01040a04005815e01943218011008a001400e8033112e1e82019c00500660042016d26900624fbc02e80a08023181ca4880110c161e543bf843500ca139c2838643000e1804002825b005a304406980d100da10a420c835922de3b5c829402d8c0e524400887950efe10d427386430c020014045805901a201b4214841906b200b2036c0190fca10b412a806d05d603b202cc08b00221e543bf84e7000e15ac02c408b80221e543bf955709ce001c0698e0508b601660168429088900b63039491086a019430584e70a0e190c0028fd322de00b42468059236d004630080110806182c03284e70a0e190c0038607000a02bc12d9491025649a444b803f107d004630587950f1a1dfc21a806509ce141c32180070c0e180400280af0032096c1f980592922022c2d88099089a034c05f80d1044e2f8cabc8011083a0c1a04cd15d208633ac76b408b8af22aac045844d0e21022e06980bf0aaa2064216406d87e6131c0fa884a80cb00140328643030e0a141fd40658c86001400e83fa80670074143400582ee01b407a808b04b60194002905b1e5a3dec808816300663cb2002c0650c1605dc321800501ea55f427380991ef21cdc02c409982ee001c036808b00ca1b0432180050c02006432794f90c32002c3bf8098800b001c0024065ab8201b2002c08b2afa01b40978133031600148308f2d093a00dc1f4882d0fe6096c32781c32091))) (q (q (ReplayFast.packedGroup 6 0x7ac0fa80ef015a01069f18019204e41d412d90e7050e30348a58ff30fc21f743fc87d101fe3eb4022804110a242dc478915a80ff0a2403a407da2c219ac07a40438d6a010a020c111046a0f44164400f8082020400787050d6201d41d9808d107d003e1e48041012601840bc817d061e1aa40ab84530c2a09949f38ccb001d01e6675813d22ca126c7d6401580fe01f40588005051a006437485c900f2062c577891d02d6178405793ff085a005421180cf0e1a09bc16840cf83e207ac0c1851e815f1ba40588005051a01fc03c85dd283901fe05880050dd2172405780d300fe23f4aba407f816201fc2e486e9291e02bc34283b30162033c002828d003205040b280bf057e189409384fd2aea0c4c08e812c82cb02c4002801902d505060588005003205ac21640af8d0a033c37485c9291e02c400280af00320504abe8165197a151c34984f503f211d40ca84fd032e12b41894165807a207a0a0c6e90b92523c0588005051a00649ff81410c4a02cc2118c550a8e0e7c38481a709fa11bc3df957482831724374948f015e050465e85470a961c1c20f8a89085905062e486e9291e02bc00b93ad085a154c40f4127832a1e040ce8422816302c43748126815f02bc37485c90281058e7a781631f5905762f0816702b70ecc39a808d02ba165c617876d27f2056c022871482bb0e8404685f282b70ecc18e415589e20a2c3bd870c8117063c045414f84a24f8a0a1c229045e3ff209ec7a519d5002e00586e5017104b60bf83d10f7d0336159812c81770064066813b042602142fb80bb0c6d04be34d828682570e6c35c41258b2e167c1d983dc822b18ec3bb843880ff518403f40e1a9ba0382084d1b32106045485240f58cba03d2028c00700a21ccc12d81250896042437980af236a4e946814125a8ba04ac8304051800e418402888f721160974097945d02550146042825b02be41848e3911700a223e48e48125021204f4130803901fe1f643eb87d30f6a201c8f694e106a6545c8e0831f231609d41ab413d81020064018822b0a4d014604280810032001c830828900a200c411588512afa46ec9cf917c80a317dc2c2826120c200e488b91c701fe1f643da94e123821f5c403908b02be04f43658a771b0601443488142827b09848308039222e471c07f87d90f6a53848e08289000a2bbc18e831907360af408e93bb061104be08486f317a904ae539917c824b170479541199a060d346574117a092529c8b141158c3a1ca413488a682134454361800e805b0024016410780261b12054c0131049005600a80a881ff001c2fa40fb806a078a067c1f5019d039e01288b481ab190c40140cf83d2086a064d279074a01d2062c24310f103063528154817b0c740228f6281530094054841480530ecc01440b785260e22051c0050521020e14c8074806305cc018404b872a0dc2021c04b110100b6003937b15c9002603a812912ee2e2412080090086092a004c075025225dc016800900864934003803d168e02040578ad9055630646008c17028a1de488681c680874d9c004c841001201d40948b89048225dc12592530012001c021812900ea25dc49680af0106475c60c4043800e010a004c0070012010e0408ad880671bac09786e30af5002603a81291712093c99380e7001200cc10a8106806704a403a897701ce4c9c5c4824f0012041c11180070ad602049268589089200ca004c1c700ea04a44bb80c9000e2d1c092924d0102001c1558008805b001c094807512ee2fc2000c4a900010046008946106390046016804328c25174213842b097202dc00c801102fa05e40b980a305721bccad181f703e219e40e9914321ba44c480f80850c8a09e428a40a3803205e40b981f701460cda016c019038a06f406980c9017a028c381802c81630354469400d8fea1f74190826d035e003405840b98b92059a05bc7ff017203fa03fc291000a1ba42e4957480fb1ba403c85df0bba0b5c0ae941c80f7177c25e407798a61d644394073953e340c1728cb0801f003c0398074801f003c12d86f680e70aa4805852d001f003c7a180430c5e479a034d52528a9003e034910f21f6109c87b861b001e402a034c071074d00ee034803b00e60e8c2f08079018101ce039803b0b9201a400f959304b617841d18025002e08c403c81670dbe033c5f18007030e002403b8ed70d460be458790e5215e12a408e90e880e700ec2e48de4807700ec00b9306807701a401d8007003e564c12d86d6807701a400f959304b60e8c00b9307000e002403d937f094e01cc07d803b2026400c90c8823105a215c3d483f500fa4024a368384807701cc1f78009007617bc2b08ed7290a49f487787d10fae01dc42b946d021243a203dc00700f603ec039c0731e3901ee00387011e7e400c872856103b901de3518009070a0594039ced71e7d01a603985c90bc2005c034823100ee1b6c9d6807902ce033c21b86e500f601fc42781f280ef17842e480170d0a479c03c843680e7005c983800902f63d42034c1e9018a04f40fa8119016e045c039807700d2031409e81a0816f0cbc062813d063101a603485e1000a0964969804e80ef045c03485e1016e001412c804f02b601da05bc6cb018a01cc154813d022e01a40fa81e903de17841188319063a0cbc08a85d107620e6c1d99593250a) (ReplayFast.packedGroup 6 0x1334a4080318da200b62e581748037006c0168bd5029a518a016d481099a012498386f280471bcc1488bd48037006c266831128ba46cc82580510a8a001ca3e401b80c21334118869528ba1bcc0038023208e43fc2e2830b0472432c00d87d70cee214445988070d3e124c8d581d10a7619ac040805718e601ca011c4cd0d2a517437980230cba19ac6814023800e0184118802d0046124c01888510066174c2fc9048806746b40e8853b230605cc0bc83d106ad00c6240919e805b001c34a858d0bf20c2c0dd4023a092001c2db94670f21007637986d105122f5200dc01b2339000e0008003291652048da828902ee0422006c4870a1d000e1858001009207340018f690102117408982c88007522c0a1842b084e007400190ff20fe432c8ce918f0642121c2804003801a000c83190c5219a0f54860400da0ce43e488083d521e9000e2db86cf000641ec710907880071b3c2db800d000622e4390805f233d00760a1907d21fa46ac8648133233646b48c685d50cee0f5c478861b00a9006e2408088801f000413e945d0d99000e33b800d0d390006000800b0006177c007801d0b92008c30a801b2b3629c435e82ce8037002c0008003001e008c30a801b06ae0a6c20287f7119a03443ef40238006003c027401d8c2200740b3400f803600041ab829b080a002c00180ed096a456c00787f708020c7c81391650002002c14b8f4f000e00d413985c504761f443fa802321ce00b47d6816311a100b602282348047459433a90b702160bc2007c001080a12d48ad801b06ae0a6414d800b052e3d3c00185df000e566caca840720ea11ec00f810704ce458c18490e7204e42dc19081708017439c0008003019a006c018931105360a74222864d0002000c0078f4f0046409c01680fb0fa2215c2ef8019094e002c8b2803311ba00e40888113216e456ca35848726d900e6011801b00624c4414d8001006623740828003204e177c00c864d053a002c8b2800f04b6001c7d6816311a2185c8ad837d00f100ce068801a80630004acd80238002000c143800f91423032001c66b22c2439c13f801b000230fc81380031f5a16bc3ea87f105ce0f0488c82bd06ad000e813916121ce09fc00387910fa21f9c011916121ce09fc001829100fd000e000807d00c6026a000d14b00fa00640039027001e096c001815f0bc600cc8b0841104f63d3c87380391f5a00c4a63822b10a245748ad86d5000100e68b08007187e23b2019d027001e00b400185e302be096c8a5800700661b747a740238036001c14d80ab004500ce813802d04b6006400d8007007e0a1483a86550bb2016c333843d008200e40bc8fac8007003c12d902727fe452c03e80070006112c016828503ae41d2001d0e704b6409c1e98f4f006a014c01987d90f4e2c448ae800322c5008e84a88c922a5000e8739027052200548b28f4f00661f5c40988b30fa200b4051825b0fce409c7a780350036001c732872f122250c40b1820702c203dc022802306f60af40e690950c3a027c4648003014e2dbc5bb8849089d008e7d6902722c6006c0038e6522320f0439183930722034c0c78f69016a456c3de83030365003e813800f0e663d3c01a90e704e2452c00d91630b8203ec3e887d90fa61f743d391ed1fe62c4468e907522ba458400a93cf00460af416182c1062a0c740498111008a11ec3d18308804701f400787331e9e439c813827122c6452c2e080fb0fa647b468e9161006a1f643d38b1122ba1f443ee8ff320ea17843f3805307a6006c0038e65057e42541bd83a50762187404f81ff052a027404680232b12555c21a80d50b560252046c0031679003e046803f001e190c42a400fa04e023401f90e704e2452c03e8bd3187e02941ed86b110aa23dc0078615059201bc35e40a5a1ce09c47d680ff0fa21f747f988f720e90236873808d22c5024e138801b0c9e4c4c3ae82bd07824462046c15f000e452c8138f4f00a609c42e0872e80ff30fc5e9407d8196006a03dc24100ea001c12680a48037006c03e916280af02040af807504b62f741df8354803701d403f902721ce0a147a780330fb21e9c01a825b000e002412680572296006c588915d002a45943ad8fad02c6234413a915a806703ec016c5c122c5006e09482cd01d607d40f59095006601fc03a82851e9e015c8a593ff0012409c01a90e7000a096c00387d10fb21f5c3f387a711662324588915d002a45940168163008a0704089915b1d16006c88c830322bd00b60038c19005a28f456d9309022a2b8a019c07f00ea0a14004812900660b340f581f509a64ad4295403380fe01d4142824f0462023403f8075050a0024002823102521d6c36981870b2a00cc2f3405780fe01d41278285046204a402b81eb059a01ec3f7808d8542149c67b8015030d01ee094805703d60b3403f807500120a14873807b0eb6058a03dc12903d60b34149800900fe01d42f080050462001c0169309042e2b8c5a3875b297e2ba49148ad50546002c67b405780fe01d412782851e9e439c0028231011a015c03d915d02d2024c09482cd088a4f7405980ad169e00b2056c64903a5015e094808d059a01fc03a824f050a439c002823100ae024c9ee81a306d201141e28163030200b2049d59b00fd023603f8075049e03cc950407f80ea04a403f82cb059e)) (q (ReplayFast.packedGroup 6 0x3e1401b881c80830efc01a85e500762a84018801d0a12559201dc3bf006a00c469983ab001b00340dc86ad0d5203bc52485e680730d74ab240378f860c9cab24035877e00ce0698d3280630efc1d58d3301a2034c05f85e5006600c400f8085025d00c61df8d3300660af41d581530032149c018831d0c66189c037403380320efc1d58d3300462a040a983572622178c29380310c66189c0348aa11086549454d403180320efc1d58d3300462a041bf815314ea00bc54e8f851036207440b88010f862024207852500620bb49ef924b03322a5c54c86f903b100c61df83ab1a66005c0168aa080470344011402f877e0844104820315360074ab68a508053009c6784025877e01cc02281211a660eac00c8023004a001410682e518b6472c01485e506fe063c3ba881d0f8606c2016c5392ac900a6090803d0276341400e822d2ac9009600c83bf075634cc022802300e629d43198a81004a294401e813b15420074ab2838109be2362012c019077e0eac699804500462a0403986b5166a080c1bf87751036205c3dc80250a6e04d400e9565028a030a012c639026e1e7c550402385320e6c0cf80a90549005e1d98315062611a40dc400f877e01cc17283ab1a66054c62d86b52396083416f82ed07b20ecc002818f06fe1dd440d88170656200440481490652228c124829306ae435a005c3bf1a660e6c1df8d3305320afa002cc7f05ca322a001c5cf000a4204900800b000e003c0018bf90f124b0c60b400f9b02001c1cb8c168007002c00180072612305c6448cff284652fc1d283f116ea34041c390d88017008c0078005000615a4a2a83970016290c57a820f284652fc00b8abe801715a4a2a820b004a0e5c9009423297e0e94526800b11822de430f8d06804b0e5c9008c43284652fc5aa938518bd008e00780050ad25154001800715b2306c900851c801f00142b49455000e4944ac1878903d635140948b47059a52fc4728293001d005e9c28b18800b000ca1194bf261200146a283a525860f143b381fd27c61b1c9da8241002e2c646828d071a02140c62f4017a6220a4c9f182410d8e005c67f8c8916ea2c4c64d8c58802f4c4414986c7002e11449fe933109c20d64a758885110205bc4048c4326f22d5200bc00b24522de45aa8a4d157d002e57a8c8d149a310a002d309297e508c00180070e3e305c60e8b4727c64c4403d829310c64944914804b17f9000e003943924c24ca43c18003284631cc1ca8b470e3e305c60e8bfd0c3e4c42001d2610f061d9c99494390cf6001c63983950a8630646078c1714d2307460d8bfd240218ec2bb83bb0dfa010c5f8400180360a14001800528aa0064699824f000218243138023030e115c44384ef175e0054ab2870d06321a3c005801701c1002e12d8459091e15542918d91084a002a011c003000a34cc000862700360a1419694550796007403b84cd002a0c741e7837b073622640118b67195a4e1463f402380460b9467e8b771086322a011ca7505ba2a6a00ecaff162a0b945214017804a005c22b8baf029651243864001800a34cc00d8285065a1784001800728aa096c57785e7005a02e403992850b66056c0008319020a00ec08e804d1132007434c848f1e26098413b91a0803b2c24078400380360014a2a8003000e0f8408b85bf2b360a1400e83e104b636443d582db1e4640cc0b480530ffa412200ec00528aa096c6c88f23119e20b43d48037008a006400d959b206653140af824f003a34cca11811e803b034c05f8f69005e043426c401b800a51541438c0d04b651740008d9120663f9416d8007003217bc7f987e30fc220ac459801b068e195400e8f730136021402e8103020e18e43aa85db258619c4a4183cb02721f143a680c1099a0164339904b0cca1a84822401d8002208490c87ab002a412a00dc1291a660b2ca118158801f30749148bfc801b0ecc05e400380060004a408011001a10ac00d400d8002003c001842b00225204a3185970b66109c00e91b5209246b48c8800d253a428c11c87d10fae20bc459949d060613fc95d919e801b0034a4591b1235a4124a4091b5084e0044a3185970b2a16cc00382390fa21f5c3c988b30606467c08986ef255e4aec8c184a7265a51ec36980291ebd0076006842729020044a3185970b2a16cca45801d2096001c213903d208a47ec45388ad0f2622cc0118ff50062410424392768063522c823842702261bbc95792bb2066129c996947b0da63c8c014c17d1189008e0d58713208213fc3a3401d857601ac43a87d5246218d430d865d231d0046a4580111e9244cc80d91352a6a1f54918842729e244a2006d481001a522c00e401b8b1e0282006d4810092006ca4591e70de6165c5ea8315001a018411a824d01cd0036a40948b0036008a001c001001e0034001401b8d9600c2006c01b290200348d4948b0da20c2c86386772086469c21591a30e42001c3d7400da8c6165ca4594810cd6003437792af0226073404783170072057c02384ad013200cc1d28028801b001ca4580490cd6518c2d98593290207342158427061600e41488bd300ea223482f8e79017e110411c80350fa2215c020815f006600340c290cb233a463c2438738808318c42858258807305f43a5400da3064604006917e80673d848c2904b030a46ca00dc01b0d96) (q (ReplayFast.packedGroup 6 0x13a005c66b0001001eac48000800b139c00040038002139c00180010c860064002800700ca1c92003c001000a000c00c8007002a0692003c007000201b400180050d2e1e1432180750032003c00581ad244611543f588f90c0a0a7421080e880171e1497584ef0c864adc12c83250026007c57e93070e32181411f8021109e0dd41c54007801600040368003000a1a5c27784cd00ea295c5dc8bd1179a0834299800d000e1a540078b3d10d208145e7887d1765003e92d8074801b18f4087884c800f133432192c50df2001a005c00100da1da2003c23f08850016000806d0006002c34b815100ea00142668643001a001c04b92b4801b0004036807501060e6caa0835701aa0bf40714007800201b40038bb917aa2f5c5e885731765002e2798002800f062416f8cad16ce31fc1028cb2800b190c39292cb002a056a001c001009e19aa000c019000a002c00183ab1a662a140078c4b000201cc3b88007004631fc008877b01761794100818f002e32b426b800d270a32cc0dc815d0da1005e3bd802318fe087c043801704a2093c00d872d0f7e02b200dc21f0ebe18e43268ca508a62fbc06e8cb30aea32a200bc6550f7e0a1a008c01900060eac69980070046002c00080730ee200145429565002e55b427685e5080a178c00d83b3002219541438289002a0fb200dcc7f031e080465980c70dfa1a6429c83fe802f000cab284cd000a00641d58d33000e008c63f800f1896000403986b500161dc45428cad09ae00341078b871102004465986fd026e1a64299865301c900461d9801102ba011c18e401187661df40dc400da7c6006c1444007800634cc1d58007007a0032003c003000a0eac69993cf18fe003c625801d028a2a141038001027201cc1de825b137a002c0038cb300220dec1d885e507be005c08d82ef01f2036406d81231b5e401a008c003000a32cc1d58d33279e31fc542801d040e003c000813900e6312c1de825b0016001c06985e5018e0f7c00b887f05da03e40088312802f0e1c37e818f028a1dc4080813f052618ec9888ca48003000c1d5801704a234cc0028029000232cc1d986a902b61aca000c0031a660eac01385e5000a003c6258001003a05145428207004a31fc1de800b0056000c013802d0bc900ae1c3808b123e035c06e9273018232940628cac8053000c69983ab004e1794002800f1896000400e8145150a081c0128c7f002e0ef40058525055a32cc06380290cc2022c49080d701ba32b40608ca504861d82014c00b000600141d58d3300020ab4659876b004e00942f2801d007231fa000c001004f000c0194001800600140128c7f001e312c5428d3300161794100818f000200a41ab9311004e329465480dd0c761fa4659876b0ae900a600183ab1a6600049df8025002e093c128800f053a0a6c160869b00320a4445f809b0de615b40bf82ff10b900060028003150a1794100802518fe005c69983ab050a182422b81550e1a32b426b80010b4a4e1498881bf196500960018d3307560064011401780060eac144800b000a000c9f18ca50c762a1406e8d33068e003c62583bd07560064301874d0c12000445f8155051604ac121801d024a55942668c7f1952081c65981db0d6e1dac37e8cab01221d942a0870b108a06342068520801f003c00181530755003e00183ab1a66093432a81072459000e0018075001e0e5c064866f297e0e9494d80b71181003e00582e3000601d41cb8a8126120eb465a8a9b1542294400782930bd61c6a007c3a51181002e0028007183232bc1cb8c8b00164c441d68d05261232d467e945510862dda005c005195e001c60c839719160a4c0038c1926120eb465a8cfd1a0a2ddc1c3818f26f22274407400580320efc1d58d3300560834172800b000a00bc0078d050ede1bf400b880f1012202c3d6881711aa00ec0128293053a00a4018801c8053337406e802f041a0ee400c815318b6472c01a806916ee1c5c07e402599ba037410683b9077e4eec01494832396019c034863901fa0b340388456802f00ac172800f1a0a1dbc1df800b000a34cc1d58019002e00ec66e80250c72191c3258037277600a4a4191cb026e1f144409525099a4c0c67e4029877e0d5c9dd8c5b2906472c35b8028804b00641df83ab1a6600ac17280170076002c002802f001e341437e80250ede00dc9dd82cd2906472c22b877b00d201c4278956519fa14cc1ad403785264de401b403b877e4f8c326814f0d8e4c44127872d2906472c14e82bd0a4e22fc18e402581ba077c3268cdc802f0efc015800b000a0b940078d050dfa00bc01d836505264c4466e80dd077e0eac015800b000a0b94017800f1a0a1bf401d836505264eec988835727960bb4106876f0786207469983b901be010400b801d19e2009c012831308660ec467e945509561792020c0df06ca051414993bb18b500ee01582e5077e002c0028d33031e00de0698b76806b063c37e93790202203c0a487c319e23a840d8813119f900c6a418119284a0cec3a6401780560b941df83ab028e052400e815318b5003e1df8d33007a0eac156800d077e00f42f2802b1a660eac0078016805f0e041bf8d05007a2dda015c3bf1a6600ac9e78a8080570efc01a85e5006200740178a9d1a660eac1bf818f00762a8406880bf008201cc0158a75067e) (ReplayFast.packedGroup 1 0x2032c0044001800201b403a8d0b0002000c036816d007e196a001c00500060004003800b09fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32131 : (runProg 6 (evenMask 217) (s32131,get4 s32131 0) p32131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h87 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s32131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7227 u82 82) u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4654 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5363 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2680,(R Z6268 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z172,Z3758,(R (R Z7381 u104 104) u118 118),Z172⟩,⟨(R u24 Z989 24),(R (R Z4839 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2139,(R Z5656 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4012 u36 36) u100 100),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u70 Z390 70)⟩,⟨Z1273,Z5006,Z1273,Z1273⟩,⟨Z2300,(R (R Z5785 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6707,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4422,(R Z7778 u104 104),(R Z612 u92 92)⟩,⟨Z1504,(R Z5174 u106 106),Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6023 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),Z7057,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7245 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4704,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z5395,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6440,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3797,(R Z7471 u104 104),(R u1 Z212 1)⟩,⟨(R u87 Z1063 87),(R (R Z4867 u36 36) u100 100),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2155,Z5704,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R Z6604 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z459,Z4076,(R Z7695 u118 118),Z459⟩,⟨Z1343,(R Z5038 u106 106),Z1343,Z1343⟩,⟨Z2345,Z5834,Z2345,Z2345⟩,⟨Z3194,(R Z6754 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R Z7822 u104 104),(R u79 Z657 79)⟩,⟨Z1535,Z5203,Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z6140,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R (R Z7272 u82 82) u104 104),(R u65 Z63 65)⟩,⟨Z917,Z4740,Z917,Z917⟩,⟨Z2022,Z5416,Z2022,Z2022⟩,⟨(R u127 Z2840 127),(R Z6491 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z284 70),Z3854,(R Z7605 u104 104),(R u70 Z284 70)⟩,⟨(R u87 Z1167 87),(R Z4914 u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2231,(R Z5737 u106 106),Z2231,Z2231⟩,⟨(R u127 Z3056 127),(R Z6639 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4142,Z7726,(R Z507 u106 106)⟩,⟨Z1401,Z5071,Z1401,Z1401⟩,⟨(R u102 Z2376 102),Z5859,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u118 118),(R (R Z6822 u92 92) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u70 Z705 70),Z4530,(R Z7842 u118 118),(R u70 Z705 70)⟩,⟨(R u24 Z1617 24),Z5264,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2548 49),(R Z6184 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R Z7152 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R (R Z7292 u82 82) u118 118),(R u65 Z117 65)⟩,⟨Z973,Z4782,Z973,Z973⟩,⟨Z2096,Z5626,Z2096,Z2096⟩,⟨(R u24 Z2875 24),Z6539,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R (R Z7641 u92 92) u118 118),(R u15 Z318 15)⟩,⟨(R u24 Z1200 24),Z4947,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2261,(R (R Z5767 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3100,Z6669,Z3100,Z3100⟩⟩,⟨⟨Z573,Z4204,(R Z7751 u104 104),Z573⟩,⟨Z1469,(R Z5131 u106 106),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5979,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6868 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4584 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R Z6220 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3503,(R (R Z7176 u82 82) u92 92),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R (R Z7232 u82 82) u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R Z4664 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),Z5370,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,Z6284,Z2688,Z2688⟩⟩,⟨⟨Z179,Z3762,Z7391,Z179⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4854,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2143,(R (R Z5668 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z6576 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4024 u106 106),(R Z7677 u92 92),(R u1 Z415 1)⟩,⟨Z1287,Z5010,Z1287,Z1287⟩,⟨Z2315,(R Z5817 u106 106),Z2315,Z2315⟩,⟨(R u127 Z3154 127),(R Z6731 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4432 u36 36) u100 100),Z7786,(R Z616 u92 92)⟩,⟨Z1514,Z5179,Z1514,Z1514⟩,⟨(R u49 Z2511 49),(R Z6103 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),(R Z7107 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7251 u82 82),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5401 u106 106),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2764,(R Z6456 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3811,(R Z7481 u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1076,(R Z4886 u106 106),Z1076,Z1076⟩,⟨Z2191,(R (R Z5711 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u90 Z3004 90),Z6612,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z481,(R Z4096 u106 106),(R Z7705 u104 104),Z481⟩,⟨Z1363,Z5045,Z1363,Z1363⟩,⟨Z2351,(R Z5844 u106 106),Z2351,Z2351⟩,⟨Z3198,(R Z6760 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z669,Z4492,(R Z7826 u104 104),Z669⟩,⟨(R u90 Z1539 90),(R (R Z5237 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2536 113),Z6148,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R Z7126 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u65 Z70 65)⟩,⟨(R Z940 u23 23),Z4749,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2029,Z5597,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6499,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3861,(R Z7614 u104 104),(R u102 (R u70 Z288 70) 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z4926,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2240,Z5746,Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R (R Z6647 u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4162 u106 106),Z7731,(R u15 Z531 15)⟩,⟨Z1411,Z5083,Z1411,Z1411⟩,⟨(R u102 Z2383 102),Z5865,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3237 63),(R Z6832 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4550,(R Z7852 u118 118),(R u70 Z711 70)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5269 u36 36) u100 100),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u113 Z2569 113),(R Z6195 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,(R (R Z7156 u104 104) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R Z7338 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z977 24),(R (R Z4789 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2108,(R Z5634 u106 106),Z2108,Z2108⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6544 u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R Z7646 u92 92),(R u79 Z335 79)⟩,⟨(R u24 (R Z1205 u23 23) 24),Z4951,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R Z2267 u36 36),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3111,Z6679,Z3111,Z3111⟩⟩,⟨⟨Z585,(R (R Z4216 u36 36) u100 100),Z7755,Z585⟩,⟨Z1481,(R Z5141 u106 106),Z1481,Z1481⟩,⟨Z2454,Z5992,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z6881 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4626,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),Z5310,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,(R Z7185 u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R (R Z7236 u82 82) u92 92) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4682,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5375 u36 36) u100 100) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u100 100),Z6316,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),Z3767,(R Z7437 u104 104),(R Z189 u100 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4858,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2147,(R Z5689 u106 106),Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z6584,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R Z7681 u92 92),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R (R Z5016 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R Z6741 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4444 u106 106),(R (R Z7801 u104 104) u118 118),(R u15 Z622 15)⟩,⟨(R Z1522 u26 26),Z5188,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z7111 u92 92) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7256 u82 82),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),Z4724,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z5408,Z1978,Z1978⟩,⟨(R Z2776 u38 38),(R (R Z6467 u92 92) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R Z7573 u92 92),(R u65 Z238 65)⟩,⟨Z1081,Z4892,Z1081,Z1081⟩,⟨Z2212,(R (R Z5715 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨(R Z485 u26 26),Z4108,(R Z7714 u104 104),(R Z485 u26 26)⟩,⟨Z1382,Z5052,Z1382,Z1382⟩,⟨Z2358,(R Z5849 u106 106),Z2358,Z2358⟩,⟨Z3209,(R Z6767 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z692 u6 6),Z4500,(R (R Z7830 u104 104) u118 118),(R Z692 u6 6)⟩,⟨(R u90 Z1543 90),Z5247,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2540 113),Z6159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,Z7132,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R Z7282 u82 82),(R u1 Z91 1)⟩,⟨(R u87 Z950 87),(R (R Z4758 u36 36) u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨Z2860,Z6511,Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3868,Z7631,(R u102 (R u70 Z292 70) 102)⟩,⟨(R (R u87 Z1181 87) u95 95),Z4935,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2245,Z5751,Z2245,Z2245⟩,⟨Z3087,Z6655,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z545 79),Z4172,Z7740,(R u79 Z545 79)⟩,⟨(R Z1416 u26 26),Z5087,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2390,(R Z5886 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3248 127),Z6842,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,(R (R Z4565 u36 36) u100 100),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5273 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6203 u82 82),Z2594,Z2594⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7348,Z141⟩,⟨(R u24 Z981 24),Z4826,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2125,Z5638,Z2125,Z2125⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6552,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3978,(R (R Z7653 u92 92) u104 104),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z4988,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2287,(R (R Z5776 u36 36) u100 100),Z2287,Z2287⟩,⟨(R Z3120 u92 92),Z6688,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z590,Z4248,Z7760,Z590⟩,⟨(R Z1494 u95 95),(R (R Z5151 u36 36) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2476,Z6000,Z2476,Z2476⟩,⟨(R u63 Z3269 63),(R Z7043 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R (R Z5342 u36 36) u100 100),Z1782,Z1782⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3547,(R Z7192 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7240 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),(R (R Z5379 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z6416,Z2700,Z2700⟩⟩,⟨⟨(R Z193 u100 100),Z3774,Z7449,(R Z193 u100 100)⟩,⟨(R u87 Z1051 87),(R (R Z4863 u36 36) u100 100),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2151,Z5696,Z2151,Z2151⟩,⟨Z2977,(R Z6595 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R Z7690 u104 104),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5020 u36 36) u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2340,Z5830,Z2340,Z2340⟩,⟨Z3184,(R Z6748 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z646 79),Z4466,Z7814,(R u79 Z646 79)⟩,⟨Z1529,Z5197,Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6132,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z7115 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R (R Z7263 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R Z886 u26 26),Z4733,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2001,Z5412,Z2001,Z2001⟩,⟨Z2806,(R Z6476 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3842,Z7592,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1091 24),Z4901,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2219,(R Z5733 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3045 127),(R Z6631 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z496,Z4124,(R Z7721 u118 118),Z496⟩,⟨(R (R Z1392 u92 92) u95 95),Z5061,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2367,Z5855,Z2367,Z2367⟩,⟨Z3222,(R Z6791 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R Z696 u6 6),Z4512,Z7834,(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5258 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6167,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z7139,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R Z7286 u82 82),(R u1 Z103 1)⟩,⟨Z967,Z4776,Z967,Z967⟩,⟨Z2083,(R (R Z5613 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2870,(R Z6525 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z302 15),Z3876,(R (R Z7636 u92 92) u104 104),(R u15 Z302 15)⟩,⟨(R u24 Z1196 24),(R (R Z4942 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2252,(R (R Z5763 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3094,Z6663,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),Z4184,Z7747,(R u79 Z556 79)⟩,⟨Z1452,Z5124,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6864 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4574 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6212 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7169,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3745,(R Z7370 u104 104),(R Z164 u36 36)⟩,⟨Z985,Z4835,Z985,Z985⟩,⟨(R Z2134 u106 106),Z5648,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2926 49),Z6560,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4002,(R (R Z7667 u92 92) u104 104),(R u24 Z363 24)⟩,⟨(R u90 Z1265 90),Z4997,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z5781 u36 36) u100 100),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3124,(R Z6696 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z602,(R (R Z4276 u36 36) u100 100),Z7765,Z602⟩,⟨(R Z1499 u95 95),(R (R Z5155 u36 36) u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2493,Z6012,Z2493,Z2493⟩,⟨(R u63 Z3273 63),(R Z7049 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4646,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z5350,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z6256,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3559,(R (R Z7200 u82 82) u118 118),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R (R Z7228 u82 82) u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4656 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),Z5365,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,Z6272,Z2682,Z2682⟩⟩,⟨⟨Z173,Z3759,(R Z7382 u104 104),Z173⟩,⟨Z990,Z4846,Z990,Z990⟩,⟨Z2140,Z5659,Z2140,Z2140⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4018,(R (R Z7672 u92 92) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1274,Z5007,Z1274,Z1274⟩,⟨Z2301,(R (R Z5786 u36 36) u100 100),Z2301,Z2301⟩,⟨(R u127 Z3151 127),Z6708,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z613,Z4424,(R (R Z7780 u104 104) u118 118),Z613⟩,⟨Z1508,(R Z5176 u106 106),Z1508,Z1508⟩,⟨(R Z2505 u104 104),(R Z6024 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3294 127),Z7063,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7246 u82 82) u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4706,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R Z5398 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6444 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R (R Z7472 u104 104) u118 118),(R u1 Z213 1)⟩,⟨(R u87 Z1064 87),(R Z4883 u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2156,Z5707,Z2156,Z2156⟩,⟨(R Z2991 u26 26),Z6607,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z470,Z4080,Z7696,Z470⟩,⟨Z1344,(R Z5040 u106 106),Z1344,Z1344⟩,⟨Z2347,(R Z5838 u106 106),Z2347,Z2347⟩,⟨Z3195,(R (R Z6757 u82 82) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R Z7823 u104 104),(R u79 Z658 79)⟩,⟨Z1536,Z5204,Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z6143 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7121 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R (R Z7273 u82 82) u104 104),(R u65 Z65 65)⟩,⟨Z926,(R (R Z4741 u36 36) u100 100),Z926,Z926⟩,⟨(R Z2024 u104 104),(R (R Z5588 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6492 u92 92),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u70 Z285 70),Z3858,Z7611,(R u70 Z285 70)⟩,⟨(R u87 Z1168 87),Z4919,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2236,Z5738,Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R Z6640 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R (R Z4150 u36 36) u100 100),Z7727,Z512⟩,⟨Z1402,Z5072,Z1402,Z1402⟩,⟨Z2377,Z5862,Z2377,Z2377⟩,⟨(R Z3228 u118 118),(R Z6824 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z707,Z4538,Z7845,Z707⟩,⟨Z1629,Z5265,Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R (R Z6187 u82 82) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7153 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R Z7325 u104 104),(R u65 Z118 65)⟩,⟨Z974,Z4783,Z974,Z974⟩,⟨Z2104,Z5629,Z2104,Z2104⟩,⟨(R u24 Z2878 24),Z6540,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R Z7642 u92 92),(R u79 Z328 79)⟩,⟨(R u24 Z1201 24),Z4948,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2263 u36 36),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3105,Z6672,Z3105,Z3105⟩⟩,⟨⟨Z579,Z4208,(R (R Z7752 u104 104) u118 118),Z579⟩,⟨Z1470,Z5134,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5980,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z6873,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4588 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5304,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6223 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R Z7177 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R (R Z7233 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z4668 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5371,Z1817,Z1817⟩,⟨Z2691,(R Z6288 u118 118),Z2691,Z2691⟩⟩,⟨⟨Z181,Z3763,(R Z7397 u118 118),Z181⟩,⟨(R (R Z1019 u82 82) u88 88),Z4855,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2144,(R (R Z5669 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z6579,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4026,(R Z7678 u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),(R (R Z5013 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2318,(R Z5818 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z6736 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4438,(R Z7796 u118 118),(R Z617 u92 92)⟩,⟨Z1515,Z5183,Z1515,Z1515⟩,⟨(R u49 Z2514 49),(R Z6104 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z7108 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7252 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4716,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5402 u106 106),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2768,(R Z6459 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3813,(R Z7486 u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1077 24),(R Z4887 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2203,(R (R Z5712 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u90 Z3006 90),Z6615,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4098,Z7707,(R Z482 u26 26)⟩,⟨Z1364,Z5046,Z1364,Z1364⟩,⟨Z2352,(R Z5845 u106 106),Z2352,Z2352⟩,⟨Z3200,(R Z6761 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4494,(R Z7827 u104 104),Z671⟩,⟨Z1540,(R Z5240 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2537 113),Z6152,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7128,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R (R Z7277 u82 82) u104 104),Z88⟩,⟨Z941,Z4751,Z941,Z941⟩,⟨Z2038,(R (R Z5598 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6500,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3863,(R Z7615 u104 104),(R u102 (R u70 Z289 70) 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z4927 u36 36) u100 100),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2241,Z5748,Z2241,Z2241⟩,⟨Z3071,(R Z6649 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),Z4166,(R Z7734 u104 104),(R u79 Z539 79)⟩,⟨Z1412,Z5084,Z1412,Z1412⟩,⟨Z2384,Z5869,Z2384,Z2384⟩,⟨(R u63 Z3239 63),Z6834,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z713,(R (R Z4560 u36 36) u100 100),Z713,Z713⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R (R Z5270 u36 36) u100 100) u106 106),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2570 113),(R Z6196 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,(R Z7157 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3727,(R Z7340 u92 92),(R u65 Z129 65)⟩,⟨Z978,(R Z4792 u106 106),Z978,Z978⟩,⟨Z2109,(R Z5635 u106 106),Z2109,Z2109⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6547,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3886,(R Z7647 u92 92),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 (R Z1207 u23 23) 24),Z4980,(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨Z2274,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2274,Z2274⟩,⟨Z3114,Z6680,Z3114,Z3114⟩⟩,⟨⟨Z586,Z4224,(R Z7757 u118 118),Z586⟩,⟨Z1482,Z5144,Z1482,Z1482⟩,⟨Z2465,Z5995,Z2465,Z2465⟩,⟨(R u63 Z3266 63),(R Z7038 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),Z5311,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6231 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7186 u82 82) u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R (R Z7237 u82 82) u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4684,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),(R (R Z5376 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2697 u100 100),Z6319,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z3769,(R Z7442 u118 118),(R Z190 u100 100)⟩,⟨Z1023,(R (R Z4860 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2148,(R Z5692 u106 106),Z2148,Z2148⟩,⟨Z2961,Z6587,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z7684 u92 92),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5017 u36 36) u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2329,Z5825,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6742,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4448,(R Z7802 u104 104),(R u15 Z630 15)⟩,⟨(R Z1526 u26 26),Z5189,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2525 113),(R Z6123 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7112 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7258 u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4726,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1983,Z5409,Z1983,Z1983⟩,⟨(R Z2777 u38 38),(R (R Z6468 u92 92) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7577 u92 92),(R u65 Z239 65)⟩,⟨Z1083,Z4897,Z1083,Z1083⟩,⟨Z2214,(R (R Z5716 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u63 Z3024 63),(R Z6623 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z4112,(R Z7715 u104 104),Z486⟩,⟨(R (R Z1388 u92 92) u95 95),Z5054,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2360,(R Z5850 u106 106),Z2360,Z2360⟩,⟨Z3210,Z6776,Z3210,Z3210⟩⟩,⟨⟨(R Z693 u6 6),Z4502,(R Z7831 u104 104),(R Z693 u6 6)⟩,⟨(R u90 Z1544 90),(R (R Z5248 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2541,Z6160,Z2541,Z2541⟩,⟨Z3417,Z7133,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R Z7283 u82 82),(R u1 Z92 1)⟩,⟨Z951,Z4768,Z951,Z951⟩,⟨(R (R Z2051 u36 36) u38 38),Z5605,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2863 24),Z6512,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3873,(R Z7632 u118 118),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1193 24),Z4939,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2246,Z5752,Z2246,Z2246⟩,⟨Z3088,Z6656,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z550 79),Z4174,(R Z7741 u104 104),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),Z5116,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2394 102),Z5890,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),Z6843,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4568 u36 36) u100 100),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5274 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6204 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,Z7163,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z147,Z3737,(R Z7351 u118 118),Z147⟩,⟨(R u24 Z982 24),Z4827,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2130 u106 106),Z5639,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,Z6555,Z2912,Z2912⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3984,(R Z7655 u92 92),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1260 u26 26),Z4989,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z5777 u36 36) u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3121 u92 92),Z6691,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z593,Z4264,(R Z7761 u118 118),Z593⟩,⟨(R Z1495 u95 95),(R (R Z5152 u36 36) u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2477,(R Z6003 u104 104),Z2477,Z2477⟩,⟨(R u63 Z3270 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,Z5344,Z1783,Z1783⟩,⟨(R Z2668 u36 36),(R Z6248 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3551,(R Z7193 u82 82),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7241 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4696,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1900 102),(R (R Z5380 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2706 49),Z6420,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3793,Z7452,Z194⟩,⟨(R u87 Z1052 87),(R (R Z4864 u36 36) u100 100),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2152,Z5699,Z2152,Z2152⟩,⟨Z2986,(R Z6596 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),Z4052,Z7691,(R u65 Z450 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5030,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨Z3186,(R Z6749 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R Z7819 u104 104),(R u79 Z647 79)⟩,⟨(R u90 Z1531 90),(R (R Z5198 u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2529 113),Z6135,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z7116 u92 92) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7264 u82 82),(R u1 Z44 1)⟩,⟨Z887,Z4734,Z887,Z887⟩,⟨Z2002,Z5413,Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R Z6483 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z281 70),Z3847,(R Z7595 u118 118),(R u70 Z281 70)⟩,⟨Z1094,Z4902,Z1094,Z1094⟩,⟨Z2223,(R Z5734 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3049 127),(R Z6632 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4128,Z7722,(R u90 Z497 90)⟩,⟨(R Z1393 u95 95),Z5062,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2369 u38 38),Z5856,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3224 u118 118),Z6817,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4514 u36 36) u100 100),(R Z7835 u118 118),(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5261 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6168,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R (R Z7288 u82 82) u118 118),(R u1 Z104 1)⟩,⟨Z970,(R Z4777 u106 106),Z970,Z970⟩,⟨Z2084,(R (R Z5614 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2871,(R Z6527 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R Z7638 u92 92),(R u15 Z305 15)⟩,⟨(R u24 Z1197 24),Z4944,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2254,(R (R Z5764 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3096,Z6664,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),Z4186,(R Z7748 u104 104),(R u79 Z557 79)⟩,⟨Z1464,Z5125,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6865 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4576 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5289,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6215 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R Z7170 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,(R Z7377 u104 104),(R Z165 u36 36)⟩,⟨Z986,Z4836,Z986,Z986⟩,⟨Z2135,Z5650,Z2135,Z2135⟩,⟨(R u49 Z2929 49),(R Z6563 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4004,(R (R Z7668 u92 92) u104 104),(R u24 Z372 24)⟩,⟨(R u90 Z1267 90),Z5000,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2293 u100 100),(R (R Z5782 u36 36) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3127 63),Z6700,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z604,(R Z4288 u106 106),(R Z7766 u118 118),Z604⟩,⟨Z1500,(R (R Z5156 u36 36) u100 100),Z1500,Z1500⟩,⟨(R Z2501 u104 104),Z6015,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4648,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1789 u36 36),Z5352,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),Z6260,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3560,(R Z7201 u82 82),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R (R Z7229 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R Z4660 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z5366 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,Z6276,Z2684,Z2684⟩⟩,⟨⟨Z175,Z3760,Z7383,Z175⟩,⟨Z1006,(R (R Z4849 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2141,Z5661,Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z4020,(R Z7673 u92 92),Z406⟩,⟨Z1277,Z5008,Z1277,Z1277⟩,⟨Z2302,(R (R Z5787 u36 36) u100 100),Z2302,Z2302⟩,⟨(R u127 Z3152 127),(R Z6711 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4428,(R Z7781 u104 104),(R Z614 u92 92)⟩,⟨Z1509,(R Z5177 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2509 49),Z6027,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z7080 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7247 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z4708,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1955 102),(R Z5399 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2745 113),Z6448,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3800,(R Z7473 u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1065 87),(R Z4884 u106 106),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2159,(R (R Z5709 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u90 Z2995 90),Z6608,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z472,(R (R Z4084 u36 36) u100 100),Z7700,Z472⟩,⟨Z1355,Z5042,Z1355,Z1355⟩,⟨Z2348,(R Z5839 u106 106),Z2348,Z2348⟩,⟨Z3196,(R Z6758 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R Z4486 u106 106),(R Z7824 u104 104),(R u79 Z659 79)⟩,⟨(R u90 Z1537 90),Z5205,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2534 113),(R Z6144 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3684,(R (R Z7274 u82 82) u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z938 u23 23),Z4747,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2027 u104 104),Z5593,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),Z6495,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3859,(R Z7612 u104 104),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u87 Z1171 87),Z4920,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2237,Z5739,Z2237,Z2237⟩,⟨(R u127 Z3061 127),(R Z6643 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4152 u36 36) u100 100),(R Z7728 u118 118),(R u15 Z518 15)⟩,⟨Z1403,Z5077,Z1403,Z1403⟩,⟨Z2378,Z5863,Z2378,Z2378⟩,⟨(R Z3229 u118 118),(R Z6826 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u70 Z708 70),Z4540,(R Z7846 u118 118),(R u70 Z708 70)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z5266,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2550 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7154 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7331,(R u65 Z126 65)⟩,⟨(R u24 Z975 24),Z4786,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2105,(R Z5632 u106 106),Z2105,Z2105⟩,⟨Z2880,(R Z6541 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R Z7643 u92 92),(R u79 Z331 79)⟩,⟨(R u24 Z1202 24),Z4949,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2264 u36 36),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3108,Z6675,Z3108,Z3108⟩⟩,⟨⟨Z580,(R (R Z4213 u36 36) u100 100),(R Z7753 u104 104),Z580⟩,⟨Z1471,Z5136,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5984 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6874,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4622 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5307,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z6224 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R (R Z7181 u82 82) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R (R Z7234 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4678,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨(R Z2694 u100 100),Z6292,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z184,Z3764,(R Z7429 u92 92),Z184⟩,⟨(R (R Z1020 u82 82) u92 92),Z4856,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2145,(R (R Z5670 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6580,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R Z7679 u92 92),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2326,(R Z5819 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6737,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4440,(R Z7799 u104 104),Z618⟩,⟨Z1516,Z5186,Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6108,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),(R Z7109 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7253 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4718,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5404,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2774 u38 38),(R Z6460 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3814,(R Z7488 u118 118),(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),(R Z4888 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2204,(R (R Z5713 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u90 Z3009 90),Z6616,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4100,(R Z7710 u118 118),(R Z483 u26 26)⟩,⟨Z1366,Z5050,Z1366,Z1366⟩,⟨Z2354,(R Z5846 u106 106),Z2354,Z2354⟩,⟨Z3201,(R (R Z6762 u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z678,Z4496,(R (R Z7828 u104 104) u118 118),Z678⟩,⟨Z1541,Z5243,Z1541,Z1541⟩,⟨(R u113 Z2538 113),Z6155,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R Z7130 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R Z7278 u82 82),(R u1 Z89 1)⟩,⟨(R u87 Z948 87),Z4755,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2039,(R Z5601 u106 106),Z2039,Z2039⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6504,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u70 Z290 70),Z3864,(R (R Z7616 u104 104) u118 118),(R u70 Z290 70)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z4933,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨Z3085,(R Z6651 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z543 79),Z4168,Z7736,(R u79 Z543 79)⟩,⟨Z1413,Z5085,Z1413,Z1413⟩,⟨(R u102 Z2388 102),Z5870,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3242 63),(R Z6837 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u70 Z714 70),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R Z5271 u36 36) u100 100),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u113 Z2575 113),(R Z6199 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R (R Z7341 u92 92) u118 118),(R u65 Z130 65)⟩,⟨Z979,Z4796,Z979,Z979⟩,⟨Z2121,(R Z5636 u106 106),Z2121,Z2121⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6548,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3951,(R (R Z7650 u92 92) u118 118),(R u79 Z341 79)⟩,⟨Z1235,(R (R Z4981 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2275,(R (R Z5774 u36 36) u100 100),Z2275,Z2275⟩,⟨Z3118,(R Z6683 u118 118),Z3118,Z3118⟩⟩,⟨⟨Z587,Z4240,Z7758,Z587⟩,⟨Z1490,Z5146,Z1490,Z1490⟩,⟨Z2468,Z5996,Z2468,Z2468⟩,⟨(R u63 Z3267 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4630,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5340,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2645,(R Z6232 u82 82),Z2645,Z2645⟩,⟨Z3525,(R (R Z7190 u82 82) u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7238 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4688,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R (R Z5377 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2698 u100 100),Z6339,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z3771,(R Z7446 u104 104),(R Z191 u100 100)⟩,⟨(R Z1046 u23 23),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2149,Z5693,Z2149,Z2149⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4038,(R (R Z7685 u92 92) u118 118),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z5018 u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2338,Z5827,Z2338,Z2338⟩,⟨Z3175,(R Z6746 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4452,Z7804,(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),Z5192,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),(R Z6124 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7113 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7260 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4728,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z5410,Z1989,Z1989⟩,⟨(R Z2778 u38 38),(R Z6471 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 Z275 70),Z3829,(R Z7581 u104 104),(R u70 Z275 70)⟩,⟨(R u24 Z1087 24),Z4898,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2217,Z5726,Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6627,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4116,(R (R Z7716 u104 104) u118 118),(R u90 Z488 90)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5056,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2361,(R Z5852 u106 106),Z2361,Z2361⟩,⟨Z3215,(R Z6777 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z694,Z4504,(R (R Z7832 u104 104) u118 118),Z694⟩,⟨(R u90 Z1545 90),Z5255,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2542 49),(R Z6163 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7135 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R Z7284 u82 82),(R u1 Z100 1)⟩,⟨Z952,Z4773,Z952,Z952⟩,⟨(R (R Z2052 u36 36) u38 38),Z5606,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2866 24),Z6516,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u70 Z294 70),Z3874,(R Z7633 u92 92),(R u70 Z294 70)⟩,⟨(R u24 Z1194 24),Z4940,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2248,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2248,Z2248⟩,⟨Z3091,Z6659,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),Z4176,Z7743,(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),(R (R Z5117 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2397 u106 106),Z5942,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R Z6846 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,(R (R Z4570 u36 36) u100 100),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5275 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R Z7165 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3741,(R Z7355 u104 104),Z158⟩,⟨(R u24 Z983 24),(R (R Z4828 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2131 u106 106),Z5646,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),Z6556,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3986,(R (R Z7660 u92 92) u104 104),Z353⟩,⟨(R u90 Z1262 90),(R (R Z4992 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2290 u100 100) u106 106),(R (R Z5779 u36 36) u100 100),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R Z3122 u92 92),Z6692,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z595,Z4268,Z7762,Z595⟩,⟨(R Z1496 u95 95),(R (R Z5153 u36 36) u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2478,Z6007,Z2478,Z2478⟩,⟨(R u63 Z3271 63),(R Z7047 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),Z5346,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2669,Z6252,Z2669,Z2669⟩,⟨Z3553,(R (R Z7195 u82 82) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z7243 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),Z4698,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1905 102),(R (R Z5381 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),(R Z6424 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7456,(R u1 Z206 1)⟩,⟨(R u87 Z1053 87),(R (R Z4865 u36 36) u100 100),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2153,Z5702,Z2153,Z2153⟩,⟨(R Z2987 u26 26),Z6600,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4060,Z7692,(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5036 u106 106),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2343,Z5832,Z2343,Z2343⟩,⟨Z3188,(R (R Z6752 u82 82) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4474 u36 36) u100 100),(R Z7820 u104 104),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R Z5201 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),Z6136,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z7117 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R (R Z7265 u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z4735,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2015,Z5414,Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6484 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3848,Z7596,(R u102 (R u70 Z282 70) 102)⟩,⟨(R u70 Z1110 70),Z4910,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2224,(R Z5735 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3050 127),(R Z6635 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4138,Z7724,(R u90 Z499 90)⟩,⟨Z1399,(R (R Z5063 u36 36) u100 100),Z1399,Z1399⟩,⟨(R Z2370 u38 38),Z5857,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3225 u118 118),(R Z6818 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4515 u36 36) u100 100),Z7836,(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5262,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6172 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7146,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R Z7289 u82 82),(R u65 Z115 65)⟩,⟨(R u24 Z971 24),Z4780,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2086,(R (R Z5615 u36 36) u100 100),Z2086,Z2086⟩,⟨(R u24 Z2872 24),Z6535,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7639 u92 92),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),(R Z4945 u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2255,(R (R Z5765 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3097,(R Z6667 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z562,Z4188,(R Z7749 u104 104),Z562⟩,⟨Z1465,Z5126,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6866 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4578 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5295 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6216 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z7171,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3747,(R Z7379 u104 104),(R Z166 u36 36)⟩,⟨(R u24 Z987 24),Z4837,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2137,Z5651,Z2137,Z2137⟩,⟨(R u49 Z2930 49),(R Z6564 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z375 u6 6),Z4006,(R (R Z7669 u92 92) u104 104),(R Z375 u6 6)⟩,⟨(R u90 Z1268 90),Z5001,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5783 u36 36) u100 100),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u63 Z3128 63),(R Z6703 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z606,Z4296,(R Z7768 u118 118),Z606⟩,⟨Z1502,Z5166,Z1502,Z1502⟩,⟨(R Z2502 u104 104),Z6016,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3291 127),(R Z7052 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,(R Z4650 u106 106),Z758,Z758⟩,⟨Z1791,(R (R Z5353 u36 36) u100 100),Z1791,Z1791⟩,⟨(R Z2673 u36 36),Z6264,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3561,(R (R Z7220 u82 82) u104 104),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z4662 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),Z5369,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,Z6280,Z2686,Z2686⟩⟩,⟨⟨Z178,Z3761,Z7389,Z178⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4852 u106 106),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2142,(R (R Z5667 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R Z6575 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4022 u106 106),(R Z7674 u92 92),(R u1 Z414 1)⟩,⟨Z1280,Z5009,Z1280,Z1280⟩,⟨Z2312,(R (R Z5788 u36 36) u100 100),Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z6712 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4430 u36 36) u100 100),Z7782,(R Z615 u92 92)⟩,⟨Z1510,Z5178,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6028,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z7106,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R (R Z7250 u82 82) u104 104),(R u65 Z29 65)⟩,⟨Z810,Z4710,Z810,Z810⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5400 u106 106),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2750 u118 118),(R Z6452 u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3810,Z7480,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1074,(R Z4885 u106 106),Z1074,Z1074⟩,⟨Z2189,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2189,Z2189⟩,⟨(R u90 Z2998 90),Z6611,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4092,(R Z7703 u118 118),(R Z480 u26 26)⟩,⟨Z1356,Z5043,Z1356,Z1356⟩,⟨Z2349,(R Z5843 u106 106),Z2349,Z2349⟩,⟨Z3197,(R Z6759 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),Z4490,(R (R Z7825 u104 104) u118 118),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z5236,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2535 113),Z6147,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,Z7125,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3686,(R (R Z7275 u82 82) u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z939 u23 23),Z4748,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R Z2028 u104 104),Z5595,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6496,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3860,(R Z7613 u104 104),(R u70 Z287 70)⟩,⟨(R u87 Z1174 87),Z4924,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2238,Z5743,Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6644 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R Z7730 u118 118),(R u15 Z519 15)⟩,⟨Z1404,(R (R Z5078 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u102 Z2382 102),Z5864,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),(R (R Z6827 u92 92) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,Z4548,(R Z7848 u118 118),Z710⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),Z5267,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2551 49),(R Z6191 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7155 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R (R Z7336 u92 92) u104 104),(R u65 Z127 65)⟩,⟨(R u24 Z976 24),Z4788,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2107,(R Z5633 u106 106),Z2107,Z2107⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6543 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3884,(R (R Z7645 u92 92) u104 104),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z4950,(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨(R Z2266 u36 36),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3109,Z6676,Z3109,Z3109⟩⟩,⟨⟨Z581,(R (R Z4214 u36 36) u100 100),Z7754,Z581⟩,⟨Z1478,(R (R Z5138 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5991,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z6876 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R Z4624 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5308,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7183 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7235 u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R (R Z5374 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2695,Z6315,Z2695,Z2695⟩⟩,⟨⟨Z188,Z3765,(R (R Z7432 u92 92) u118 118),Z188⟩,⟨(R (R Z1021 u88 88) u92 92),Z4857,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2146,(R (R Z5671 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z6583,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4030,(R (R Z7680 u92 92) u118 118),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),(R (R Z5015 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,(R Z5822 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6738,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4442 u106 106),(R Z7800 u104 104),(R u15 Z621 15)⟩,⟨Z1520,Z5187,Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z6112,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R Z7110 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7255 u82 82) u118 118),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4720,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5406,Z1977,Z1977⟩,⟨Z2775,(R Z6464 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R Z7568 u92 92),(R u65 Z237 65)⟩,⟨(R u24 Z1080 24),Z4890,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2209,(R (R Z5714 u36 36) u100 100),Z2209,Z2209⟩,⟨(R Z3012 u106 106),Z6619,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z484 u26 26),Z4106,(R Z7713 u104 104),(R Z484 u26 26)⟩,⟨Z1381,Z5051,Z1381,Z1381⟩,⟨Z2355,(R Z5848 u106 106),Z2355,Z2355⟩,⟨Z3203,(R Z6763 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z684,Z4498,(R Z7829 u104 104),Z684⟩,⟨Z1542,Z5245,Z1542,Z1542⟩,⟨(R u113 Z2539 113),Z6156,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3412,Z7131,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R Z7279 u82 82),(R u1 Z90 1)⟩,⟨(R u87 Z949 87),Z4757,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2040,Z5603,Z2040,Z2040⟩,⟨Z2859,(R Z6508 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3866,(R Z7617 u104 104),(R u102 (R u70 Z291 70) 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z4934,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2243,Z5750,Z2243,Z2243⟩,⟨Z3086,(R Z6652 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),Z4170,Z7737,(R u79 Z544 79)⟩,⟨Z1414,Z5086,Z1414,Z1414⟩,⟨(R u102 Z2389 102),Z5871,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3247 63),(R Z6841 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1659,(R (R Z5272 u36 36) u100 100),Z1659,Z1659⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6200 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3467,Z7159,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R Z7346 u104 104),Z139⟩,⟨Z980,Z4797,Z980,Z980⟩,⟨Z2122,(R Z5637 u106 106),Z2122,Z2122⟩,⟨(R (R Z2910 u88 88) u104 104),Z6551,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3955,(R Z7651 u92 92),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1247,Z4986,Z1247,Z1247⟩,⟨Z2278,(R (R Z5775 u36 36) u100 100),Z2278,Z2278⟩,⟨(R Z3119 u92 92),(R Z6684 u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z588,Z4244,Z7759,Z588⟩,⟨Z1491,(R (R Z5149 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2475,Z5999,Z2475,Z2475⟩,⟨(R u63 Z3268 63),(R Z7042 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4632,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨Z2647,Z6236,Z2647,Z2647⟩,⟨Z3546,(R Z7191 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7239 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4690,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R (R Z5378 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2699 u100 100),Z6415,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z192 u100 100),Z3773,Z7448,(R Z192 u100 100)⟩,⟨Z1048,(R (R Z4862 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2150,Z5694,Z2150,Z2150⟩,⟨Z2971,Z6592,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R (R Z7687 u92 92) u118 118),(R u65 Z447 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5019 u36 36) u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2339,Z5828,Z2339,Z2339⟩,⟨Z3177,Z6747,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4456,Z7807,(R u79 Z645 79)⟩,⟨Z1528,Z5196,Z1528,Z1528⟩,⟨(R u113 Z2527 113),Z6131,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z7114 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7261 u82 82),(R u1 Z39 1)⟩,⟨(R Z885 u26 26),Z4732,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1990,Z5411,Z1990,Z1990⟩,⟨(R Z2779 u38 38),(R Z6472 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u70 Z276 70),Z3830,(R Z7590 u104 104),(R u70 Z276 70)⟩,⟨(R u24 Z1089 24),Z4899,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2218,(R Z5732 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3037 63),Z6628,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4120,Z7718,(R u90 Z491 90)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5060,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2364,Z5853,Z2364,Z2364⟩,⟨Z3216,Z6783,Z3216,Z3216⟩⟩,⟨⟨(R Z695 u6 6),Z4510,Z7833,(R Z695 u6 6)⟩,⟨Z1550,Z5257,Z1550,Z1550⟩,⟨(R u49 Z2543 49),(R Z6164 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7136,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R (R Z7285 u82 82) u118 118),(R u1 Z101 1)⟩,⟨(R u87 Z960 87),(R (R Z4774 u36 36) u100 100),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5612 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2869 24),Z6524,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z300,Z3875,(R Z7634 u92 92),Z300⟩,⟨(R u24 Z1195 24),Z4941,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2249,(R (R Z5762 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3092,Z6660,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),Z4180,Z7744,(R u79 Z555 79)⟩,⟨Z1447,Z5122,Z1447,Z1447⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6847,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4572 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5276 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6211 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,Z7166,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z162,Z3742,Z7357,Z162⟩,⟨Z984,Z4830,Z984,Z984⟩,⟨(R Z2133 u106 106),Z5647,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),Z6559,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3998,(R Z7662 u92 92),(R u24 Z359 24)⟩,⟨(R u90 Z1264 90),Z4996,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2291 u106 106),(R (R Z5780 u36 36) u100 100),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3123 u92 92),(R Z6695 u118 118),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z600,(R (R Z4274 u36 36) u100 100),(R Z7764 u118 118),Z600⟩,⟨(R Z1497 u95 95),(R (R Z5154 u36 36) u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2479,Z6008,Z2479,Z2479⟩,⟨(R u63 Z3272 63),(R Z7048 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4640,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5347,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z6255,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3555,(R Z7197 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7244 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4700,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1906 102),Z5394,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),Z6428,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3795,(R Z7459 u118 118),(R u1 Z211 1)⟩,⟨Z1058,(R (R Z4866 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2154,Z5703,Z2154,Z2154⟩,⟨(R Z2989 u26 26),(R Z6603 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z455,Z4072,Z7693,Z455⟩,⟨Z1341,(R Z5037 u106 106),Z1341,Z1341⟩,⟨Z2344,Z5833,Z2344,Z2344⟩,⟨Z3191,(R Z6753 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4476 u36 36) u100 100),(R (R Z7821 u104 104) u118 118),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),Z5202,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7118,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3666,(R Z7267 u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z889 u26 26),Z4738,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2016,Z5415,Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z6488 u92 92) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3849,Z7604,(R u102 (R u70 Z283 70) 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z4911 u36 36) u100 100),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2230,(R Z5736 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R Z6636 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4140,(R Z7725 u118 118),(R u90 Z502 90)⟩,⟨Z1400,Z5070,Z1400,Z1400⟩,⟨(R Z2372 u38 38),Z5858,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3226,(R Z6819 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z704,(R (R Z4516 u36 36) u100 100),Z7839,Z704⟩,⟨Z1606,Z5263,Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R Z6176 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7151,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7290 u82 82) u118 118),(R u65 Z116 65)⟩,⟨Z972,Z4781,Z972,Z972⟩,⟨Z2095,(R (R Z5616 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u24 Z2874 24),Z6536,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7640 u92 92),(R u15 Z315 15)⟩,⟨(R u24 Z1199 24),Z4946,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2258,(R (R Z5766 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3099,(R Z6668 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z565,Z4190,(R Z7750 u104 104),Z565⟩,⟨Z1468,(R (R Z5128 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5968,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4580 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5296 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6219 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z7172 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3756,(R Z7380 u104 104),(R Z167 u36 36)⟩,⟨(R u24 Z988 24),Z4838,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2138,(R (R Z5653 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4010 u36 36) u100 100),(R (R Z7670 u92 92) u104 104),(R u70 Z380 70)⟩,⟨(R u90 Z1271 90),(R (R Z5002 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2295,(R (R Z5784 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R Z6704 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z609,Z4304,(R Z7776 u104 104),Z609⟩,⟨Z1503,(R Z5173 u106 106),Z1503,Z1503⟩,⟨Z2503,Z6020,Z2503,Z2503⟩,⟨(R u127 Z3292 127),(R Z7056 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4652 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,Z5361,Z1808,Z1808⟩,⟨Z2678,(R Z6267 u104 104),Z2678,Z2678⟩,⟨Z3572,(R Z7226 u82 82),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32131 ok32131)
