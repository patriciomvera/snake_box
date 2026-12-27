import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s18582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084387488397454164012) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 8560036922513145774088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986815079) (lf 115454224334904) (lf 7986815079) (lf 7986815079)) (lf 3162439)) (node (node (lf 10537246859) (lf 1116992771199762486) (lf 10537246859) (lf 10537246859)) (node (lf 1564855) (lf 8560280119092047478796) (lf 1564855) (lf 1564855)) (node (lf 1657395039200706664) (lf 9003002018643323879512) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 90166329114644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728595) (lf 127554355527716) (lf 1728595) (lf 1728595)) (lf 1153058410315186392) (lf 85767544340496)) (node (node (lf 57728185999399) (lf 107758515421240) (lf 57728185999399) (lf 57728185999399)) (node (lf 1126020317460381850) (lf 127555295051826) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249050817) (lf 7896026204447548293148))) (node (node (node (lf 1409359877) (lf 1135001672419541036) (lf 1409359877) (lf 1409359877)) (node (lf 1458340) (lf 8117369107938839773192) (lf 1458340) (lf 1458340)) (node (lf 8121098345) (lf 1062970465587003448) (lf 8121098345) (lf 8121098345)) (lf 3227987)) (node (node (lf 1224996691971784716) (lf 105560633147456) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953940565910645915652) (lf 458772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727597867093) (lf 963877533110681628)) (node (node (lf 221207) (lf 12819136548) (lf 221207) (lf 221207)) (node (lf 51132995624981) (lf 9002893903664964468772) (lf 51132995624981) (lf 51132995624981)) (lf 2072701) (lf 1116988373152940048)) (node (node (lf 32438747504683) (lf 972885284470063172) (lf 32438747504683) (lf 32438747504683)) (node (lf 2072797) (lf 14496235580) (lf 2072797) (lf 2072797)) (lf 3457297) (lf 1134992876326748188))) (node (node (node (lf 4765048839) (lf 864786791201767470) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 8117540244724680163336) (lf 66524816023607) (lf 66524816023607)) (node (lf 16846266603) (lf 990910671452045372) (lf 16846266603) (lf 16846266603)) (lf 3162467)) (node (node (lf 1243039678052057092) (lf 1117010363385823316) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5973254153) (lf 134148203708436) (lf 5973254153) (lf 5973254153)) (lf 8121147447) (lf 1135014320964337722)) (node (node (lf 417827) (lf 882796792805621798) (lf 417827) (lf 417827)) (node (lf 48934106488855) (lf 97867675353126) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606975708) (lf 7516880912)) (node (node (lf 8633913991695749628042) (lf 1044946171204460618) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1925349) (lf 120959567364166) (lf 1925349) (lf 1925349)) (lf 3227941) (lf 819747498674798632))) (node (node (node (lf 5033271307) (lf 1135002771931168814) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026797) (lf 107761535320076) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676909) (lf 7969939304621831503942) (lf 15906676909) (lf 15906676909)) (lf 3539313)) (node (node (lf 14496743560) (lf 1044909887320743944) (lf 14496743560) (lf 14496743560)) (node (lf 1663117) (lf 1098999263142838292) (lf 1663117) (lf 1663117)) (lf 113643749955258445950943320) (lf 119859854393428)) (node (node (lf 30239724216359) (lf 13289119814) (lf 30239724216359) (lf 30239724216359)) (node (lf 8120901719) (lf 9002893904764476096550) (lf 8120901719) (lf 8120901719)) (lf 2056439) (lf 7895981168451274506268)) (node (node (lf 95119165653132) (lf 882780298318872584) (lf 95119165653132) (lf 95119165653132)) (node (lf 7852630117) (lf 129757136912476) (lf 7852630117) (lf 7852630117)) (lf 3277113) (lf 1116985074618368040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297996777246626889772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289668611578869858322) (lf 9127297032) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577798375) (lf 972885277557686328) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 11611119757) (lf 864793388674187322) (lf 11611119757) (lf 11611119757)) (node (lf 11806492703664705601568) (lf 882795691481792532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577896691) (lf 9003074078436385194076) (lf 16577896691) (lf 16577896691)) (lf 3441023)) (node (node (lf 51131384569877) (lf 6375800852) (lf 51131384569877) (lf 51131384569877)) (node (lf 102158438002440724053245970) (lf 7748434241857140441124) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615707) (lf 819747494782369808)) (node (node (lf 57727112224777) (lf 118753631862840) (lf 57727112224777) (lf 57727112224777)) (node (lf 68725718605853) (lf 13153894456) (lf 68725718605853) (lf 68725718605853)) (lf 3162371) (lf 837755300114546716))) (node (node (node (lf 2483134469) (lf 981879284283686956) (lf 2483134469) (lf 2483134469)) (node (lf 1999012) (lf 972852292208754696) (lf 1999012) (lf 1999012)) (node (lf 136904835915945) (lf 972885277557686332) (lf 136904835915945) (lf 136904835915945)) (lf 3424599)) (node (node (lf 3422724115) (lf 9150548936441364922432) (lf 3422724115) (lf 3422724115)) (node (lf 98531217821735768159698950) (lf 14093533204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13724936101522781798484) (lf 1135014318951071772)) (node (node (lf 1269911) (lf 891817740586237988) (lf 1269911) (lf 1269911)) (node (lf 51133264076869) (lf 9002902910864219226148) (lf 51133264076869) (lf 51133264076869)) (lf 68727329366077) (lf 864793387331960848)) (node (node (lf 96218878664843) (lf 1044942878508122180) (lf 96218878664843) (lf 96218878664843)) (node (lf 778331) (lf 16375513148) (lf 778331) (lf 778331)) (lf 3227925) (lf 7084324435803647606824))) (node (node (node (lf 13355786375) (lf 864786793483468846) (lf 13355786375) (lf 13355786375)) (node (lf 33539064487979) (lf 9003056017858387312648) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846250155) (lf 9002902928456405270596) (lf 16846250155) (lf 16846250155)) (lf 3211625)) (node (node (lf 5838921751) (lf 1135043453861691476) (lf 5838921751) (lf 5838921751)) (node (lf 1663051) (lf 1044942872669356052) (lf 1663051) (lf 1663051)) (lf 16712130775) (lf 107215269298240)) (node (node (lf 1466531) (lf 1062940778773078054) (lf 1466531) (lf 1466531)) (node (lf 135804250415315) (lf 115459861659686) (lf 135804250415315) (lf 135804250415315)) (lf 1056891) (lf 6420223628153316507676)) (node (node (lf 59926403964965) (lf 1062964968028889170) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925351) (lf 127556905664586) (lf 1925351) (lf 1925351)) (lf 3162411) (lf 9297996775047603634216))) (node (node (node (lf 11476770955) (lf 9298276001523035996206) (lf 11476770955) (lf 11476770955)) (node (lf 68723570860077) (lf 127552744914956) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584211051) (lf 9003002008747719229510) (lf 7584211051) (lf 7584211051)) (lf 3252619)) (node (node (lf 3959660571) (lf 860280996711710732) (lf 3959660571) (lf 3959660571)) (node (lf 1810629) (lf 8117315080136474017828) (lf 1810629) (lf 1810629)) (lf 113643749955257345633878072) (lf 981902379597906006)) (node (node (lf 127005338443943) (lf 14094426194) (lf 127005338443943) (lf 127005338443943)) (node (lf 16711885015) (lf 11408965674) (lf 16711885015) (lf 16711885015)) (lf 2023615) (lf 9297933718055750565916)) (node (node (lf 1062944631225090188) (lf 1098953083653881864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852564517) (lf 134156257230956) (lf 7852564517) (lf 7852564517)) (lf 3375425) (lf 9150566937645734903848)))) (node (node (node (node (lf 1597573) (lf 9150449846254446313516) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 118756383326216) (lf 12282388627) (lf 12282388627)) (node (lf 16040911015) (lf 972886377069330488) (lf 16040911015) (lf 16040911015)) (lf 3195211)) (node (node (lf 5301739535) (lf 102262098264122) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 1044925280483049492) (lf 581699) (lf 581699)) (lf 16577880275) (lf 107215269134352)) (node (node (lf 121506572230797) (lf 108858027065364) (lf 121506572230797) (lf 121506572230797)) (node (lf 981902380672499858) (lf 882795691481956388) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599019) (lf 1116985074618007568)) (node (node (lf 128104447402121) (lf 107764957872188) (lf 128104447402121) (lf 128104447402121)) (node (lf 1567320846287716380) (lf 14496235576) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3293443) (lf 864776897878818844))) (node (node (node (lf 4630814725) (lf 7084369475098456277038) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 1044909887320457224) (lf 31339772698647) (lf 31339772698647)) (node (lf 128108541542568) (lf 945864778902454332) (lf 128108541542568) (lf 128108541542568)) (lf 3391835)) (node (node (lf 14161207443) (lf 9298276011418640646208) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575395639430) (lf 15838576660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549875) (lf 1135002771930857507)) (node (node (lf 1564823) (lf 945860936114782244) (lf 1564823) (lf 1564823)) (node (lf 64327403610133) (lf 9002956954059747770404) (lf 64327403610133) (lf 64327403610133)) (lf 139105067245805) (lf 963875879145439248)) (node (node (lf 129204227498123) (lf 1098986074036666436) (lf 129204227498123) (lf 129204227498123)) (node (lf 2105561) (lf 118760409858116) (lf 2105561) (lf 2105561)) (lf 3490077) (lf 9297933724652820332584))) (node (node (node (lf 13355901063) (lf 963865983540903982) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550600218) (lf 90169349013516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68727060930661) (lf 9002956971651933814852) (lf 68727060930661) (lf 68727060930661)) (lf 3309933)) (node (node (lf 1761431) (lf 738665112055087112) (lf 1761431) (lf 1761431)) (node (lf 12175328519691862294538) (lf 1044943972181000212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577781975) (lf 1135014321366990912)) (node (node (lf 88255274378863047984037892) (lf 882798991828877354) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1108004270019068102) (lf 134151559610406) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007727) (lf 756690504942682140)) (node (node (lf 33538124849165) (lf 1062968266563772504) (lf 33538124849165) (lf 33538124849165)) (node (lf 1990891) (lf 127557442535506) (lf 1990891) (lf 1990891)) (lf 3359023) (lf 864783494948585512))) (node (node (node (lf 13624369291) (lf 9297996782744185028662) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311901) (lf 1062926485121597452) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449960527) (lf 8560262143176444936274) (lf 7449960527) (lf 7449960527)) (lf 3449251)) (node (node (lf 10537361547) (lf 76972189777932) (lf 10537361547) (lf 10537361547)) (node (lf 1810573) (lf 11006312484) (lf 1810573) (lf 1810573)) (lf 141303956283625) (lf 119859854573658)) (node (node (lf 8486285992611741450374) (lf 15570821224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104576584825608357357961242) (lf 129753781469226) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067577) (lf 783712102304301084)) (node (node (lf 11142112669538808283150) (lf 7748371176069194350600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638241477) (lf 8117459203021131530290) (lf 15638241477) (lf 15638241477)) (lf 3506497) (lf 7084333445201925619756)))) (node (node (node (node (lf 1597575) (lf 963864884029325356) (lf 1597575) (lf 1597575)) (node (lf 102816619585683) (lf 134149546344456) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076870068535266164902) (lf 1062964968028782648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 95667109314694) (lf 105558754050112) (lf 95667109314694) (lf 95667109314694)) (node (lf 1630403) (lf 945847186716147732) (lf 1630403) (lf 1630403)) (lf 16309182643) (lf 878304192388087836)) (node (node (lf 120956816408716) (lf 120952655151124) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933972369477) (lf 7748515306650433257508) (lf 48933972369477) (lf 48933972369477)) (lf 16846315707) (lf 837765192095219728)) (node (node (lf 1044928033423917192) (lf 891820484734795844) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832853149) (lf 16375513144) (lf 14832853149) (lf 14832853149)) (lf 3293453) (lf 85769423847452))) (node (node (node (lf 11074117765) (lf 7084387489496965791790) (lf 11074117765) (lf 11074117765)) (node (lf 1107989974220161190) (lf 9002893888271801679880) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315742795) (lf 972892974139195452) (lf 7315742795) (lf 7315742795)) (lf 3277149)) (node (node (lf 945853788618670227) (lf 138546787287118) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7047159879) (lf 118753161838612) (lf 7047159879) (lf 7047159879)) (lf 16980549861) (lf 1135014320695902262)) (node (node (lf 4362346513) (lf 1044925280483532836) (lf 4362346513) (lf 4362346513)) (node (lf 64327135043605) (lf 9003001990056021557284) (lf 64327135043605) (lf 64327135043605)) (lf 141304224653533) (lf 1135012667535654928)) (node (node (lf 6862972516324592599178) (lf 1062958370959122502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 827459) (lf 134153572876356) (lf 827459) (lf 827459)) (lf 3440927) (lf 6863008542915004121128))) (node (node (node (lf 11342520455) (lf 1135002771931119662) (lf 11342520455) (lf 11342520455)) (node (lf 1126004372998078634) (lf 93467883945996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139104127639725) (lf 9003002007648207601732) (lf 139104127639725) (lf 139104127639725)) (lf 3441009)) (node (node (lf 14563860617) (lf 882780300131205128) (lf 14563860617) (lf 14563860617)) (node (lf 1053962173196812426) (lf 1098993765584617492) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 66528306077785) (lf 13087146062)) (node (node (lf 11342749829) (lf 1564728) (lf 11342749829) (lf 11342749829)) (node (lf 1108003719927611542) (lf 882796790993584166) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105595) (lf 6715389547731715719196)) (node (node (lf 95119232770189) (lf 1099005860212703295) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315726437) (lf 127557845188696) (lf 7315726437) (lf 7315726437)) (lf 3326259) (lf 92366493564968))) (node (node (node (lf 15944059559947) (lf 100061195911222) (lf 15944059559947) (lf 15944059559947)) (node (lf 516151) (lf 7969885229540465754124) (lf 516151) (lf 516151)) (node (lf 16040911023) (lf 8707908153360427843666) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 14698111123) (lf 990868890211549196) (lf 14698111123) (lf 14698111123)) (node (lf 1062970471896088716) (lf 111061680865316) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 9445854497302812360920) (lf 1135043458626453624)) (node (node (lf 31338833174565) (lf 16375513183) (lf 31338833174565) (lf 31338833174565)) (node (lf 1126020867820241098) (lf 107764085456946) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8658034753) (lf 9297942725255005323292)) (node (node (lf 131403384971431) (lf 9002749773083725561864) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443547845) (lf 8560235103986494619698) (lf 16443547845) (lf 16443547845)) (lf 3227973) (lf 7084369473998944649260))))) (node (node (node (node (node (lf 155653) (lf 837764094328520748) (lf 155653) (lf 155653)) (node (lf 1071961176664227982) (lf 93467615510536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7047274535) (lf 127550328635448) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 11610988683) (lf 1135007169977679926) (lf 11610988683) (lf 11610988683)) (node (lf 1564847) (lf 9003001976861882023948) (lf 1564847) (lf 1564847)) (node (lf 7852679251) (lf 9003056061838852423768) (lf 7852679251) (lf 7852679251)) (lf 3359103)) (node (node (lf 1286173) (lf 91265840758804) (lf 1286173) (lf 1286173)) (node (lf 50033618231379) (lf 129753378816036) (lf 50033618231379) (lf 50033618231379)) (lf 1153058410180968664) (lf 85769423388688)) (node (node (lf 57727112241161) (lf 108858027065400) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810525) (lf 129754318340146) (lf 1810525) (lf 1810525)) (lf 2105593) (lf 9150404801462079504412))) (node (node (node (lf 2483101701) (lf 963864885774172204) (lf 2483101701) (lf 2483101701)) (node (lf 16376021156) (lf 8560090965708674318344) (lf 16376021156) (lf 16376021156)) (node (lf 7584161833) (lf 1062977062656868408) (lf 7584161833) (lf 7584161833)) (lf 3277139)) (node (node (lf 1224996691971784712) (lf 1116998268757901376) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 125357547602052) (lf 491540) (lf 125357547602052) (lf 125357547602052)) (lf 66528306045013) (lf 981891931620196380)) (node (node (lf 221199) (lf 11006631972) (lf 221199) (lf 221199)) (node (lf 64327135158341) (lf 7969885242734605287460) (lf 64327135158341) (lf 64327135158341)) (lf 68727732019293) (lf 1135002771930857488)) (node (node (lf 90068884478223274941366282) (lf 972885278027612228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810589) (lf 14764703804) (lf 1810589) (lf 1810589)) (lf 3490065) (lf 9298275991627431346204))) (node (node (node (lf 9597689991) (lf 864786791604420654) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136297) (lf 8560262102494514708488) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906726059) (lf 1044953867785797692) (lf 15906726059) (lf 15906726059)) (lf 3228003)) (node (node (lf 10182981046450943836164) (lf 119854284357716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7046995977) (lf 891820483057057812) (lf 7046995977) (lf 7046995977)) (lf 7986667575) (lf 107215269249088)) (node (node (lf 1351843) (lf 972868785353195558) (lf 1351843) (lf 1351843)) (node (lf 103367511432038939215151126) (lf 11140530214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606910172) (lf 136347495596048)) (node (node (lf 1417261) (lf 1062960569982378058) (lf 1417261) (lf 1417261)) (node (lf 1990885) (lf 127556637229126) (lf 1990885) (lf 1990885)) (lf 3260709) (lf 7084387486198430908456))) (node (node (node (lf 5033517067) (lf 981880383795314734) (lf 5033517067) (lf 5033517067)) (node (lf 35738222026781) (lf 108861046964236) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980484269) (lf 8117513257211776352326) (lf 16980484269) (lf 16980484269)) (lf 3178869)) (node (node (lf 1769608) (lf 1062924286098661384) (lf 1769608) (lf 1769608)) (node (lf 13624713357) (lf 1099005860212703252) (lf 13624713357) (lf 13624713357)) (lf 113643749955258445950812216) (lf 13087146068)) (node (node (lf 56628540203047) (lf 13288333382) (lf 56628540203047) (lf 56628540203047)) (node (lf 8120901717) (lf 9002956955159259398182) (lf 8120901717) (lf 8120901717)) (lf 2056431) (lf 8043555121041219354652)) (node (node (lf 129753983303844) (lf 891787497707831304) (lf 129753983303844) (lf 129753983303844)) (node (lf 7315693637) (lf 134155183489116) (lf 7315693637) (lf 7315693637)) (lf 3391803) (lf 1134999473396285480)))) (node (node (node (node (lf 1106053) (lf 864785692092792876) (lf 1106053) (lf 1106053)) (node (lf 11289920813158002606098) (lf 107761266884616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15638257863) (lf 990899676335603768) (lf 15638257863) (lf 15638257863)) (lf 3375433)) (node (node (lf 774704907278172292) (lf 864793390553235514) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11806492703664705568800) (lf 945846087204503572) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846332147) (lf 3506559)) (node (node (lf 51131384569869) (lf 6375833620) (lf 51131384569869) (lf 51131384569869)) (node (lf 102158438020455122562727954) (lf 8117369123332002562084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615675) (lf 864783491727163408)) (node (node (lf 57728185999369) (lf 120952655151160) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725718556701) (lf 13288128568) (lf 68725718556701) (lf 68725718556701)) (lf 3187075) (lf 9150422815860589019164))) (node (node (node (lf 4630618117) (lf 1116987273641852972) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 1044909887320424456) (lf 1499191) (lf 1499191)) (node (lf 136904835899561) (lf 990899676335603772) (lf 136904835899561) (lf 136904835899561)) (lf 3490135)) (node (node (lf 5570207763) (lf 981890279399964736) (lf 5570207763) (lf 5570207763)) (node (lf 126458200121538) (lf 14496235540) (lf 126458200121538) (lf 126458200121538)) (lf 13724936103172250566740) (lf 107213927120940)) (node (node (lf 1269903) (lf 891802892548751396) (lf 1269903) (lf 1269903)) (node (lf 51133264076821) (lf 7969939285930133831716) (lf 51133264076821) (lf 51133264076821)) (lf 68727329235005) (lf 102260219002896)) (node (node (lf 129204361732267) (lf 1044942872669577284) (lf 129204361732267) (lf 129204361732267)) (node (lf 778327) (lf 108864805060676) (lf 778327) (lf 778327)) (lf 3277077) (lf 774711500521963560))) (node (node (node (lf 11208351879) (lf 9150449847353957941294) (lf 11208351879) (lf 11208351879)) (node (lf 33539064487963) (lf 9395404812) (lf 33539064487963) (lf 33539064487963)) (node (lf 15772246187) (lf 8117513256112264724548) (lf 15772246187) (lf 15772246187)) (lf 3178861)) (node (node (lf 1237139) (lf 1117010363386036310) (lf 1237139) (lf 1237139)) (node (lf 12175328519692063694914) (lf 1062957271447273492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130743) (lf 963877535526600768)) (node (node (lf 1351717) (lf 12819185706) (lf 1351717) (lf 1351717)) (node (lf 119311441748119) (lf 120957419880486) (lf 119311441748119) (lf 119311441748119)) (lf 1056887) (lf 6715371533333206204444)) (node (node (lf 33538124898317) (lf 1098993770618060882) (lf 33538124898317) (lf 33538124898317)) (node (lf 1990887) (lf 129755928952906) (lf 1990887) (lf 1990887)) (lf 3244331) (lf 864783492666884136))) (node (node (node (lf 11476787339) (lf 7084387493895012302902) (lf 11476787339) (lf 11476787339)) (node (lf 68723570860061) (lf 129751768203276) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211047) (lf 9003056051943247773766) (lf 7584211047) (lf 7584211047)) (lf 3375481)) (node (node (lf 6107144219) (lf 765688908842614796) (lf 6107144219) (lf 6107144219)) (node (lf 1941701) (lf 8707610890496253411364) (lf 1941701) (lf 1941701)) (lf 136905775554793) (lf 117660831318102)) (node (node (lf 127005875314855) (lf 14496292952) (lf 127005875314855) (lf 127005875314855)) (node (lf 2040025) (lf 11408998442) (lf 2040025) (lf 2040025)) (lf 1958079) (lf 6715398554930970476572)) (node (node (lf 129753983254668) (lf 90169080578056) (lf 129753983254668) (lf 129753983254668)) (node (lf 6778560549) (lf 945853783786061874) (lf 6778560549) (lf 6778560549)) (lf 3408193) (lf 1116985074618597416)))) (node (node (node (node (lf 1138823) (lf 9298023798844391161900) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 120955406614536) (lf 16308953267) (lf 16308953267)) (node (lf 16577781959) (lf 1062960569982206008) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 5301985295) (lf 1116994970223018042) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 1098968476816801812) (lf 614467) (lf 614467)) (lf 16577880243) (lf 13086916624)) (node (node (lf 10537353356) (lf 111057050353684) (lf 10537353356) (lf 10537353356)) (node (lf 1089988771729391762) (lf 972867685371543588) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980599003) (lf 783720896249823248)) (node (node (lf 128104447385737) (lf 107758515421244) (lf 128104447385737) (lf 128104447385737)) (node (lf 1567320846287667228) (lf 14764703800) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3178765) (lf 9150449837458353291292))) (node (node (node (lf 9463472261) (lf 819750794927980590) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 7748515291257270468616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136355080093864) (lf 972886377069330492) (lf 136355080093864) (lf 136355080093864)) (lf 3490139)) (node (node (lf 12013756563) (lf 119852807913550) (lf 12013756563) (lf 12013756563)) (node (lf 5973270597) (lf 16375513108) (lf 5973270597) (lf 5973270597)) (lf 139104933028069) (lf 1135002771931029550)) (node (node (lf 104463940632718) (lf 972867685841567780) (lf 104463940632718) (lf 104463940632718)) (node (lf 64327672045637) (lf 8117540260117842952228) (lf 64327672045637) (lf 64327672045637)) (lf 139105067245789) (lf 981890277923356688)) (node (node (lf 102816082649227) (lf 909835982755938374) (lf 102816082649227) (lf 102816082649227)) (node (lf 17181671640) (lf 120959433146436) (lf 17181671640) (lf 17181671640)) (lf 3522845) (lf 6715398561528040243240))) (node (node (node (lf 13356032135) (lf 981880382318821422) (lf 13356032135) (lf 13356032135)) (node (lf 102816351084699) (lf 738667308729532428) (lf 102816351084699) (lf 102816351084699)) (node (lf 68727060930605) (lf 8707836088069808390212) (lf 68727060930605) (lf 68727060930605)) (lf 3342701)) (node (node (lf 12282159251) (lf 12818907144) (lf 12282159251) (lf 12282159251)) (node (lf 99740291233317385788735498) (lf 990907372917112852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781943) (lf 13086916686)) (node (node (lf 10773348921001831055364) (lf 990885382885965866) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972895731106496662) (lf 801731996895559718) (lf 972895731106496662) (lf 972895731106496662)) (lf 974959) (lf 756690506821730332)) (node (node (lf 59927477723173) (lf 1044956066809110620) (lf 59927477723173) (lf 59927477723173)) (node (lf 1990851) (lf 129756465823826) (lf 1990851) (lf 1990851)) (lf 3162419) (lf 9150449844055423057960))) (node (node (node (lf 13624500363) (lf 864791189650931766) (lf 13624500363) (lf 13624500363)) (node (lf 68723570745373) (lf 7305793435686459179020) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927759) (lf 8707836095766389784658) (lf 7449927759) (lf 7449927759)) (lf 3473785)) (node (node (lf 12550643867) (lf 882810539720867852) (lf 12550643867) (lf 12550643867)) (node (lf 1941645) (lf 11006345252) (lf 1941645) (lf 1941645)) (lf 141303956283609) (lf 1117012567442522202)) (node (node (lf 8486322021408760414342) (lf 15839256684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 138003542139091) (lf 8117540263416377835562) (lf 138003542139091) (lf 138003542139091)) (lf 8658067569) (lf 783712102706954268)) (node (node (lf 11142328850567594852366) (lf 7969732104954111623176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638241445) (lf 8560181060790966075442) (lf 15638241445) (lf 15638241445)) (lf 3522881) (lf 783720898799976492)))) (node (node (node (node (lf 1204363) (lf 981879282807242796) (lf 1204363) (lf 1204363)) (node (lf 133603213598867) (lf 7305712368694143107080) (lf 133603213598867) (lf 133603213598867)) (node (lf 1908841) (lf 1098993765584617528) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 10035172900632860393480) (lf 981890277923471424) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1663171) (lf 1044926379994693652) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 878307490923020316)) (node (node (lf 14765236364) (lf 127550328922132) (lf 14765236364) (lf 14765236364)) (node (lf 48933972369429) (lf 7969876235535350530084) (lf 48933972369429) (lf 48933972369429)) (lf 16846250203) (lf 95662746484752)) (node (node (lf 127554691580040) (lf 909834883244310596) (lf 127554691580040) (lf 127554691580040)) (node (lf 16980353243) (lf 13153894460) (lf 16980353243) (lf 16980353243)) (lf 3326221) (lf 1116978477548601372))) (node (node (node (lf 13221601413) (lf 837765193437495342) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220161174) (lf 9002902895471056437256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315742763) (lf 990907372917112892) (lf 7315742763) (lf 7315742763)) (lf 3342685)) (node (node (lf 1243008891726479364) (lf 981902372551442510) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5973270537) (lf 120952453529620) (lf 5973270537) (lf 5973270537)) (lf 1135043461982863588) (lf 107214866595898)) (node (node (lf 303139) (lf 1062954526426628132) (lf 303139) (lf 303139)) (node (lf 1761367) (lf 8707908128071660404772) (lf 1761367) (lf 1761367)) (lf 139104664527069) (lf 5637783568)) (node (node (lf 8633913991695816810658) (lf 945866978798223434) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 942187) (lf 111063962566726) (lf 942187) (lf 942187)) (lf 3490079) (lf 7084369471799921393704))) (node (node (node (lf 11342520453) (lf 963865983540953134) (lf 11342520453) (lf 11342520453)) (node (lf 1126004372998078618) (lf 765688906493804556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726061) (lf 8707908145663846449220) (lf 15906726061) (lf 15906726061)) (lf 3457393)) (node (node (lf 1228936) (lf 909801897895477256) (lf 1228936) (lf 1228936)) (node (lf 1663173) (lf 1044953867785797652) (lf 1663173) (lf 1663173)) (lf 66528306077753) (lf 136352529055822)) (node (node (lf 15369314469) (lf 1564732) (lf 15369314469) (lf 15369314469)) (node (lf 1777753) (lf 1062940778772758566) (lf 1777753) (lf 1777753)) (lf 2105591) (lf 7084324429206577840156)) (node (node (lf 130303739125925) (lf 76974940848136) (lf 130303739125925) (lf 130303739125925)) (node (lf 7852597349) (lf 129756868477016) (lf 7852597349) (lf 7852597349)) (lf 3359031) (lf 1116985074618318888))) (node (node (node (lf 15944059559941) (lf 963870381587415094) (lf 15944059559941) (lf 15944059559941)) (node (lf 516143) (lf 8560181039900245147660) (lf 516143) (lf 516143)) (node (lf 1657386792662171752) (lf 9003056058540317540434) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375485)) (node (node (lf 12550627467) (lf 1044912086343999500) (lf 12550627467) (lf 12550627467)) (node (lf 12322848423038629232654) (lf 115459727441956) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1153058410315284712) (lf 774704900767711248)) (node (node (lf 22542605918217) (lf 882803389875388466) (lf 22542605918217) (lf 22542605918217)) (node (lf 990912328639266970) (lf 115460666966066) (lf 990912328639266970) (lf 990912328639266970)) (lf 8657969217) (lf 6863008536317934354460)) (node (node (lf 131403384938639) (lf 91268592222216) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443547813) (lf 8117540267814424346674) (lf 16443547813) (lf 16443547813)) (lf 3260741) (lf 819749695819005996))))) (node (node (node (node (node (lf 155655) (lf 837764096207568940) (lf 155655) (lf 155655)) (node (lf 8781505959233624260750) (lf 97865662087176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6912794663) (lf 891820483057057848) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 10537246853) (lf 963870383332311094) (lf 10537246853) (lf 10537246853)) (node (lf 1581121) (lf 747687700647411732) (lf 1581121) (lf 1581121)) (node (lf 7852679219) (lf 9003074076237361938520) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 33537050976269) (lf 1564692) (lf 33537050976269) (lf 33537050976269)) (node (lf 102158438020456222141603906) (lf 134151425392676) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056315) (lf 774711497837576208)) (node (node (lf 31338833158153) (lf 111057050353720) (lf 31338833158153) (lf 31338833158153)) (node (lf 68725718605909) (lf 134152364916786) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049) (lf 7084387479601361141788))) (node (node (node (lf 4630585349) (lf 9150548925446248644652) (lf 4630585349) (lf 4630585349)) (node (lf 1999026) (lf 882780298319167496) (lf 1999026) (lf 1999026)) (node (lf 8121032745) (lf 891820483057057852) (lf 8121032745) (lf 8121032745)) (lf 3359063)) (node (node (lf 1224996691971768328) (lf 1135012667535818816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1630279) (lf 13153894420) (lf 1630279) (lf 1630279)) (lf 13724936103172250681428) (lf 107212853608476)) (node (node (lf 188431) (lf 882810541331480612) (lf 188431) (lf 188431)) (node (lf 46734814781461) (lf 8117459195324550135844) (lf 46734814781461) (lf 46734814781461)) (lf 68727732019261) (lf 864791188308672528)) (node (node (lf 90068884532266470469812234) (lf 990899682979577924) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16980353181) (lf 15570108476) (lf 16980353181) (lf 16980353181)) (lf 3522833) (lf 6420241649148895789096))) (node (node (node (lf 10134560903) (lf 7896071250339426730030) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023593) (lf 9002983960264349253640) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040943787) (lf 1044956066809086012) (lf 16040943787) (lf 16040943787)) (lf 3260771)) (node (node (lf 1243039678521843716) (lf 136347495825492) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 7047159817) (lf 945863679390810132) (lf 7047159817) (lf 7047159817)) (lf 16712130803) (lf 105558753935395)) (node (node (lf 1368227) (lf 990883183862710310) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215052822) (lf 11140562982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1139548161054703836) (lf 136347495825424)) (node (node (lf 33538124898341) (lf 990907373118521426) (lf 33538124898341) (lf 33538124898341)) (node (lf 1876163) (lf 129755660517446) (lf 1876163) (lf 1876163)) (lf 3309861) (lf 837761897184313384))) (node (node (node (lf 9597722763) (lf 1116988373153480750) (lf 9597722763) (lf 9597722763)) (node (lf 68723839311931) (lf 118756651761676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135037413930598572) (lf 8560235114981610897478) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277173)) (node (node (lf 1269787) (lf 76972189450252) (lf 1269787) (lf 1269787)) (node (lf 14832722061) (lf 91270471270436) (lf 14832722061) (lf 14832722061)) (lf 113643491687329514818043960) (lf 136352529055828)) (node (node (lf 100617059377319) (lf 13557555274) (lf 100617059377319) (lf 100617059377319)) (node (lf 16711885015) (lf 8707908129171172032550) (lf 16711885015) (lf 16711885015)) (lf 2056383) (lf 774704905331245084)) (node (node (lf 1062944631225090188) (lf 945830694041583624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7315693605) (lf 129757942218856) (lf 7315693605) (lf 7315693605)) (lf 3522875) (lf 963862686750916648)))) (node (node (node (node (lf 1138821) (lf 7896071249239915102252) (lf 1138821) (lf 1138821)) (node (lf 11289920815357025861650) (lf 108860778528776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15638257831) (lf 1044942872669356088) (lf 15638257831) (lf 15638257831)) (lf 3424585)) (node (node (lf 1171471) (lf 9150449853951027707962) (lf 1171471) (lf 1171471)) (node (lf 17181450430) (lf 972867685371379732) (lf 17181450430) (lf 17181450430)) (lf 16443662547) (lf 3539327)) (node (node (lf 85837127663781805736280084) (lf 107764957872148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133605361344659) (lf 8560090981101837107236) (lf 133605361344659) (lf 133605361344659)) (lf 8255135803) (lf 92364614205456)) (node (node (lf 92919941079177) (lf 127550328922168) (lf 92919941079177) (lf 92919941079177)) (node (lf 1567320846287716436) (lf 13556596792) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3219847) (lf 9297996768450533867548))) (node (node (node (lf 2483200005) (lf 1135001672419770412) (lf 2483200005) (lf 2483200005)) (node (lf 31339772796967) (lf 882780298319200264) (lf 31339772796967) (lf 31339772796967)) (node (lf 136355080093924) (lf 1044942872669356092) (lf 136355080093924) (lf 136355080093924)) (lf 3539287)) (node (node (lf 3422773267) (lf 1116998268758130752) (lf 3422773267) (lf 3422773267)) (node (lf 117661100425350) (lf 14764703764) (lf 117661100425350) (lf 117661100425350)) (lf 139104933028083) (lf 963877534184423468)) (node (node (lf 1564827) (lf 909832139095752740) (lf 1564827) (lf 1564827)) (node (lf 64327403610181) (lf 8117513238520078680100) (lf 64327403610181) (lf 64327403610181)) (lf 68726792364093) (lf 105558351282192)) (node (node (lf 102815948431499) (lf 1062957277017636932) (lf 102815948431499) (lf 102815948431499)) (node (lf 778319) (lf 111063828348996) (lf 778319) (lf 778319)) (lf 3293461) (lf 774711502401011752))) (node (node (node (lf 13355835527) (lf 9298023799943902789678) (lf 13355835527) (lf 13355835527)) (node (lf 67624059232299) (lf 882782497342128140) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224444023324234301610) (lf 8560235113882099269700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397)) (node (node (lf 1237127) (lf 1117012562409291866) (lf 1237127) (lf 1237127)) (node (lf 12175256455500754599946) (lf 1098986069003108372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880279) (lf 107215269527616)) (node (node (lf 10773096719422698307588) (lf 11409285162) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 135804116164807) (lf 127554489745446) (lf 135804116164807) (lf 135804116164807)) (lf 1056879) (lf 6862945485923151052828)) (node (node (lf 59927477723179) (lf 990910671653404760) (lf 59927477723179) (lf 59927477723179)) (node (lf 1892547) (lf 118761349382226) (lf 1892547) (lf 1892547)) (lf 3309867) (lf 864783493069537320))) (node (node (node (lf 13624270987) (lf 837769591886659638) (lf 13624270987) (lf 13624270987)) (node (lf 35738221912093) (lf 134149814779916) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584211023) (lf 9003056054142271029322) (lf 7584211023) (lf 7584211023)) (lf 3408249)) (node (node (lf 6107389979) (lf 12818939916) (lf 6107389979) (lf 6107389979)) (node (lf 1613965) (lf 93469494558756) (lf 1613965) (lf 1613965)) (lf 136905775554777) (lf 1117010368419266646)) (node (node (lf 6715398561535624495238) (lf 14765514844) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1794139) (lf 107763548586026) (lf 1794139) (lf 1794139)) (lf 1153058960071049406) (lf 6862972507520915324956)) (node (node (lf 1433647) (lf 7231862342004387381256) (lf 1433647) (lf 1433647)) (node (lf 15906709733) (lf 990889780730855474) (lf 15906709733) (lf 15906709733)) (lf 3440961) (lf 1134999473396514856)))) (node (node (node (node (lf 1204359) (lf 94563637772332) (lf 1204359) (lf 1204359)) (node (lf 12550824083) (lf 127552476479496) (lf 12550824083) (lf 12550824083)) (node (lf 16577781927) (lf 972892974139195448) (lf 16577781927) (lf 16577781927)) (lf 3260747)) (node (node (lf 11745222795) (lf 1135009369000935482) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 11140382740) (lf 680003) (lf 680003)) (lf 16846315731) (lf 117660831105040)) (node (node (lf 120956816408716) (lf 115455096930324) (lf 120956816408716) (lf 120956816408716)) (node (lf 1089990970752647314) (lf 1062939679261130788) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980598971) (lf 864785690750451728)) (node (node (lf 92919873962120) (lf 111057050353724) (lf 92919873962120) (lf 92919873962120)) (node (lf 1810651) (lf 15570108472) (lf 1810651) (lf 1810651)) (lf 3244301) (lf 9298023790048298139676))) (node (node (node (lf 11074084997) (lf 819750797209681966) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407757334) (lf 8117450172732132589576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136355080077480) (lf 990900775847247932) (lf 136355080077480) (lf 136355080077480)) (lf 3178845)) (node (node (lf 14161240211) (lf 7516880974) (lf 14161240211) (lf 14161240211)) (node (lf 7047012421) (lf 107756703383572) (lf 7047012421) (lf 7047012421)) (lf 16980582645) (lf 107214598209590)) (node (node (lf 2214830097) (lf 990882084351082532) (lf 2214830097) (lf 2214830097)) (node (lf 51132995510293) (lf 8560262117887677497380) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719085) (lf 105560632983568)) (node (node (lf 129204361715851) (lf 990900776048754758) (lf 129204361715851) (lf 129204361715851)) (node (lf 843877) (lf 127556503011396) (lf 843877) (lf 843877)) (lf 3359007) (lf 783718699374067752))) (node (node (node (lf 1122313) (lf 95665028448302) (lf 1122313) (lf 1122313)) (node (lf 138001260109995) (lf 7969732107153134878732) (lf 138001260109995) (lf 138001260109995)) (node (lf 13429788191944845590572) (lf 9002983993249698086980) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3285391)) (node (node (lf 12282159239) (lf 9127583752) (lf 12282159239) (lf 12282159239)) (node (lf 15772377291) (lf 1044950569250865172) (lf 15772377291) (lf 15772377291)) (lf 16577650871) (lf 117660831105102)) (node (node (lf 10773348923200854310916) (lf 1062942977796333610) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1108004270019068054) (lf 8560090982201348735014) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 909407) (lf 9150341751067296202780)) (node (node (lf 59926403915789) (lf 1062970465587028060) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929278100447367282850) (lf 134154512400466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955) (lf 9298023796645367906344))) (node (node (node (lf 7453250302387237781643) (lf 7896071254737473241142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532543) (lf 7969876222341210996748) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 8560280157574954451026) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 14698127515) (lf 882782499154460684) (lf 14698127515) (lf 14698127515)) (node (lf 14832672909) (lf 107763145932836) (lf 14832672909) (lf 14832672909)) (lf 136905641238745) (lf 1135026965952036954)) (node (node (lf 8486322024707295297670) (lf 15838576735) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510733439131) (lf 9003001993354556440618) (lf 121510733439131) (lf 121510733439131)) (lf 8658067521) (lf 783712104586002460)) (node (node (lf 11142328850567594819598) (lf 8117306057544056471560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443613413) (lf 7969939293626715226162) (lf 16443613413) (lf 16443613413)) (lf 3547567) (lf 9297942734051098345516)))) (node (node (node (node (lf 1597579) (lf 94565516869676) (lf 1597579) (lf 1597579)) (node (lf 8929061901273685835922) (lf 7748434226463977652232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7584161895) (lf 1044953867785797688) (lf 7584161895) (lf 7584161895)) (lf 3490127)) (node (node (lf 10035172900632860393480) (lf 105560633098304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1728707) (lf 1098969576328445972) (lf 1728707) (lf 1728707)) (lf 66528306159701) (lf 107212853329948)) (node (node (lf 270359) (lf 129749620613140) (lf 270359) (lf 270359)) (node (lf 51132995625029) (lf 8560172045895129923620) (lf 51132995625029) (lf 51132995625029)) (lf 16846250171) (lf 95663149137936)) (node (node (lf 127554691563656) (lf 945863686705791044) (lf 127554691563656) (lf 127554691563656)) (node (lf 14832853149) (lf 13288128572) (lf 14832853149) (lf 14832853149)) (lf 3375377) (lf 1134992876326518812))) (node (node (node (lf 13221798021) (lf 837765195719196718) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220062870) (lf 8117513223126915891208) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7181262891) (lf 1044950569250865212) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 119854284357710) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7047012361) (lf 127550328602644) (lf 7047012361) (lf 7047012361)) (lf 2023543) (lf 107214866645050)) (node (node (lf 319523) (lf 1062939679261450276) (lf 319523) (lf 319523)) (node (lf 65426915254355) (lf 9003056033251550101540) (lf 65426915254355) (lf 65426915254355)) (lf 9445872513900345131228) (lf 7516831760)) (node (node (lf 8633859947400709554314) (lf 972888576562495562) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106994141370981130044981282) (lf 115462009143366) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789) (lf 819747496795750440))) (node (node (node (lf 92368171745412) (lf 95665028497454) (lf 92368171745412) (lf 92368171745412)) (node (lf 1126004372998013082) (lf 9395699724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980484325) (lf 9003056050843736145988) (lf 16980484325) (lf 16980484325)) (lf 3482023)) (node (node (lf 14496743560) (lf 972852292678778888) (lf 14496743560) (lf 14496743560)) (node (lf 1810635) (lf 1062968266563715092) (lf 1810635) (lf 1810635)) (lf 66528305946681) (lf 138551552344142)) (node (node (lf 8412490009117514285188) (lf 13154902084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973401685) (lf 7748515307749944885286) (lf 5973401685) (lf 5973401685)) (lf 2105583) (lf 774704903049543708)) (node (node (lf 130303739125901) (lf 738665108095533064) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047258181) (lf 134154915053656) (lf 7047258181) (lf 7047258181)) (lf 3424567) (lf 963862685006069800))) (node (node (node (lf 24740957921293) (lf 100063074959414) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581247) (lf 8117540246923703418892) (lf 1581247) (lf 1581247)) (node (lf 1657395039200723052) (lf 8560280160873489334360) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3391869)) (node (node (lf 14698111115) (lf 1062926485121916940) (lf 14698111115) (lf 14698111115)) (node (lf 12322920488879339945998) (lf 118758262374436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1153058410315284696) (lf 783712100156669968)) (node (node (lf 57727112241189) (lf 1044932977064927282) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126020867820241050) (lf 118759201898546) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249050873) (lf 7084369465202851627036)) (node (node (lf 855780147877691534) (lf 747672308692598792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15369543845) (lf 8560262125584258891826) (lf 15369543845) (lf 15369543845)) (lf 3293509) (lf 819749697698054188))))) (node (node (node (node (node (lf 155659) (lf 9150422824656682041388) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 9127264264) (lf 1466419) (lf 1466419)) (node (lf 16040927463) (lf 945863679390810168) (lf 16040927463) (lf 16040927463)) (lf 3260743)) (node (node (lf 11610988677) (lf 1116992771199991862) (lf 11610988677) (lf 11610988677)) (node (lf 96718788228421268288241696) (lf 11006148628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986896947) (lf 9003056064037875679324) (lf 7986896947) (lf 7986896947)) (lf 3408255)) (node (node (lf 51129237020685) (lf 778260) (lf 51129237020685) (lf 51129237020685)) (node (lf 102157552558725185994768402) (lf 7305712384087305895972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389615723) (lf 783718697226534928)) (node (node (lf 57728185999397) (lf 115455096930360) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133398294557) (lf 491576) (lf 51133398294557) (lf 51133398294557)) (lf 2105537) (lf 837755298235498524))) (node (node (node (lf 1409392645) (lf 9298122878036193493036) (lf 1409392645) (lf 1409392645)) (node (lf 16376021156) (lf 891787497708126216) (lf 16376021156) (lf 16376021156)) (node (lf 108807751488355205487820840) (lf 945863679390810172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408215)) (node (node (lf 1204243) (lf 963875880890449984) (lf 1204243) (lf 1204243)) (node (lf 5839118407) (lf 13288128532) (lf 5839118407) (lf 5839118407)) (lf 13724918087124272316500) (lf 1116999920441557020)) (node (node (lf 86441664369572614215221262) (lf 882795693293994020) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327135158293) (lf 8560181053094384680996) (lf 64327135158293) (lf 64327135158293)) (lf 68727329366109) (lf 100061195714576)) (node (node (lf 102816082665643) (lf 990899676537126980) (lf 102816082665643) (lf 102816082665643)) (node (lf 16980353181) (lf 15838576700) (lf 16980353181) (lf 16980353181)) (lf 3178773) (lf 6715389554328785485864))) (node (node (node (lf 11208302727) (lf 8043645202929371578414) (lf 11208302727) (lf 11208302727)) (node (lf 1405189058262908968) (lf 8560280116893024223240) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16846250187) (lf 8560181070686570725444) (lf 16846250187) (lf 16846250187)) (lf 3342691)) (node (node (lf 1237015) (lf 138546787516500) (lf 1237015) (lf 1237015)) (node (lf 1477237858288320520) (lf 990899676335603732) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 16712130791) (lf 105558753960000)) (node (node (lf 1400995) (lf 1044926379995160614) (lf 1400995) (lf 1400995)) (node (lf 119311441748167) (lf 107763280150566) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609204256988) (lf 6346436651858344083484)) (node (node (lf 24741897609229) (lf 1044950569250971730) (lf 24741897609229) (lf 24741897609229)) (node (lf 1876131) (lf 134153707094086) (lf 1876131) (lf 1876131)) (lf 3326245) (lf 9150422822457658785832))) (node (node (node (lf 10403029131) (lf 1135002771931398190) (lf 10403029131) (lf 10403029131)) (node (lf 33539064438813) (lf 120955675049996) (lf 33539064438813) (lf 33539064438813)) (node (lf 1957999) (lf 8560280150977884684358) (lf 1957999) (lf 1957999)) (lf 3309941)) (node (node (lf 1946378259) (lf 860277698176778252) (lf 1946378259) (lf 1946378259)) (node (lf 15906463885) (lf 7231871364596804927524) (lf 15906463885) (lf 15906463885)) (lf 113643749955258445145505848) (lf 138551552344148)) (node (node (lf 96218610196615) (lf 13556768842) (lf 96218610196615) (lf 96218610196615)) (node (lf 1777879) (lf 97867943788586) (lf 1777879) (lf 1777879)) (lf 2023663) (lf 9150359765465805717532)) (node (node (lf 129753983303820) (lf 1044909887320129544) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852564549) (lf 134155988795496) (lf 7852564549) (lf 7852564549)) (lf 3350935) (lf 981877085260431400)))) (node (node (node (node (lf 1204357) (lf 864785693971841068) (lf 1204357) (lf 1204357)) (node (lf 12550856883) (lf 115457848393736) (lf 12550856883) (lf 12550856883)) (node (lf 16040911047) (lf 1098986069003108408) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 3154255887) (lf 9298023806540972556346) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 990882084149297172) (lf 565315) (lf 565315)) (lf 16443662515) (lf 95662008287248)) (node (node (lf 85837127663781805736280076) (lf 107758515421204) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1089990970954113218) (lf 90163980468260) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16980599027) (lf 92366493253648)) (node (node (lf 128104447402149) (lf 129749620613176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1567303803656110108) (lf 14093533240) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3285391) (lf 864776895999770652))) (node (node (node (lf 4630683653) (lf 9298276000423524368428) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796951) (lf 891787497708158984) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117020816129425576) (lf 1098986069003108412) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359067)) (node (node (lf 12013723795) (lf 1135012667536048192) (lf 12013723795) (lf 12013723795)) (node (lf 126457193447558) (lf 15570108436) (lf 126457193447558) (lf 126457193447558)) (lf 16712114419) (lf 94565516730412)) (node (node (lf 1237135) (lf 909817291058266148) (lf 1237135) (lf 1237135)) (node (lf 48933972254741) (lf 8560235096289913225252) (lf 48933972254741) (lf 48933972254741)) (lf 114852675792889672658288700) (lf 105558753935376)) (node (node (lf 129205167038635) (lf 1062957271447494724) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810649) (lf 115461874925636) (lf 1810649) (lf 1810649)) (lf 3326229) (lf 9150359772062875484200))) (node (node (node (lf 11208417415) (lf 95663149400110) (lf 11208417415) (lf 11208417415)) (node (lf 94905178124558541550665754) (lf 6272631652368769122316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1941613) (lf 8707809066472044118084) (lf 1941613) (lf 1941613)) (lf 3260781)) (node (node (lf 1499287) (lf 74773166194696) (lf 1499287) (lf 1499287)) (node (lf 12175328513094792527882) (lf 990900775847247892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577880247) (lf 1116999922857476160)) (node (node (lf 10773348923201055662114) (lf 882810541734133802) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 135804116164759) (lf 129753513033766) (lf 135804116164759) (lf 135804116164759)) (lf 1007735) (lf 7084306414808068325404)) (node (node (lf 59926403964941) (lf 1044953867785855064) (lf 59926403964941) (lf 59926403964941)) (node (lf 1892515) (lf 120960372670546) (lf 1892515) (lf 1892515)) (lf 3326251) (lf 7896071247040891846696))) (node (node (node (lf 11476885643) (lf 7896044233139708969014) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311917) (lf 1044912086343680012) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584210991) (lf 8117540285406610391122) (lf 7584210991) (lf 7584210991)) (lf 3424633)) (node (node (lf 10537361555) (lf 9396019212) (lf 10537361555) (lf 10537361555)) (node (lf 1941725) (lf 97867541135396) (lf 1941725) (lf 1941725)) (lf 136905775456473) (lf 1135024766928781398)) (node (node (lf 8486322024707362447522) (lf 14764728412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133398278219) (lf 127554758180906) (lf 51133398278219) (lf 51133398278219)) (lf 2105473) (lf 7084333436405832597532)) (node (node (lf 25841409253391) (lf 7305649318299359805448) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443580645) (lf 1044932977064607794) (lf 16443580645) (lf 16443580645)) (lf 3473729) (lf 9298275998224501112872)))) (node (node (node (node (lf 1335431) (lf 94565516820524) (lf 1335431) (lf 1335431)) (node (lf 16308986035) (lf 129751499767816) (lf 16308986035) (lf 16308986035)) (node (lf 15503777959) (lf 990907372917112888) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 11745222791) (lf 1135009369001164858) (lf 11745222791) (lf 11745222791)) (node (lf 1614019) (lf 882796790993436692) (lf 1614019) (lf 1614019)) (lf 16846315699) (lf 138551552344080)) (node (node (lf 14765236378) (lf 118753631862804) (lf 14765236378) (lf 14765236378)) (node (lf 8929206034056095482002) (lf 7305793448880598712356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 94565516541968)) (node (node (lf 127554691580068) (lf 120952655151164) (lf 127554691580068) (lf 127554691580068)) (node (lf 16980353243) (lf 15838576696) (lf 16980353243) (lf 16980353243)) (lf 3260685) (lf 85767544750108))) (node (node (node (lf 13221568645) (lf 9297978763947629002798) (lf 13221568645) (lf 13221568645)) (node (lf 855784546461073558) (lf 8560172030501967134728) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925227) (lf 1044943972181000252) (lf 1925227) (lf 1925227)) (lf 3244381)) (node (node (lf 14161436819) (lf 136347495596110) (lf 14161436819) (lf 14161436819)) (node (lf 4765294601) (lf 115454224302100) (lf 4765294601) (lf 4765294601)) (lf 16712114405) (lf 981891933365026870)) (node (node (lf 4362346525) (lf 1044940127917113380) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045589) (lf 8560280132286187012132) (lf 64327672045589) (lf 64327672045589)) (lf 141304224719069) (lf 1116998268757737488)) (node (node (lf 129205167022219) (lf 1044943972181205062) (lf 129205167022219) (lf 129205167022219)) (node (lf 942181) (lf 129755526299716) (lf 942181) (lf 942181)) (lf 3408159) (lf 9297942731852075089960))) (node (node (node (lf 2751602697) (lf 1116988373153202222) (lf 2751602697) (lf 2751602697)) (node (lf 855786745484361882) (lf 9002749775282748817420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980484331) (lf 8560280149878373056580) (lf 16980484331) (lf 16980484331)) (lf 3375473)) (node (node (lf 14429905047) (lf 74773166489608) (lf 14429905047) (lf 14429905047)) (node (lf 14698504331) (lf 1062964968028782612) (lf 14698504331) (lf 14698504331)) (lf 2039929) (lf 119859854393422)) (node (node (lf 11611218085) (lf 12819251250) (lf 11611218085) (lf 11611218085)) (node (lf 1108004270018969750) (lf 91263492096038) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 115457138689183988937637950) (lf 9297915703657241051164)) (node (node (lf 59927477723149) (lf 1062977062656868447) (lf 59927477723149) (lf 59927477723149)) (node (lf 1876069) (lf 120960775323736) (lf 1876069) (lf 1876069)) (lf 3309875) (lf 92364614516776))) (node (node (node (lf 1155085) (lf 864791191529979958) (lf 1155085) (lf 1155085)) (node (lf 516155) (lf 8560172032700990390284) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 9003002015344788996178) (lf 16040943791) (lf 16040943791)) (lf 3539321)) (node (node (lf 12550627475) (lf 909804096918732812) (lf 12550627475) (lf 12550627475)) (node (lf 15906414733) (lf 108862657576996) (lf 15906414733) (lf 15906414733)) (lf 141303956185305) (lf 138551552344176)) (node (node (lf 1384489) (lf 16376127604) (lf 1384489) (lf 1384489)) (node (lf 120410684874907) (lf 11945869362) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801) (lf 9150368772665060474908)) (node (node (lf 96218744414351) (lf 8560027915313891016712) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906676901) (lf 8117513246216660074546) (lf 15906676901) (lf 15906676901)) (lf 3178821) (lf 6863008545114027376684)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116987273641623596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443138213) (lf 7969795155348894924808) (lf 16443138213) (lf 16443138213)) (node (lf 8121032805) (lf 1044956066809086008) (lf 8121032805) (lf 8121032805)) (lf 3162451)) (node (node (lf 1224988445433233416) (lf 963875879145603136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1613893) (lf 11408850964) (lf 1613893) (lf 1613893)) (lf 68727597867109) (lf 107212853379100)) (node (node (lf 270351) (lf 860280998322323492) (lf 270351) (lf 270351)) (node (lf 64327672045651) (lf 8707745998485074772004) (lf 64327672045651) (lf 64327672045651)) (lf 16846119099) (lf 95665028186128)) (node (node (lf 1400875) (lf 945863680263340100) (lf 1400875) (lf 1400875)) (node (lf 139103053766813) (lf 14093533244) (lf 139103053766813) (lf 139103053766813)) (lf 3440913) (lf 1116978477548830748))) (node (node (node (lf 2617319431) (lf 9297996778346138517550) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 9002956938666584981512) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040960235) (lf 1098993765584617532) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 1243039678521843730) (lf 117655261069396) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 7047159877) (lf 134148203675668) (lf 7047159877) (lf 7047159877)) (lf 8121147479) (lf 963877535123947578)) (node (node (lf 352291) (lf 12819152934) (lf 352291) (lf 352291)) (node (lf 48934106587159) (lf 9003074047650059616292) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609606975724) (lf 117653516222480)) (node (node (lf 8633913990596238000266) (lf 990902975072010314) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1892581) (lf 118760544075846) (lf 1892581) (lf 1892581)) (lf 3195173) (lf 7896026211044618059816))) (node (node (node (lf 2885787659) (lf 1116988373153251374) (lf 2885787659) (lf 2885787659)) (node (lf 9224227823600260169882) (lf 9395732492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104127590573) (lf 9003074065242245660740) (lf 139104127590573) (lf 139104127590573)) (lf 3506545)) (node (node (lf 1769622) (lf 990866691188293640) (lf 1769622) (lf 1769622)) (node (lf 1941707) (lf 1044956066809085972) (lf 1941707) (lf 1941707)) (lf 66527500640313) (lf 117660831105108)) (node (node (lf 1368103) (lf 13154115652) (lf 1368103) (lf 1368103)) (node (lf 66526426882133) (lf 8560172046994641551398) (lf 66526426882133) (lf 66526426882133)) (lf 2105535) (lf 774704903452196892)) (node (node (lf 130303739076749) (lf 9126969352) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047258149) (lf 127558113624156) (lf 7047258149) (lf 7047258149)) (lf 3522871) (lf 92366493614120))) (node (node (node (lf 9887652997285959254020) (lf 100063075008566) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564859) (lf 8560262104693537964044) (lf 1564859) (lf 1564859)) (node (lf 1657395039200723048) (lf 8707854113463434182744) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3416479)) (node (node (lf 14698373275) (lf 105014366601236) (lf 14698373275) (lf 14698373275)) (node (lf 12322920488879339913230) (lf 120957285662756) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1121531563521933528) (lf 864776894657298448)) (node (node (lf 31338833174537) (lf 107764957872184) (lf 31338833174537) (lf 31338833174537)) (node (lf 1126020867820175514) (lf 120958225186866) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105597) (lf 819740899725983772)) (node (node (lf 1071961176664260774) (lf 8117315064743311228936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449944167) (lf 8560280139982768406578) (lf 7449944167) (lf 7449944167)) (lf 3342661) (lf 9150404810258172526636))))))
set_option maxRecDepth 524288 in
private def p18582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a65ec3e503aa32d42a6ccbd08a9120607f851f06fd11ee240854d08f5346609b8d178af60a2268ac5a30be10bf604882fc9a27196c23f4d118a260dfa67dc46d054e0bfa679c5f30cc133b615382c699d7011402e4ce381d61424181837099af16940514cc98c32167265dc47503e932e605185a508fd32b62c785fa992f14241b8468d83062c02022c043008a04ca345c0a108fa16962d286608d130244051468795ea0f9c582468586462a920fdca1707c6282a0d1c28303f504fe09f81a28cff0a04676467d8506338a33cc14519f519c61f08cb88cd30f8465d40ed875203b232ec1d319e518fe13d8cea8c7b09d46644633851e335a2fac02d19590c26019805c84130504104414d82760532145c275051507ce13d81f2834b04fc0d242d385260b4a167c139192d08d613c823483eb09ec0fa41f184f607c2154c293059d054e09d8152829f04ec0a7415582760552106c14104190a1e13a828685430a3c1504295852a0c22148c29105510c1614a8304860f0a5418342fd875a0bf22f9c5f50be517962fa85e48bbf17d42ef45a58bea1692093c63f024d16c631f85b08c3b18fc30e45e78c7e18ca2d1c63f0b45171e2f385c68b37179c2cd45d98bce1762004c63d0011166631e85988cb7197432d46298ce218a2306c6710c19199633f867c8c6319fc31845e38cfe178a321c6850c85164634285908c5f1a1431746258d0a189230cc6850c31176e34285da8cab195433246398caa18e22f0c6550bc118de33486368c2719a430945958cd216522c4c6790b11187e33c861e8aaf1a342ab46838d0e155a323c68b0aad191634485568c871a0c2ab43bd8c8a0ef22ddc643077916e632383bc824f16ec09345b58b72049a2c8c5b5024d00262c880088b131624004424f84ee093a128c27704a10dc61d4837086870eac1a1434587560d1217dc3ad05f50bfe1d682fe859b0a4c16642d185260b42165c29305950c2e14a830a999f09fc66742a3852e0a8a67bc14519ed33c613f8cf099b310f466c4cb1851e32c265ac3e51969192e024864a83ff0a0c0ff4205850608120dcc147037106f60a381bc8377051c0dd42d985360b6211cc281047108f6140823c861f0a74187425f84fe097a12cc27f04b1095e13f825682e705140b94175828a05d20dfc147037d0c5e14e831686230a74188416d828a05b211bc281046d08ee140823a843b052410e41c1828e0702158c29905610abe14c82ae85570a6415542ad85320ab218ac29d0629342e14c8d0a9a030fdc6804ce7828e339a659c2811965343e02581708b6f16dc09345ad8c7a16b4060462b8c7e18aa2eec6710bb92a762fe8666952f2a5c54e4d0d99a6199a0fdc56d03f604ca685c053082e0ac2684c097012a007a5aec2810996033c11d4a99955a2e8c0828a6686270a741894a97952e2a6419c8b5c952f0c9c1918a969a0f03a40864d05864e312a681c339064e31322d9c5f50b6503b6076850d06060dc2667c51504b10a8e01b82a2987f0a0406782368cdf19c43374c2f9142229c18188aa97ab10342174b6387fa333a5b0cae118b20c9463b431389320c4a3c5c8070f261e2c1308766953b2a745b1832516c12b065608c3f064a30ba446cbb915660c945ea4313816e0c4a403c88d1022098c4034d018072077c0ae425b84fe096a2e7c12901b5068e21d805f077a068c32385e70b9d33fe06d8cfd8252045a67dccf519ed33e607d825c99ef011c0b94cf5882a10442b6420b8282082a446c26704da2232449c79b1126098c4514cf383ae294261dc325187533c628a825a951f2cb4545831d151d2cb619a8325165933be14e831299db033c11e46498532102c157416f828a10340b745d18c921742675c08f03e9097613f825c99d309fc28a825c823303cc08c4ce7889601cc0df42038506080a672ca5914be07345354ce383fe338623c847707a9337e2b085590a013376068835499b700ac66b4cd9827e018c0d24cd787c60a822fec63d0bf9335609480e099a718f42d64cd18bfe16be2f385ae999f00f40ae4ccd8b0e0a32665c46f04f6023c0f94cc98aea0a1a311c3e10c45317e66483e907ca317a664cb1f07c22c82119c2790465331e1f9815c998b00e40ae4cc38d0a1742660c0d101c132fe288850f07a905760a1815c82e305140b8464188de11fa281c3bd0c82115227fc5030ab613fa65ec64d0b8132ee29384548c970f141df82ae8c83192c33c86409973149c19b84a8996b04ec0148cb48c9b19a43264cb78a5212a265ac1d502a932ce26a80d70475183e30786790bed32c61f3802f06720a82657c3270156030a656c3e902a932ae2e185ab8caa16aa2c9c60f0cf2164a654c4eb09e215b2653c0690115329621684ef09ee15b22e9c43908a9151e2e986790cc5080614182008a8b15142ac8546993f033c06d45c9993e1722651c55708fe1a0c324c6850cad180633c860e8b17162c30046238a5211522c7c58f0c4516362c686488c0716343014ca188aa183c64fc6790c9532762b9847e83fb0a0c0fe4c9b852e0a8a2e5c6690b95168632e85a081ab0354069801e99330334065801e851b09f41464c97811e028a144c2750511325652c81d516e1324e5288b031923073c5764c8f83aa29b20a8c13b02a1013e025804f026532360eb81cd14b1322e0e681d315d9) (ReplayFast.packedGroup 6 0x184c2fd82d1000218ca2cbc07f0b2e16ac06245c1839e170218bc3d1062d26c6039844b05b1030601780c0935b004c04549a9806236e24d2cd0d0951268611d823d042605ac1ea499d9a2617ba4c8c049055925fe28f80ff04b902c60588cee929f07542fa493f87760c2a49dc105195d0aa60308439055124de65b81050cce334c65749318ac2156c25c853e925b13546bd492980c210e465082a8924b17142fe891f80620fac150490d8af20a1c2dc84e291ff35042c885e88a9b15340a948f3826e354a473c3eb006205522ecc3eb00621762334c2950441091e11682468bb319a40aa45b98be619da106c20d0bb216e2404c57909c619dc2f9828a900f15e4145465184e22022326c0c30b5617ec150458987820f5e1e884ba852b0f5c14a8920867737043288454852b162419d82951b622574482896912b632dc6e086668b13087c4bb433b843e25dc4ae833b12e50ee60ec8da086770a544768db10675030606085ab0bf632c219dc95912b6077c680849b04fe157c2b4827d120a25a40178339090602ac6d6819309f625c426d8807094e34340614295852a0f9c4ae429587ae36c413f828111e625dc247821d043e029c49888ff064a00bc1ee83e3076e0ee40b7813d04fe0a04247821d002a087c49b88e71276193448f80c10b4e187c14a833b05ce24b403185890082366c49448f3924a087c4d843d79b6205bc0a5893f07ae26a41f583e907ca23cc4ce89b1135a123c326897f132224344a78179005a272c0e28d910b8a334c0608321063626944d0853b09ea12ea49fc90512b225746d8893f064a25a249fc16f006224fa4e5c0a7139537062fe8cb09b7319a40a84d7587da10b265bc327090632da49fc1790cd2054a474c4db094d19a66dc85c48c9b09fc14184430ad5170621d8668889b01841b782d082df3714176844d02de373c49f81770312375a226c16f089a37646e783df02a216f42e285c10c02166432688e9089a37146ec8dcf02de0f7c47682db05d225944b685d3087235d2474c97305d63712226cdc5053e373c49f8dc1089a23a26e0c93f038637046e781c71295375e6ca88d29b8b25740b7893f1b8a258615a896091d324fc0e18dc11b9e23a40e48dd6889b0bdc171844d1bad37666e78029006223b4176895c82df05bc4b84dcf82de24844b8893f1b9e37144b082bd11a5375e49f81c31b8225744b9894b05ee071c4764dd5891a33ba0b7c281127e0a0c0b781911b59374e0c880e09ba313d421649cb815609fc1408db1043a123c4e54dc184fe0a0414181bb1b8206e26d5c1db1b55373e0c68d94935326a41ef83dd124926a64d483eb126d373611f88809b970fd429d84ba8ad701a40e0444d8aca09fc2b582810506070c6e583c9089a05d400981b89b9709fc14181c3039206ec4a54dc9879205d26e3c44b00e60702338cd990ce1371614082831b87105c02981749b830f2400981749aeb01846ba807e9b7f01846db4dbd80920ac26ddc06100fd36e62fe82a09b6f17142cc807e9b6b123425d4db3805a03026d8c27f050236be05b8499043936b609880da9b4309fc1418da0807b00f41fe8c9a9b5709fc1418d3e8b5b121405485ad048236a22ebc485015236ac2d6c20b0b5a175a6d5c2431b53030468684a69b4f194c03f4da580be01fa6d1c3f11935368603481b89b3f00b40608cab02a536761a38d9b88160ac26ccc6550b850a8e1fc82a29b2f0fc41514d9585020a0c023816c88fb11bc23e464384ee142c3214d938af6349e09c8d26892f051c0a281fe8927125c24941a9803e34240d44d91805a05320d5c201040606ac0b483d49b1f03441d9855b06ad363625f836109c10df607f851f06f9362e2c184fc9b13160c1d94d159a2a0a2a127c0e90a16093a6c3c3a10afe118c2a142358986032411a4d8597860adc5da4d83830a2c026bfcd7f172d36062c2828c9aff2c0c0c38be49887281c5ca818915e1035606a801f042208ea619cc9901b530a66198c29056a310a6bec4210fdd35ee06b83589af312fc27140b1816a02c40994d77942e0adc5e24d7587120b426b9c27f01e604ca6b8caf314be071c5b54d6181923582128c2510bc7178c2f54d6f80d210d622181bc874b055c0f54119874a0462219c433077e10d26b6c033011535ae06982369ad3035c1ab4d6781a20d5a6b2cd0904050dee14e829b06f5358e07981169ac3130c11942d785ae03f41bf4d5f81c6016c69dcc9901bd1a2e03e868a8c3734ec30d4d5d81b6356e02a80a29993332405141a9835208026acc0eb06e117360b28203025e08f201fc59b0bfd00260d2803f001217326abc51d035e09726aac0cf01bd08660d682189aa70a2408785b10be1086610c801e9aa303bc078801e9a9f108c02b8cb89a9b156c2b085428ca7166c3294d4b8afe14542a14493892615b26a4c47503e5351e015807e9a8b147412e4d438a260e5c2a14d4184e215d414445818b020a3269fc443037534f61fc8c9a9a7718a41a24d3986ce3302692c57b1a4934de0fe820308ee06fa69ac12f01b534ce04982fe8703147c1c04d31854e34be26180c9068934b6067823a85fb11b417e4d2b81220bfc15e847e9a53023c693c2891a2a028210dc51901ee086c12f4d259a3233cc23e4d238b661a02690c40d02e1347e68a82889a3b03d41bf4d1b80ae)) (q (ReplayFast.packedGroup 6 0xce454546859d1e1a144464e9f87ee057274ece9d15660ccc5524e9d866e0cd45dc4e9b97be2f0415a8bb28f7b09043de4e9986c60d8445f4e859d0a1f420c1ca07172a060c5a147a78f521ebc12087a69d2f324c0e48c949d2b2e545c482c3140d31ae16182b718d53a4e2128423118931de18d832b18ed3a46402880e9007202c3af82631005316e5288a87020e2bfa60dc3330bb12afe55a8abf06462ada515c24504861fe2500c18513f527f64fe818702f228024fec9fd1455303e1f183dd167528ce1ef83e507d6316a208c41102e127f60be89fc8d0f1a1c1f483eb177127a64f48339064a306a4f4cc0f064e301a4f2ca3313c2279419189e8946728cc19c8325147d28ce51c832714653a361928b3097bb2f7419c8aaa86632ee45d8833115491a363468a151d1a27aa346cd830d1a2b926c1c18902f62d32621cc431b0628540c389ea9d1f22341938339175d3a360c4817d13f53a2e24184a89d132c64544832716413a1e1f684309d0b1f1413187529d072ed42ec8b009d03361450a8a0d056a282a6c2cd85057a0b0c5d54e7184c639c2707ce0f0fd539fe1b28312977f28445d882b7177d39f62fe863283f307e47294e7b9932038273cc0db044e052464c4e4b8932392a73bc02d13c139d61f281529ce70f8c62f4e6b97122e2c15b8a069aef35dc5db4bc39cd639cc5e182b3176939ce15c82bf17552dae5b58e72991728541608bb496e32c045b781c917c92dae6458b71038a2c0a0e7cb6b039e2e9a646c1cb191a2dc2739cb6b174e0724579499d8af6267468c4e7181d223ca737c14302b2007a2dcc5790b720a2a402c8050eca09843c44e6d884211fa569cad306462b1a735cbd9177e0ad45d84e698af60a2a342c6851551399e5c88bd909b62f72732c4b509f533ce6798d16900b09b41318804934339044d04d1d8a1203ac1c4837080eb04a40978075193116e62dc84e499130e6468e4c85990a0ebc6444e6388be0f52730c2f10a85397e0ce819700b205d2725c0b7062938361078e4b04b5101626082411c19010602084049cbb15dc4504e5b8af20a1a706c5791c19221625f84c11109396620782aa9ca322bc3c8826b111531a60ab819c915322a41b08e5098b3316464382b518d1395e2108a4718ce0adc62b4e5580ce01940994e218076022a1a2c4bf054e38841a24e53888a06f2728c35d114522a64548363113d03c667f811700b6016407780f1003e393e0a18149044139361078cf11c9704a411d4e49888a06ea69bc013012e34da723c039194d37d610b8df48c7b101c2184017802e0aba271c13704e218f42dc84e29c8b10fc2324e43841e096a720c145029208e271fc6430a1609ac33dc67b0a5d1a0e1d58ce30a1218c43414e3d880e10b26fcc42109c92b5e10b825a89c715c425084e295972b5c18c8aca9b1712bc6c5421382ca084a281c4211bf1128e25185028427084c11c4351853a0a641a84e3b82920a7424c83d49c73187467d44f98aba159c068836909f212341aa4df9848237e271bc39506f120961098d2c903320641b0835d103d206640c83631049380e59382b71639152e04882fe89d3108470144e589d2152c2724e3581ea0c52719c2650a1638c6250852e9c5f0e6c1bf4e2d80d606f2715c09305ff032417f4d238a1203ac2978d2302190bfe15384c305fd0e7e1cf8d1c9c53006c00a80989c0f03241a1461b9c0e34da17fc61b05fd389e0b281969c4b083c6784e2386fe0de407c8cee9c43049417f4e1f85860af458b4e1d878e0f146194405880a0a4270dc0ff01ee0c5206bc0d7047938661b285009c2f00c40a94e15826e09c431e4e1386721762708c8c51142090443f4e0f8fa209043e0453d873614f2703c0951c0d38361438e0b8b72139a51dca3b14920ad451c4dfb9592376457149ad801626b211ac5ed0bba08d2676c3671acd27e66fd89f88c170a9c67683450c4a182a704c02113d9381e03481fc9c0b0a9c1a24e03884a1eb2700c01b011537fe0b2823c9bfb059433f4dfb856e2ca26fcc4c109cd37de02486489beb03cc12d4d139a261eb26f9c049055d36563ea82730e9d344e21087ae841702a410547b18f621d1c13887a88353125c0d441ab99c206aa09fc1cf027d23a61ed88e880bf017c689493787c224da694c1391a5119e66ca86789bbf101c6ef494f805a054a09dc13b129d24ee013893a9be300ac1504def87c6174a671c38719c537b60c88dea9b1f09b468c4d8786ce363a127c26b049d350628a8d8699b704dc6a0428f851e336a2fac13b0be9331e01a8cc69adf07746b74d7b87ba00c46bd4d6989aa35a26f5c3ef09ea2f526f4c407081215b2123c179048d379e26082329bcb06541f9819a9bc7069c4bf4cc78326331a1e6c3cd078a10b26f0c0510559377e21f83ed07a90e761ce83149bbb103c1574ddb809a04ca6c1c18b1b053766199833915bd34ae23680910be217bc2d1861d0cb634ac0514dd7812211b417f4dcf8b0e0eca6e2c48f0975370603481be841712141054db98156367a49fc18d00b911361b7893f089936ce6558db29b4b171466980ba894f0c9c2534d999b32054a6bdc18702a5354e03481bc9a27072c085807e996f110c0df4ca18886119201fc1cf1b4a00fc319464589c219bc32249cb8c5216d2310c60f0c65000621c86210b1e) (ReplayFast.packedGroup 6 0x27c08f80a49cf315dc2f685ef0cde196c73c84e69db704a412d4d938122364a08cc5150afe04641798542999304e40488cc91bad09461318d1901d2094256bc51915ad3b661d38544968705e40bd8a06940328045a14ed7896a13fa55fc4cb0a0127a64f48abe829f0f7c0a74ea38ace3a8c11e4c7388da0bfa60ac42908560f5255ccc09182a0c9455c4c5387920f042164c4f842208da56ecd51022501fe013810500fd2b2e5658add18a60c946394acb95960cbc18d8c4e9c5711d47154ed59cc614fa760c4b51d813b4e11f816182c22d0a3eac7d51496042452f4e8b83b63a7a6ccc3e91b323a2a185c48306153b461c280ec9ab30e1c6ac46278c62189a23cc28308f215b207ec40b055503e607e80f89d9f118c0f54993932e264c19a890a9d9b087c12d4ecb8482138a764c0ff0a3e096a763c6810be60a22762c40b1b793b0e1f784ba81f303e400f4ec18afa13f21c0c0ff0701146e1cd83788a2f145c28d83d491670eb41d488b29d7f029c6cf4ebd8072022a75dc60f05a53ae67568eb7820e185421ec639071d00ee01d8c9a85a70eb41d48063087a0b4a701c2cb1c063ac2756c3ad07523ab275ac33900053ac61d48eb0860b0ea41d5848306093ace034801e995b0ea41d58323090632b43194eb18a4e0e32656ccad06090b2e1d683a908720b2a757c187129d3ab603082cc9d57041c1c74ea987520eac05583069c3f0b34701c6010c69368e0ed84349a370dd418a8311099a359a168c43905a129fe1b48da2927f00d4023893e941b0a04265856c80a7014c5064a79809e05d253aca7514f20ad453f49ef93de387c7014a0d882e0aba4f7c9f713da0ad44f74095812a07fa24ac2b31419122e24a84910ad9025604a81be8913122c244856c997704e413782888d1704d434546418272346a049c0931975169626384c507a90b3e2bd82cf0b4a1902731c4591cc5345609c8d14997304e4048857b08da32e268acd1501453a9e2658dfc9d4b138473cc55308fd368e2648356991700ec6d14a11991628445ec82c31761322e64582c5057e282a64ac36701a2037a40dc81b192a061c0c08ae49cdf104c2b64e6d9bd210b2648cc910865397620681949cb30adc5dc4e0586c20d126d2cd0b1cb2080a6c2c58306d60eca69dc497003e34240238202802f005c1d1811a9a3f04e41444c7b827215ec69582888ba311bc0fa85d119f131b66368c8706de31ea67cc5771cd90d162368577084211fc32c865f0c520d120a9c02d1b4a054a626c1390b712ef662b83211899005e1768016868b18741a246c98272347c04d43d787ea0f5c23240ef891a0c3a021ce390cbd005e00b836700860e8c077811680871b2424d8ccd002e0d9c1b5835b0086227c45188a1097e10842bb84e10ce6196c23f86ab88da2262021c04307461aac37180f08d571b2424d8bbd0af60224021807707461aaa648c1951913103421646ab8d56015467f4bd1879610b25dec01706ce0dac1ad87410e861cfc2bb8421097e1384339865b08fe11b439d46c987462aa41d18077010a02040448043002e33341b58bbd17a21b24355869301e11b2602183a3199a1b2407846ab827202942d085ef051203c408b86ab01e6098435e4bd180aa036c06580cd17a20a641e68d8497a339bc73c4bbd977a15ec2bc88c4977b397455488a294b72b8c62e40178086020404283a30766160c1768bbd0532005c69d433194b62f741984017879e005a5dec55d0102021407180df00b204bc06580cf177a32647378147079e05141e38205085a397a5dec3cd17852eee1ae86e4975b12fc1b08e0481bb347c05240438746010c1d9858305da10cc0428bc3009a33046f080dc95533a745d98be306722ab2077c0f501de0c443f4cbcf0fd22aa45b8c335175d25861df83c908c9206e5ca8c9115e11596236854a809b012402e404386d610cc1b38089010202141d182f305da0b841d880431d02378468582ab055a0efc1e483cb002a01346628cef1ae61a340df85650c36206c3f48bb30586284a40dca0f05862eba3f4c31d06422a9230dc7e108421f7a2b2cbd1176a2f7c5b8831d0f55010e1b5843306ce01744c8804701b20a3400a804317163a6c6b9861b037215941888cf90fd22f445f28bc916de0dbc0e68e9710351fa63f48961056a2ebc1b78bac92c32eec1b78bbc919b25744b089708acb03d4644856519d51fa63f488ab119a09143f347e98842108c3f44e9797a22ed41928aae9c17382c1454bcf97662f3c1928aac9b73118c2a240c5874e022408d40bf87d60c946dc4003818a000c05f4e73881610c2203c4071ba11d36132874c8fab041c0858aa28f871d3c3ea826b0f851e8613287a099f32e6c5d282b5173924de0138936835b06b467c4c0f87d6303a6fac44f1ce5084e26782129a6711d46994825899e20921cfc5191be90836289839e81af135406b4141828208325c5cb9517162e2264acb4d02f22c025c5c2b51715324e29d8228992305f45a144dd9cce137426f8be6956700d474f41c799263a5c64a81c714d5296e198832d865a0cbc5594a538dd61bc418186e2949f294c0eb81cd03a6293a529cc9114a6072452d4c9183aa3242751c04708213a86150838d0bf318dc2fc4e8f80e20ddc0804e8d8efe05843b94ae398f60c945714a939d1e3a345494e8f8646))) (q (q (ReplayFast.packedGroup 6 0x4614d810f0ade0074008833f054e1b7c28686bf1a820e84356869502320f3437586a1011610841c3807d15010cfe14e8299067a31841d78c630536146c2b78017079a319421086e30de20e1c352429b821e15bc14c829b053a0d641b8833f0d820e0437a83530dde0c0c37b83cd08420a9c632433f86b2043c1bc838b0aae0cfc1bc83590716005c351433f8ade0cf41e983c509760d642508385067e127c640433f8ade0cf41e983c509760d642508385067e0bbc642433f86f20d641c28523071615bc250857106e20eb41e983c50976043c19e83cd0aae0cfc378846d08422764322455785360a741c086910d31143614d829d1c2d0de61bc849f86b215bc25083af07a60f1425d829705320f3462c438983022a5a1bdc20f1a590de619e801886870c0c090c3430242325a1b8c35907a60f1425d810f0ade0cf414d829d0db20f3436e86bb084212841c08c830dae0ebc63643598da615bc3738571053a0a6c08786bd07021b8428486a7053a0a6c08786bd07021b841d486b50ade1bb437143418bee32c2094c5610a81043e00b810f07a60f1436d84bb0d3e04a42b784a1052e0a74446424f8d6e189c76841298db6043c00b86a8821f15bc36d810f049e04a42bb86f6849f0a6c14e85050a1a38dc37a41298db6043c36e86db021e1bdc36d810f0d2e0eb42b786db021e0d0413b846d0c8e1874048835319f61bba087c2770ade0a6414d829d0a1615c4087838307120e2c37086b50d261b8c1bd8379025215843698eef1de20d641d686471c721b7a087c10f026e0d42087c6cb0dca1b4c35a856f06a2043c23686e50dc5043e13585710a1603a413b85571c7e16cc2f985e5093e043c1b88e150b5a093a374c3af05f11b961e983c50db612ec2b7829704d6128414e8ac08db7146c13b856f0db60ea428686e50dd21ad437185770ddb11b42108ca28dd31b6c37483a106a60e1c1e68acf0ade0a5c14e8c4b18ae108452946e98dca15bc1d083cd06a6005c34f86a50d42108415386c28dcb1b9434ec0170d391b9636d856f052e1b4c1c383a10db20f342108acf18ad1b5618186d48d6b15bc14c829d0d691b6e2b786f10dc20e841e686d708421b0c15383530dd10e9623183a48d6f0c0c70346b5897e130435a433f85320a7425f84c1067d1a9e13a83508c630bc4089456f8dca0f4c1e283cd0c6212ec37c856f0de61a44353838b072a2b1a318c51b0de615be36d86e5067a0a6414e83530dda0a9c1818c61075e318c1c380170d4d156615a8aa486830a6414e84bf06810e8e107822086e309ac683434189820dc219fc6e9125a1ada19ecedb06b60cf46c4833f0dbe005c350833d06b60f4c1e2829b053a0ecc1a88d850ade15642bf81370dda0de437784bb0dd209c41c584a118ee348a19fc36117750cf61a0863107460e0c1d083950dce1b8428480eb1de60d4419f86930dc61b4c13a81370af60cf21a0c341074518c61ae83a386b6353c1d186310d4134562ba8d149de709c41a84d33854e34ca618c57b08fd0cf6048846d067918c637583a10dde1a5436a8573026a34ac66d83508b6f04a406f434187460d7434f433f85320a7419f834118610cf61d481270b6e191c318833c9db70d6c6a74e178d7e0e04374410d826e03ac086452f8a1215d42974d4f85320a7434d45e38bc6093a479c07d11e5311e1f58e168da32c8c58d45ad804e16b200cc6d100312f3610f8b7c8da32f343688193188d2f366a7829d15fa2f3400c8177017e2aaa00cc6d10032004402e4b2396460ad459a424789ae091a4d4c3eb1351353e14b8bb0988f0a5c14c8bc28473083c11c82370ac23b6a368c29705322efa35cc15703290dc635c892d0ddd0cf619e837086a703441a946cf872a3612366c09108da353a365c299053a0eac1d686d506ce1a6a1a9c299053a0d9c1a946c3852e0a6414e8c67188e0c746324351999a0d4234dc0d106a5088e10782228d230e6477943518d220d4402a86c30d9a11b4048829705320a7434d86d10ae63a0420d83cd08fe3b8c32f8e390d951a6e14c857f07420ecc6c38d8506b61b2c1a286ce86a31a4436686c308da024434d80a30b3a168c30c865f19f633e436586cf09920d941a8469b826a005c34d451b85360a74289851a958f0a5c14c8c59052e0a745678c4b064e2b1a567c299053a3bd415a8c63064a2b3a77acc75064a2b7a779c0f506f53bc623686d29ddf024436946b58d6a24b436f467b8a12338c2b884a10c5e19ea776c0d106d2037a775cddd04053ba625b84fe9ca3122c18a44d5882613546de4c0f86d6160c280443f887e11042b6489788c2116c1ea47a1834e07823c4ce510f421e2413888968f43098c3d04b2b96362cac1928a8c963f123418a4a338ace157428044b39466303c58f83d9163912b625684b307a916162c28abe9dcf104c26482b09d67051c024829900663aca1aac4c906a93b962218ee49b8b37141104d5383b2354a772ccb7037601ac1014ee381a213241b483549dc3110c0ee8dc0991b3234672465d8cba2c0c0e88a6a9967087c6594edf87f6057268cc3cb078610b25aec82516ba088411283fb09753366265867e81bb04e4136807d01b917261318d1888ab073422a85c919b13b7619285d887730ee43344da981120e92249c4930439047e1fb819c814b120c0558da8813f) (ReplayFast.packedGroup 6 0xefc1e584ba80430084052478d8ace19fa3c2c449037509a6447878d0f0a09a43ca4c2d889215b24f9cb35031627ca612c2c3142d308e5d28a0905862e6a5b4cb69172e07345c34c1794ba2e5c0eb8b86839f32340e78ce48f1b0984137878c911f09b41398267111d30564ae88d3058625c25f6c94b039a25ca5e8ca6903962dba5ddca6903ae2f925bac9eb15ee0adc57a4b5b96022bdc15a8af495db252c0e289208baf35c42eb81d103962bb25a1cb8714ba0744578465d8cba2bcc52f81d5174d15665578559154d2cfe0178a8696730bbc6c24b3386fe34b2593ccc71b5929e62e78c9f14f12c8e1f6846496370fcc6624b1787ce0fac6fa8b3e94f3103453c451d8a3214743614465887e1192572c4c702e92b8622e845706fd2b7602882b082db013c0b64ad989823b2a0a9c3df02a52b4e1bf856c84bf083c12f4ad1809605ca312c0130c492b3e67a8172959b0cd419c8b74958f0cd419c8b3895870cd418f4a77863e0ce45b04a73888214641ea4625801618924f3c9e316451b863708a73057229da370c2bf0dc1278e4f18b1705722c724f1c2bf05662c9a393c72f0e86090439349e18a3a0f52207cce705f10abe20782ae899f133c56489e7056e2b42267c4cf05860ad44f144cf93c20af4561437f89a6133c1ea40f981f20dfa562c9f3166a0b0c58d41ff9dca07fa546c44307a928be58d8a8d066a2cca4e5cd530782331223bc4770d4e0e7c0df409980d60262445c79104ce222a4d2c9a5185a0ae461249a585660afc61b45a5934a030a2cbc5a509f50cfe19f8597184918b6316856105311af61fb8ca08c5b12d42be853e8c4b005435e45df8256045a088c111026516ee2dd826f04da1e722ddc8a504e61e3a2d3cd9504da09bc3ab4597986e0b0c517458f81b204ca239c5270a5a2ea2238c46d1339115613f82151caa007a226c6a101bd111e6d98d90883f0a8c114414d9b6e05321f4cb93020e29721dec3e9129d0b6622382d886df10ec22a429380c2041c0138596827b05bc09e897312ca25b44bb829312d10c2e6c2843285ff02ac0838027089a169c061429387c210e4149836f090616ec1de86130b1e0c2a125cbed01522aea119c0fb01ee007a0a0c46f19f102b625f857905fe272c6988241019211cc238862d0c4a177c2f9866b0466396c6bc84e7090a02b4125841f02812a661b585830996033c66c8dd30a012a5e4bf8e4a95030d341b983750ada01446ee4a7f8afe0e841d949cb875a09e41b080c9139634c24fec38b13f929ee348820494b3009c0838cae94a7035c1894a3189920da427e431f94620c7c56c833315890c7e18e831f159928c65698ae0945b01bc0994a0197a212ea4fec5711c6127662d284fc934318e41c640c186720302498c04703223482474cd550439151e1e583c30861082e242822d0416151c474492d803606fa226c6010c3e1132492c023030a366247fc40d08610c5e18b82d886170b44003830a912f171c623488d8842108c3aa46f987ba00bc15046f7924a311a37ac2451b991bce009805c8a1f0c54246850f0a811bc613f857f0a2a103a377c0911a91084e7138165042605640ad80d30ddb1a9c36546eb88ae11742d246e7896e12bc1ea46e592fe087229ec5130a791b8e26484fc8dc30acc53d405180a2376a28fc0ff0a3e390a12dc0ff0a3e0df4189825a8dbf01f469346bb8d760452225c073089606f236ec5cf02251b6e36981af12620f5212fc25f026607dc68746d99c3633c236bc5670aba13ea28dccd719f1103e2078e6e895b146c14e4011802212b236ac011112d1b4e0088e628d9700446b246c380223052360c0111da9145e008851681f3004407c46bf80222b7235ec0111a751aee0088d508b4b00442d246b7802239ea03ac01100e91ad600889a08433004410c46ad802230ca078c01101e11aa60088dde835300440d441ab802206aa06ac01101a91a9e0088ce08d4b00446af467d802219f2351c011197d1a860088c98803f004400f43d580220f5234fc4211b190f1e2ba83c68d3b11bc618464181221902203c3ef080d1a666c189fc8d2f144c717469587be3aba349c1391cd1034e0698c4e8d2300447278d088a0715e428146318aea38ca313c48d016113162628d8a852f0a5c5728af102fe27aa2f2cb9f063a2e6a2ebca59038a29422d9c57f1a8516b60688a7e8adf15d465d455796b6308c0be8b148a4715ec09c8d2b19b503b61c380ec878f099468f419582860f1c0a283cf032a10c228dc62701d9093e261824e8a1b144c2a044d58292051461f449f8292051c66743d3881a064467b43cd868e342a1e2c02f07ce175a1c0c4ed09e615b21bccd0b09aa19fa1b8c335064a305a1acc3eb07ba2c021a9c4c708310d463ea8a98868b04bc06f433f867e28b415e8c2c867f0adc15a8a30867b0dac6aa429d89861ada079c4cb053100660798631022d0046008833d06d6006214dc3a11b0904662378118853315f473241a180fa068452c42979686280208cc15f03e9043e13a80eb11fd0076177854080230d4c008801d0536146c2b7829d07421b4c34e86d70db20f341c3842118e90076008829b0a361b4c36a86d680230a6c28d856f067a00441d08a53079a005c00e83450dbd00762b78421021e0a5c14c86c3054e143434a86a106a20e1c65c80551cad)) (q (ReplayFast.packedGroup 6 0x6c10a8cb695730cc41d78aa886970d2c05844738a5611cc5f4481397c214a45f148019002204a065c0cb01bd2ad655a8ab88f570d8c56c417182e21eaa576c03d178514fe28a857f0a7d209e6c388270d3527de16082bf13ed2b0e01e8226883f00f420f4abd8866186c1218b949577118c17c8dc703cd1ee611687b888b314ec22c42d180c20b4254bc313044d186e749861a91930bb474047dd914a220c12088c88faf1f743f087df1c0a1f5a546cb1718bd222e19a888a84bb393c12e437198160dc455d4a8b89ea10ca53cc5131c450cee1f0833a94df12546cd8a1093e7342c74044e989d2344a4f6c17916bd13a627489f286ef27b41628b1c862f02d40388377062d20be60f8abd020e29ba3d1c82f04de09b43d14931884239e243bc84910ee38ac453435986b22bd41ef8bb48f0f2bb44ad45399a5e220228bcab702e90c6618c8a8a883315b420c8516813307dc04c445f9b8a08a222cc4590a72117a380c9310f0d11de0a38476828b05143804a739c9e30ca109ce4f042528062c18b4493d3051c54640ad86c202b212fc28104bd1e1e6d68a7888ef11dc72944558292115236dc3ef1401127e24f86da8d83393c360474f8e9e2e1a32ac655076d1dfe240851305ae32da1c4c4a10ed10c8e4f4838906451ad61308786829b00a40a64493892615b2286c57f072e143212eca7304b90dfe3bf879b04821e3a0d4c0cf06fe1ad20b3c167035126964d28c2894b730d462282b51855286e5e38e59143121465618a60892b2efc42882c10929214650582bb175520ce15a8a1a812f369404b82ac843719f410d81fc895b20cc41d8853095a21424eec5310a6a39b20fec69103f9232e5e7832116e1221e012802f13b91c06298853509621c02442cc3b1855191e57f8bdf0312284a2adc46f0c8d04a62ad81288e57221444384c311951c0655b86d28d471cbc38082630e551506351854094770d94156470d8fae31ec386492d9afa1fb212bc97f1c96095a3dec0b51d1d1e0e54b8dae84b3083c1bd856104b10c8e52d8d0315aa0c8c5644757947631ac62482bd18b9124e2248255125a124a3a5c23f0e95090e12187bc847f1d5c122823f0f0528b61f98228903f2e6c15b8b9c90170dfc33f47fb8ff6207c120880a80d701ac5164bc1801e38025d3c08501021a825a2c4c91c3122261568ee71c31101609c84048fff1ffc4444b1397522e9c2938ba295d3284c5e082b717652b0e53482c313b528a61618b6c944b090443c448b89160c3a444cc1114520adc60447ff91122d1451247a78ffe1e9a4f9c4231055013e55b804e869f0d3c058405380a627ca549c14715252afe6f483d493e7035c1558de1082608f244acb1313e6061c44a4a95976e2e6c0eb8a60952712ac3734a7787e223fa4ffca7713ea05e44ff4a77830a05fc5744a2787f633124f1c3ef09d613c425a8464895711142248ca8894b02bc10e43b789560edc2524895830a290a444c2c10566289a410c3f11ce51e76410879d114a09ac444488b8642309a410c79d04e2098c44a480595263a222ddc46f08da1dc228cc5bb1042202c138875e82ab14640aa40b38a6a14c454a40af815e02ca368c80511163a4218fca77063e0cdc561456993c61b422afc583157d13ee2b4855f09f52e0660e8b8096a337ec5a88c0c986330c4017802b149528363538ea28b2f2834567445f88be165a28cc0310a3130762128c1d11592e0660e87d096a337ec6ec8335190d2b4e2be8596952b0a0456943c5952a2ed45f38aaf078a2e025a3c37506292d062248380952b06045a08b47152a0f145a84a4d87920f042184519805200b452642578a32386c12b4c4f97322a8419c8b8898972e6c5d082b3173930de3e687e304e21d425a5cb4b1692060474b4b49952a2d1c1928b4896972e245508325171d22361a986d48f3b1e1c3ce82650f1d1e7e5a58bdf02fa2bfa26ec88d0f3e10943a944d989ba399c5ca84d9173130ce3538202986329840138aa4983b108c21087d2981b317419b8c5696c3061c62d42ff971e29745c68b9305fe2a824f3cafd14ca07445d046e5853e279a36fc26d0dbd00861938020821f04dc08746bf9c9e1afa365c48f0dc90f1619c83c48d3f15dc34f4497892e1b2a01fc02b007d06ae72781aa8cfb393c33e47c98f92256228cc51916c11f0e3e18958980f076472349cb83b2272a35ec1db0d79301672783d4956f057c606410f8752043a052c327014923ce13688f28cf70e1c33d4827816a346a10cc1490431035672080d4902320bc408480d904e203255acab7156a0c6c60346f59b5e06bc71d42438dea21cc12188a2956f0c641978ab68de700343794ac386422b0c6284b45857630123dec7e10f7a1f320d8c1b103c913f600884fc816702cc09947c982de05fc46947c382de05e449047578f26090c3be474f968a06045d2474d8e9a1f0c13882630f911d363ab874d0e9d2d8610b825894ef2d8453b8d05063d1fce2d680d106d237dc07041718ff6202c76987f2809f013c0b8480184d62002417c76704e220ba328c2630ca1209e3b08271104d28ae27a82288fff28ac408823f0ffd2c4e5898c1d031228a2606c16f19e9099e44482670f1d0bfe19082fe96b30fd425d4b11843a0882573cb59162205f4606488f8302061c573474b8eaa1d2c120874e8f2b) (q (ReplayFast.packedGroup 6 0x2d320f0c9fb142a06040c1401180520fb427884eb085210fc008846483bf063c5ea416b9c9e132c11c82231c1a05ac25b84af13c105be0148a4482c3016406d413d884a1d6a098c75300fa1eb2096c2430fc222040b0885e822f09ec2ad40bf87ca0f7c5f24063820e000a014c95900c625c401481311b2e036a031c0290262018c15180da80c7018c4ab89051b6225a40b78403005225dc1ed84db09060c9c3338cd312b624ec47682f505c60bdc09e4063840e00a46d68ac3054600a60b7827f025a0a0413e895d0052256405f829511da19a44ab8063045a24144a581df041625dc4ad824910d6055c3fb8bed04da09bc3bd88710a76045a0efc1df00aa02fc4768063129605bc4ac829512ae08b4014818105020a0c13e86530f761ecc384824903de1b243e040bf8052257405f82c311a502fe05f807712b205bc13f812d050209f40f081c3047e087c4ab811312b60824116877d04c21dea11fc07712b200a420d827f025a09f44bb84fb09b6044c49841e1817e00d4014841b119a012402e80bf02ae01dc09685ca817f2574014816f12b206044908905017e25a46d8822083bf00a420d8c1480c701dc1dc402980c625740b7827f05020a0c4b8895b1296371c4b280291a7e36840dd81b912e623b41e8801b043a255c0ef822d12b1077e0eb827f050209f43fb87f904c609942a540299b5a070c09881df0052037a0efc089091500a64ad8029041223b4603866880532564482828304fe371c4b2895d03be19a449087c307d600a20efc28304fe371c4b2828104fa36ac603819312e623b43a5807f09ea25da031c27f025a0a0413e806303c225c4482895b12e6256459381df022623b423181050e9a05dc3e4823f0a8e2c5c77682ef19de232c3ce41e1833e04b4334878700ee044c0f082e480c7113c0cf812d00c6078c3348b6b00ee172e08982e58086082653d890480c724144ad895900c6255c6d88295043e25a449b897680c7067c227895b17da25741f1816f04fe0a04124822d01521fdc104876503ce17544b685cb05ca018c4b247b980b2016c00f420b8672082a329c16f04fe0a040c087b88c4702a405d44399bd214020d2c3471ba901fe0eb843900c2188c329807e80c707341248063034912a609b8806867712a41dd833a953b01345c54a7b820a256a254c3e109522a7414741f588de07d2533c345040522261e5882502e5209e01b85848e9b055c3a644a39c9e128a0d4c4d503511dfe1b388268737118c1cd40998afe14f2025c04b01311926324888887370e6c3bf434f825e0d3a059c3f5016529261d08db88abf160c280855f15c90e8e0ab83a2948b01ac0de44fd88ba39b46f484fc9473103435c49ed93da2c72364c57b0d911d1e1f987469027189402e4541832e2adc72f42c782360b1a27bc11b008508ee097823b15a113be27b84290a8213ba239cb1308e6204a4eecba117360afc5d249318f16256a447cdc903811fce57f8a6703aa2f823b4c3d50ecf05ac40547658212193619a802f0c991d8e1fa89dc89df0fb44b084ef08591d863b08335065e2f5a3b0caab06522ab20ffc1ff16551d7e7278ba68ebb01846d34171838e05c2277c4f709de2c8a253c88f15cd128e1198ce8862b0c541878b171981120e24184a6893b1274251475b8af20914705459799be28cc2cb41b3803600340d98a7a8eb30fe401d4655996219542fd4747831e23fa37dc185017d1af6205865987de3742306c105008517e60bc894e832306442c3c04706111616023805c8ac732ac001407180e2163a2aec55d149228e415f8a448abb157416082c31905157662e82c518a90e261f784f507123b0a2a5c0611bde194c6a341f783ee078a299c1e30cd212aa245c12d022510ee29b8533096a37a421743898a6e14cc2448abe813704e404d431b806633aa18cc5f9054100a60148dbf17550b1e2eb821b86a2010a0ffc1ff065e0c620ffcb1906362a2207bc0350326013200ec3f71c9e03dc0ff855d0ac61a9c72284b1003903de07b803507ee34d42e78ad714e503de1fb8e4f01ee1a9c72284b1042e089207bc49707ee086c56c83f70436125c07b8cf10d79010e0218764824319d431585e70241010e21d875b0712010c3b3857708420b1a1c4c46d0eb90b1e3af843b0eb61d1c37d847f0cb2197c30e80430ece0d8c3ae809119f61d841b382c714fe0e22163c60d0cde0b1c27082a5097a33b2021c75d0ebe161c13e804306d636141ca87630a961fcc07e876109160a9c181835d18c1152e3af836b0df6161450087590ec20d742a5443b8e8e1bec3ae8cb91992108415282a708761d9a3a3c0550e8e34e43b047478eca015437d80570e8e24c43b4876692631d943af86fb15321d6469c876106ba15943ae47699c0a1d72349c9310d25169602d8690890b17dc1504467890a02a42d240438eca010c3b384670ace33e432f861d0df61d747028dd70ec20a94676404388ce1d941b586fb0eba024414d87690ae628cc20d87f308fe010c3b0443b8b5a1d820d2c43b0349178e2f18cda8dd733cc34e44fd8afa1bac22b84fc829b041c0a64bab805205425b8c1470d4206fc0de86911ae52d7e27a86da94a7294c3c14b45874e046a58bc00f002a0172458c99117851e8e6128bb68f2711240de425d92c2328412e42738f4622c4139879295b3) (ReplayFast.packedGroup 6 0x26416d8912813301fc4cd81d508be076c4bc83ad0552269c2938eb10c72193c2e089511362026445c42a988e601fe0ea897908be257c17483ad0552185431c8eb1123201fc4cb447385ba266a0eac1d512be10f64bc8339120d01061d683ab008107560ea845f007a0ba41d68935196a16f430082a9087907564bc8333066e117c4bc852707c2257c16d803d075a240448981d51251119603083ad0752387c245445f83b625d218bc2b3137237dc16088e280a30d1c156831700a110f616d89be83b70bac0ed895e871b26ac15e88d883b7076c4bc83e7071a117c22c438d85e623ba0edc1db05be244a0edc2eb05be0bcc4bc83a908ee076c4cd83390879076e4bc82f303b60b7c1758477071a0f6c2328489071a0f6c23b846508e5122e1d48eaa88ef0ea447a833905de32c447c85fb0c720e3c08488f0871b122c23b88f511ee23ec1f682ef196223e42fb85fb0c0218e4169838d11d61484650447789160ea423b899b087b0bbc65889bf087a17ea245c33909130cdc17789a688ef11cc1f3845888e70ea41778ead1d6e269a21ec1070879119619c845888bb0ea446d8eb911bd1166756860f1be1076e179897908b2076c477894d05d6257c22e845f86660bbc4b7445d87ce117416f896688bb3aec6f8445992f2070c49182ef05d625bc60d895e83171164468818b127111660c3818511c110be1b285830dc50e361d4838c80e30ccc19c891880db01b4038427f86ce33746b3858304fe361214cc3ef09ea10ba094c459096a04a414c445593f22c82227c15703c511161038226887f217421f844506d63604421844f14fe2182227c71d04e231ec4274449904a096424f837a827b04e409e4445999a217c421884f0e3a21742108e051972216c02a8d38887f005c3b9443b88da349213ec44904f910e6142880304da1ad2207c4b9096206aa01dc03d081e00ec767843887cb0f942a64439807a0e8417682eb02dd106601e8228812b05a404a440f88ba0e841fc854488071f7c38687cc87fb2b9c25389ec878b0f140bc818716c90f1659d818115d500a60148438878700a427e43c1805212921dcc0290ec50e7e01484ee80e300a4038406b805201aa18dc02906350e260148388870300a421d434f8052165a1a5c02906950cee0148418822300a408843238052278a17bc029069d013e014804e85eb00a454942e5805212aa057c029015d0b8e0148464816300a405842af80522b7214ac0290b1d0a0e01482ae850300a4567416d805205b213fc02915010146014805084fb00a41c0426f80523942134c0291cd909860148e5484ab00a42444253805237a210cc0290c4d01160148044842300a465441dd805215b2099c029026506f60de8407013106f601483b10a2602646f483ef194905ce0248308825b051c0de81690dcd012e096804b010b0dac071404b810a0764110814700d200cc350812d010a076406f84f309ea0774025817283bb00a40d3825304aa011467582190a8105ce2478033025a01a40a38173003e08740238cd882e70a8c0968085162e005424781d903ba01a403b84b7042206ac2b5888f0a66065a096c08503b2117c1f78589010e00a41e1822100d2051c3508e1d025a07040b9801f009602ba0b9c0150c4a011c3c6821c825b00a4096404b805204ac025819719d502161308085180e117c034808504c216240de8dc10f2a0fbc0348d6d180e067469a89ad1c42088410781731dd63a02042c2610b123704034808516e20e7c10a84bb07f60882130c02900d2051c25b8261174e006423b80df168206fa130c33d00d2301c6b680e309e613b40148261088a30b2130c029096e12bc0348147037a1a9c2498220847f024434542399b82103a0e0c02900d6070204ac09514e5088e1a881cf0085085e13480430ca220020b3c00d0036059a105c4b109720f520fec9a5075e296a0f0c1db0039059e0b3849682ff37f40b285670d72080c06985a482d7055c0b5416f8cba0d4427b415d81521932096c253008a1152044c81b00bb00a40bb817f199a022401a8e4f009a04b43798b1700ba204c67586a10d2207f42b38e8b03c219fc6078ced17860ebc17c8317044504b61fe80351935022601e812d06d600a411c8089041605dc0bf812d006a05741e080d902de08fc74f82171caa005c75e42178e9e073c10b423f94a61a1210bc17709d22ed45f38be514d2060c557412d82ee05fc044820b006a05741e1812d019623a2096c1770472082c19884d909fe3334107812c841705fc11c8035041508260148cea811300a40bb817f199a08e401a8e4f009a022411f820b162e33ac12981e7041e085c1048abd0dae223211fc08902ee05fc01a82391a02082c17884730a8a2aa4666820f10c222947698882811333343a78239047e098404482f1155215143ce4261847e098417c817702fe00d402683af178508fe0bb817f006a0134666874f0472393c68083f708c60bbc22d811b10161e242118e9b169a3a743ea8e8c847305fc01a817707f608e411f804d04922f0a130cdc705c2079a124c36b097508fe10f8c3f199a12d40bb817f162e2af45a58c951ba908e60bb821f187e333424684af04472d2c55e420b82ee05fc1e28a9c84130c8c5a38aa883df029c06041e19396301c0ec8d731a6d060e294833a82ff07840c1818b02fe))))) (q (q (q (ReplayFast.packedGroup 6 0x240a07ac02509ea0fbc64440c3804a01c427a809907de04544d780670c2e18442e38603008225046f68bd5031e23640bb8927004639d2038c00500e20bcc08a81da80e309540bd8115018626ac4cd8071008225044c0893f124e243c34a85bd0c02019a061c00504aa05ec15a83e313820b2c30b86110b8e180c07a8041128e011c49f8309018624e212ac255056a0adc4704255822a0e320f7c11503de02644d741ef856e026447141db866626ba0bdc2e10009019e00282f305c205ec4d7406580ca019c14a41d58b0e022208ac2ed0009042e00282ed121d03d615a8041004a03d4169891a81eb0adc46740c382ee253a04cc2f3000900fe00288dd128606444e7400581320b740ea8005007e245c15f82b30582246c4888df7119d00fe0028dcf021607544778555075a00fc07a87971132045445a403f818600146e7809903aa23bc2aa83ad075226c444d88bd007e04560828107133a0afc4e6403f82160754477828f0bf618e41d4838f007e254a061c09901860b7c00281d513a20afc4eb40c3800a02640ea82df062e2742002c10b013223bc0ea83a912de00140618107071e18d431c861f0bf6045414782df013226e402889c881870754012891103b6233c16186bd123500ae205842c800b23bc0ea8099004a0a84002891b05be247414783290bed001647781d500560eb41d483ab020e0e3c31a863b0c72162c2d785fb1be20ed414880050185076e1d88025009237743258a3b0506095445985130975042e0ea81db02160cd419289cd138a07bc4da831903aa042c19a81db139a0c944e281ef136a0094246809911de13d45af801707720c141c886090b8e32d449a82b7043e237c36c803503261ef41044391804a0adc02088df1bda2512085c1db03aa009448c8917063a24540f789110542246c08586350653162c15b8041119e0b4e6f6890283df014404c410b804a075448c81db122e0a7c1d48b5f0a42042c1c841db83de075204cc1d50682076c04c81ef865e0ca448c409991de0d041698ead0c0217dc30886030c2a18e40ed81d50882247c15982c10132240448880f7119d026623281ef01321172169c1db06b60d040ea88ef075226fc48982d3020e0e3c31c85fb0df2247c15982c1138224bc4d980f708b9076e1a088ef03aa00941d481db137e244c4de8107066a0e3c31c85fb0df20a3c4e084591385076e1a088ef03aa00ac0128ead0c2a18e41cc843d0276076c220845989ea0ee45af444183aa23bc22c83dd13a6122c48d443d8682075421e8919063a2454220891b0586233c15a83e7122111061a081d5053e1104012443d8682075414f8025066a0c944e2843d13a611065af84f507720be221ec34103aa0b0c46f82b5136a0f9e1a389908733075447789cd122e0cd42454341872a0d02169c1d505a6244a1a0c3ad07520eac64a88ba8217264c477810502162462199c2b513ad0c6615089d2860b075448e833513a90b4e19789bc84ff132413f42a9912e185a150c2b503a9076e0ed891c83df24d4232892e83b7275423289c283ab257c16d895f05d20bac4af811b11de075448989bf1386265408381d7008600f40f541d591de07544ea8919132e009c08281d703b507564778ead0c2a18e40f7891d03aa242a0f7c8ef1d5a185c2cd895f004e041c6dd803d0cb904561908ea881eb0e6407a811483b73ab42c98dba83ab0ea4085852d072101fe1d48335005e0f8c75040718c0a184c165406388820842012c063004a01c403f82e911f101fe031807111ca076c47e802512f20cdc70182db11ed01c6176802592f201fc012807103de269a0bdc2cb133501c621e802580fe0ccc03880250632076c4bc83a906820f9c16082b70c02187c154830505c20a8465889c303aa27544e485ff0bf60b4c1e685c70c7225544a4838f0206301c49e817b07790f9e1998071004a25e41f384848553076c4bc89b5055226e21a0c1db12f211cc48c433380fe018c0ed897911ea26bc1a089a680e301fc03181db12f201c447a89af134e0ccc1a0ce0305c2266a199c07100fe269c4bc81ef866e243a038c07f12f201c4199807f03de24640ed807f13aa00bc09d845e83df0ccc0ed8979120e00bc15488e3006607bc4eb834113a20acc4dc80f7009a24f40bb86f68683076c4bc802f055207bc4eb8191129211dc4dc80410b160d0223bc3671d8907be0198979005e0aa472781db057e0ad44e889b90092036413081ef003d11ce154891c866725e403f806311f20ccc18c802f11c9117e17089be85530f9c15442a192f20f9c15085fb0c7204ec75889c5137e26d402889cc863325e41f3806303b623f447c82a986323ac20eac1db12f2274448b89bd005e0ce409dc621059501fe03182f111dd018e4bc845f07c20754031802b195a0a8422c85fb0c723ac403f89bb05ba271203fc1d500c625e422f83e108b204ec03f82dd122501fe01583e1054217ec31c8eb10bfe171c2fb858b08b226fc65a807e827725e422f81d500c600ac1f082a10bf618e475885ff0b8e17dc2c58459027611cc4df807f80fe0aa2239c97908be075403183e108b20b744b342a9926a273415f89d301320b0446f409981ee24fc4da8041128901fe02882dd136a24d415b804111be24fc4a2406383aa117c4bc807f01320b6c17489bf1d6218ec2d7806300fe) (ReplayFast.packedGroup 6 0x7fe1798e608233023c09c857b1a3e1bac2f4841b198604640cc410b863e042a0b8caf513d60b0c580411f823e10b2059c58306d6151c3798b1705fe12dc059863d11fe39cc66c85ad19de0d1459c8d8103fe081410182cf02e108162db81e483ff16dc05981e51b2e07fc55a8acb068a1bcc02a820514ce0b3e0f58792840b106c1028b4903d6293c0bc87050f4a1ea416787ac85ff0dac7278a4d145a27620f2c035041105c60f2817085a73b042be84b50ac2102436042cd89ea3b0a165c5751d8e14ba15cca3306a50ac627985371b690aae49f80888553067427a827387de324203fc0910c5201fa129c2531005098627a865900761e520e0c347055506861f9802a82cb09cc6ba40d3886628e4216401f8e8223144508e4f048a38443ef80cf031e005c3cc8c531aea10b40ad81650cfe30fc0698567041e22446f2805b00b2125c00f843f038209840d082a882cb059438042a983ca2072150c8c301d623ca148c031110d0a3e017802d1c110a0e01e8a2a84ef0c4c06b8dae82df00f417582ed03d60bac17482ed02dd09ce72e843284cf07ac0b742558ce20ef205ac0b51c69005600a8cee84a710e4133424784e6204208fc3ed023d08f62d387b0845b06145cc41ef806600d40f541db960a17645dc41bb84f209d413b886a83630da4677403f807e0a8c5cc403f89360bb41758c1705b60bb41758b99154200fc5388c13004e0ba461081071b7616642e285f5007a2c5201fc2e917320f841768aa114ba2e4c5c68027020e149c01f4191904e02220c7ce4f077e0f243b340fb842e03ec56b83d5036e35120bec51d19bd051e5a9817d17dd01be2bf83b2801b064401284430376145421a806f0036004c006844b1ade051c71285810a2e063c7458229192612d407c83510a1e1d2c17f41a386a21fa43a841918afe110c0dd851504a60bbc1f681471d0e0f0c1348659073d063e22181bb0a2a10d40378e2d0336065c17583f71d9a0a542218e4f15a600946b7833109b20bbc1a8879a83170cb45ee4189856e2a9a0bdc761154a0cac5d8413b93ee0dda093c0a70f71048e04181b0822f0adc5924023804639da08ac3391609042e5ba8d7715d2286c2ec8527175e249450540f783d6012c0f140d589ea101c6298d19071103160348d6c81670fbc12984308093393c3534025968a009425880c5044201241d38d4d19fa177c6b18cff04c20f0401980d5008e08f2024c0c50442009425c84b10092393c29d8cfd0bbe358c67f83c1141a115c05940c5809203140128a2716890006000811681eb000465140c38002191204cc0010c8501fe00085b480e30004093406780021642027c04f167e2bd2027c031005a2a92024c3a701e100961d380f1004901060d1804e807f1d742e94025968a08a46808ed8800b1b7c09188f28003030c4b5800102f61af40124001807e0014000807f007e000402089b680030124033800100e202644c689c70df6246a04cc04100cd01c6033800101ee01c2024c067000203dc0248071858624e2024c0c301ee000402a8049112a0f3434c404980ce000402482c31319012603380010186009402481a5032101260338001018602dc62385c3058617844e7897d079a0124123894680cf000402a80f7004a0eac07a8115068226ac4938981134e0624033899f068e06941e68313033225046b5897b045a1efa033c1151356000407b892703120f7c085805181560c846cf4049868200942468347034a01441878015016a34443ca82b080830b0c000c067018600fc00283a90082262446b898306820b844c5898512120bcc1f38335131e261c0008ea88083019c07b804111a2062c1a088df188e17142fe891f066a233a020c067031e03dc06180411266061c15480c3000a0b844de82cb013101060c7806701ee00fc0208911031e03dc01f8067008224ac00286950b8a17f4024833500e1012603386f9031d010600280651c9e00cc1a0804905c2013400f817705e6029c1f38041005e076c596892f027624f2020c0051c9e00cc48c8901122a0c7402041db87ba1a542de8d9f0c020cd44df82cb13a9063e03380f7018600fc00289cf136e238449c8341009200cc1f5804d13a6393c03281771236007c19a8ebe80cf03dc012818f0546249c0338617121e26042e386951355063e00280250eb2236207bc18f01ee257a0c8c2c3139d063e00282f3000a25d4170890712ce00bc09d82f1066a25ba07bc025000a00e469e40f58186001417689a28187030c07a88d48187001417080f7000a241c061832f005e0afc4e0813b05e6275a07bc17b000a00cc48380c3065e03dc02681770dee248a0bdc03f12c503d616080c3822a257a03fc2ed133101c617889b4808300fc00283ad07520eac170891f0bee180430f8307000e029c166801f009226ca01fc041007e01c403f82b5139d026617989d080ff0acc020c03f00e204544d582b9134500fe0388115000a00fc4d180670c22180c02089410576064446c403f800a0b8404c8071007e181430982b313a20b2c4de403f883601c415b8041056600fa031c6a907de35d403183d480e3030c012807116be148404c800507520bc403f81ef13aa37b44a4891d00820cd44d0860680ff001417880c3004a01c45af852102f603d40c780410c0a184c16589bf00fe244a0c7c94500fe)) (q (ReplayFast.packedGroup 6 0x1fe00a85c702ee311c01785af0176029c00183250c460a7c03f809f13de06944f882c3165d027e2d78003005e188c05d801500fe029c192821f013e0694051c0a31066288a051c2b705862fca04fca1d05862fe203fc32506722e1403f8ae3058628fa03fc29f06260d1c3ab40158b5e018c001832f0b8e05dc623801503262bf47278339160a035457f4015805e16bc311806300060ce419285c702ee311c071801500fe0adc0ca8339053e027c5e3840b03821a1204fc6bd01aa087c5f8407f832a286406a821f144101ee10f8a1e80f32f341984015853e01e45c28b310932005422a40798d7a196420383c907960f3c1c4811680c70cd400140118022393c03184290f29018e6ba84af00c500461dc84631c9e0042029c053002e1d4a029c079192a014c3ef8103199a3a1403d8e0f00fe1f9c1c38c9f08660de420f81fc80ff014c66682ff0fa201e43e2870f0fbe01fc3f6838b0c621a042f983c680ff3334029807b1c1e209464a839714f20b7c2d9407b80a60bfc66687d10af2040c03c8e850f8a32543f284bf0fbe0d7c3878135050e138c48685f10fda126c2f3850d01da1f9a03cc0790fda32543f2805305fe12fc3ef835f199a1f4427182711c1e19ec067837b03461f9c2b0841501fe097a03cc1030e1e14542c087d10afe01e4056813104da07fc52f40798b021f4464a87e500a60bfc25f87df06be1c3c09a82cf1c1e202424d84630a7d014e64a87e50fbe0d7466687d104ea36143878135067a1f0406483950fce01fc3ec4001801200043a180530e7602c4702873e8003002403c813900aa15ec03d80a30b4217bc68b85a30cbe167430c8cc300a602c404f843f08de1a740fa8ccb08fa0f640af867f097a0004292824d06de0bf467c88b681630d9c6b4409f80f204e402a857b00f6028c2d085ef1a2e027c3eb861b048a32e445b409f9c9e005c00480cf1bfe027c28c83a115c2353204fc17f001101ee00b8009019e0154046808f012204cc21f8053116e1e5c3bf824501ba1f5c0bf881480f31cbc03c8091113101e639780170f1e04d402a8899114611b428d40098e4e00244398e111132024464a889f115231ca004c079013e015469c82430ff6055c708807b001210fc35c8d35074a31a404b840d0db63464069811f01620fc424a83af0215027e03c87fb013e090c0ab80170e4e3844004843f0f420e943ce8c7b144a22da04fc727002e0dfc09a8077013e167c2d0866f0bde336c3ee8e110b92345c53f8d4106b6224c281886c80f301e4708407b80f21fec727808701061ab203cc1c300f215ec39387fb002e0dfc03e8d8f04da364c2f6862901ba015469c80e306b601ec43c8405116d01ee21082bd0a72230203cc079114629fc1b388991c0a227a03cc8a30aee1fec39387dd08a61aac00b837f047e2262004ce110e4e023c00b837f026a002405085a30cbe16842f7859d0c3211bc03c8a7f06ce05044608d33116d01e600b837f0fba336c64e8421114500262378727011e09ec0f68135048601dc03d807900fa1fec0ab83030fba04642b986c711461b144398421098233e428d823101ea195c07480e70a0e330c0044119811e04d466d82710be204642d18d5a860700ec1d08d41157508c62378727011e09ec451887319f2174432f823100e100561a380151b3904961f783810249045e08b89f485ab0a8c154429d9baa2a5a14cc3d3069d049627a8795053102b60568017008502b638b8135103a32544118e4f0d5e04944168ccd0afe0e8414d880f1056206440b84bf01220a9c09e80ad0f5a1ff40c7882500a60a74414830f06060e1c631429d94f20b5416f820b0a79049640e8c9510460494666880f19b617b42f886290bce338c41483951b0a205c5d6882a80ff0a74075807e824b1c5c09280c7063a3334407431d826a336c2f885a31ab907ce2be84b51461002631f800903e5047633a866b0b46176c04e811d1bcd0c661808ee2862f022426c82fe82db05b4044430d816610ca183c1d70c190b461b682d08247116c0914161819a0582014c4c7005100c626a8768804700c401141df87e6077a182c12f06950bde24882f685c7107c445888485030f142ab423786721952107ce4f0dd908162c18648827704ec56241db812222d20d1c20f046d01766588cd11d69011e02e8ab3008e08a20c0caa10346061c0c08a8483472a440bc8a9a80bb33341b581db05d6011c17784630866068c49f805d170e2e645c98b950a5624b20d1caa10386068a0edc461008e0bac72782ef05e6116c08d843303b624fc40583510e95076e08d846303862aa40ed8e8309b613745b0820483472e645788e131711011e58b8a8b008e0a8c1798367002e375417780890345011e1fa83050502011c27984ed05c5011e1828281008d0c161b58463008f0fd40238304858f0b1c56f8ac9063a2b52163cbbd066a3bd2140c0470b0e24fc298853505022adc727853b07ea0c1c4f482c6860f0f442478b32860b222425d400f992a03bc6ea830d06ea02c400782091a690bfe66687d3002e1d5409b87eb0af60c1417f8288860b0c1400b87550fa609b413187af1a821f1a182c01704090bfe3e987eb0af61c4469587da859f39342698448840b1fbc3aa87eb0fa609c43888c7b0fb5026e02a809a80930124208408181021132101c6e114e9) (q (ReplayFast.packedGroup 6 0x9fc461409d802e12a43cc401f81621d0409c80171b0a01bc3cc88c506b60d9c45f84bf027a014c00f807700fa2074231803b00f60be445a82870592024415385f10c3a0bea00fc0170f3202c43a0801f015a076c36f401f8e8202c4694843f00de0d6c6c288c506ce22fc25f813d00a604e4142809700f60a1c486849b06b6007c1758544803f23143a085ed0be219bc2d18079013a015419f841b003e139a058c5791b0a2312051cd6d0b9d027e32088b481373334450407983b61d02031c07910fd00663a0815702ee070c72784d71b02024c45088c70272018c00c857511220a2c13285e918062c3c0a783df0b7e1634213840107fe026200cc0630e82393c04988c709ae10fc047815702ee070c0b5887f00321e641388c03161e053c1ef85bf013616345ab8163084d018e727801700f61e640498063118d024e094862c80c71d0421f808f00f6024c43f81570272336c03185f11122168c04d8d5b0331026e66d85e9198610fc43f815f1b8607c42d6819f117e25fc064810f1185024e3a08ea719b203cc049843e80f7005c3cc8285118a007c708857900f3084c0678741087e01ec4638093187e068c10380788127231c66d85e91986023c0af81f1033e231c12c88910bc6081c5ae407b82ae20940c78e4f059e1b4c44882631a3e17c42f485a3198622d404786ef0126067c0af81e9033201dc04d40798bc62242031ccdb0bd204dc13a85e301d208bc03340458a92154423f402b87e200aa020cdbd19aa0aba00ac76102f62eca003c02f0b5e000c311832f000e2df402285af00060ce40178623000e2e1400a80bb014e0c9403185c700822dec5458047163e069403c837503ca0a7c25980b1188e051c2fc8d7b16a901e65ff82b517e1010654580a700f212346ea8b1f060a0d2449f804116162ffc6bd824a80830dcc1ba8295008208ec1df82b080f32a2c5fc8079127e2c2203ccd7b17d501162d78003067200bc3118007170a005405d80a7064a0cbc031804500f22fd450e82c3024a2fe203cc5c7005e16bc311806300060cbc19280bb014e00540038339170a011403c8b7d034a01ec54580d680f716bc001802f0176029c19c8623000e2e14197801516fa06946f580a280f32c7c1b9848d00f2287c1fd82c317fa01ec1c08ec280f718f41084079834a0494051404597f628845fb81a5056e2fc2003c02f0b5e02ec0538079000e171c0018063064a011403d8015043e02d40d280dd1516027a06eca8b0c8d02d614f8a3d151e0dc40c28c4680f701e410f800700f2005409285c70b5e00bc05d80a700f20114003807b034a02d206bc68d013d02d6621809f853e311c4f7407b808a16bc00183250b8e2bec6238a0f030a2e3a003c04500f200bc2d780bb000e000c19780630b8e166c03d821f016901ee197821f05e20a7c5208a2f188e06145c8404580f2005401785af0176029c0038003065e018c2e3859b053e087c03d8b1f008a027c51788e701ae31040e981c518fe2dcc77082e70901035e53e81d11881027e10f809f016b279c4738d4714a9027e2c38dd5016a2c7c10f809f01ba359c75980d70d9503761a686e4816b00cc1f7804d1ad2359c3c184d105ee0d1403486f5022235b204fc0331baa239c0e1804d1ad21e0c6b38345018a0bdc08840458b5e01e401780bb014e01ec58f8015043e123c03185c71516011462388e7038602d41ba809f0b0e294c1ce80c4813f011c10f809e816b011c3cf85870fe5011603c80151516087c01785af0176029c03d81a500c6011459282b5166d01162d7802f0176029c03c807b002a011c58f821f06ea0114184809f8cba07ac089804280f701e400a85af00060c9419780630b8e01ec10f8afa80f701ec04f8047151630646bd8c78813f239c0e1848f053e31bc5658dcb064631c46bd8b9080f7239c0e98c3911ce074c5458c011af630f203cc015005e16bc05d800700060ce403185c70b360a7c03c818b00f6011c5f4809f100a239c0e98ac0813f0ce40c5804717d2027c08a8cb50672011c5f481c90386392c24c80dd06ea02d454180c5159903760238be9041200cc647409f9c960ce44738d47158e295c1ba831a80f716bc001807906722c142e385af00060ce4623822d143101e62d78003031616bc001829f0d0a01e400a802f0b5e02ec00380030672018c2cd829f06260d1c03d809f03b2095c13b87470ead027e14f8b1b1d0101ee19c807b013e2fa203dc2ef17c501e600a85af000601e414f807a813f2ea453681d71a8d01ee725803515520dd41044079853e1a1200ac02f0b5e02ec05380030672188c2e3829f02ee311c00a807b00f2027c5c2868506720c4c1a380dd167a0ad459440dd89320c140a4818d04ee01fc12b409f80f201ec00a802f0b5e02ec0538003064a018c311809f043e2dec58f821f1d9203745bb8b6701ce00940ab8043039a2dfc29d8b8281cf12341fd81b11b6903766ea834907f600d40c6848d041e069458f814302ae371c72481b90f0a0cec00982b101f1027e2e38177188e027c2d78003064a2bea058cb0d056a2c1a04fc0790b5e00bc05d80a71baa06941a48cec80ff01ac3dc40798b8e05dc62385af00060cbc0178623053e01e457e407b802a171c0bb8c47005e16bc001832f0672188c14f807f0aba0a7c09d809f058601ea04fc21f17f9) (ReplayFast.packedGroup 6 0xa440118078813b393c04e40af9c9e02ba058ce4f0f7102a6727820a814f393c0be409f9c9e03ea045ce4f0d4902067278ae080eb393c37340719c9e1b52036ce4f0d8501ae72786b680bf393c03a40359c9e1ab2017ce4f0d4100765c48af5030a282a00ac015075e00bc0388bdf002a007401e809f006a1fa41f38e9a806b2ab437c85ff155a0d44003402f803a0054040803d013e01c4727805f006a0cd41a882f9005e01b409340358102027c02f8ab1149600d402c8e4f0d760d4455181d70115017e01a801501b2020402c809f1c9e1aec49f835100d6017c5518a4b153e072c045c1570085017e49f801501b201ac04f8351003a01c416f805e80d701ac0f08da280bf0cd4045805f14d1022e19a805f174a2f245e8829280bf02d437c401d806a020402c803d013e393c35d808b17662a9400e80a9043e2de200ec081154a298408380151862036449f8b9b017616a42ca805f16da01ac0ab8307176e00746d1409f8102005401a80f102ae0192017c02f017a16ac2fd86f90c662f92045c03d002a01c46668aa9000a2aa464a836b132200045c5406580ca022a040cccd0162014c00a803d0102029c038809f075e01f42ac8bb517be034e19a8000816301c4155409f814e01c4058408186d60052038c01503260dac2194015806a16dc00a81930411005601a893f01a6005476f8070802b03540698ccd006a393c02c815b0102005404f8ed701ae1e2c368842117b20d8c12940d79c9e00d406980d500b2056c04085b715da005404f8cf109462b5c10a87b9036e1bc41ea409f999a16dc10b825d01ae037466f809f09fd03761238361192a203460b84df1775035e5ed8aab060e299200acccd01a6016406a80350102301c17682f1002a146425182528103016472780810d7d035620f89dc81a7055c0538aec819f3b1468581968193136c2938236818730dc20140b98d0a002205ac0070bfd01fe09c807e816300fc5c540af80b61132053c0350099028e09b82630511028628589fc813f08cc766409d98a6077c1f9880a8137041c19b8563077902561748d848123055c207814503ed023e0b9830c811b007c740407f99e611ea03ec42108460bfa03dc0a7034901de19c818280e313fc18b4067962e08243798100808b0bc46c240318fd2002200fca8b006219642068e4f01aa0fbc27a8e3d00e2098400883b104d2007c02281b306fa0b6417c8d631d7a35b46484045803e00c432c8a8b07de13d471e8d1918a6025200fc3ef09ea2a2c72780711a3200c40d5812f0cb2103433e81a70256023471e8167008a333406a82610022106c0ab8da90d72007c05c87b8803f01540e1817706b6126c103821d03d6029c03b80670fd2007c00488930d461394349811d10e5019e55182e3088e0024587404587de13d454580310cb2102471e85cc806313d402284f5151634641f78e4f01aa00446a5801700623334629807104c206a4033807b02ae088203dc78b00f9019e6a5821d1c5202ba018ce4f01aa1af46c38030808b34641664031802e13d468c83ef008a09246668a8b1c9e035427a8d1918a600441f7849b083615fc2d98d4b04d214141ad80310376019c39e889d10fa0904626406780f615dc061846f0b7610fc256838710a501165458e4f01aa13d468c801107de01146a58248808b1964545818f199a196420483ef09ea38f41ad849b0836023c03385490a9e141427081dd0ce615fc32d80450f11019e0dd807f0aee11b403380c30cc2130425f85f310de21d42e4878080ff1cac43b857900fe030c2dc8475048220d2047cccd1c9e035427a807104c201f203fc139026e1c0a03ecba3170e1794004407b898212fc43d406788da019a038c3ef09ea01c42468a8b02ae0c140088e4f089e034c11080b700fd01e61478a8880e3123427a83ef1b6a2a2c0088e4f18a6035403881bd1c962c7c36c801b023606fc11140719c9e035427a83ef1b6a0b840388b1f0a260b5c10680a30d2d01c60128bc080cf15dc23f406391fe0a5a00ccd9701c500166668063118e005c3cc88a104e200140298019118a09145c340638032160445088c5002e1e640028053048a12a42f885a3013e1d0200cc00500a61d0402b80170f3204d46c2836b067a21fc13c839505e222d446180910d1203ac2ce8067018e032407088bf01662802002c01f0b06001414688a0800b007c6c28383003202b400b87990e8200142ba829b118d007e04d8019003e005c3cc8741015a01f409a856f0be2168c0ed80a0803f231400c80ad118e16044508579002e1e64136801f002e1e643a08383072e0a8200cc09b002e1e643a0806300f6006445f81f3118e09c42ba80710be2347a038c1f3118e3b8c18080170f32179c68e80b08033018c03d82750e82005c3cc813515320dac43f80c900f2131404780710be2006405a809388563ba200cc06300f6005c3cc801919b60b4c463408f80c601ec00b87991c9e039407480eb1122230c6ab8de30d860062031c08f118a325474c808f118a15e404e85ed0cde325445f8d79093612fc273841b0bba005c3cc815700c611146b0408f992a1d04049843f0032023c2148d8506d6131402082e905a61ffc46380551a29024e049842b016b0dac26283450355024e0bf887f02ae325445f80170f32393c0498197118e057c11a8e148163)))) (q (q (ReplayFast.packedGroup 6 0x545c08433000622a459a8adb1c26320c6ea8edd18e101662198b811429012602680491b120ba4505404d809200ec00a804d0b06025419e805119be19e41fe40519b0a0bc4059404980920dac026c4331702107c5da4049808200ec2118049075e28d45238a77140e00f44ff4049870600ec02084231b0a10cc51b803d1885010602088ab113a0e5439a803b00ae00b445780171b0a1e442198b8100920d9c4538005054e0e2c6338991148d012602088ab072a36145c088ad002e1e4401688af000a0e2c1b180ea8083001439a803b00ae00b445780170f2204d4020889d0d1216743178ce31a3a0c644534041805a22bc1c2836d0e6a00ec02b88ad170215c425083630082229c6178d8d097e0482020c433005a0d9c5218c830f2a37cc020403b80921f3c029803b1c0a1f2a024c0530e1600ec3e58041054a375c30c865700f101061b380d106ae361c34d84cd072a0c5201dcc950f9e0bfc19e87bb005a005c38580530f9601ac061402589ae009201cc4bf06be0d0a01ac487027d00c613c84c30d0500b61d0802d0afe005c01d8463149235042d985430a2201bc00f802f13620be42b58083010e00c404880d48063019c01a402f8156079a016c02d1a9615fc2a18511007608e42a2801701ce0ecc07089ad00ca0ab4046402d802e0bcc001821a804b109405f402189d22e5200dc0010009003600180ac800f149c016825507760f92001c003000e19745b580690386003400b8d6c801b038c001800716d6197401581c305da003401280c505e2151400f8c2303a605c2006c003000e19745b5804b0451001e00181c305d6333464a82f300a22d0c2eb836b0886001c2bf800d075e0b7c1cd80ef0452002404080a8800f0f5c11440038006001c60b8b69007201a4017400780060bac5508b89002a038c0038b9905e60ebc1f4805c800f0bac00180e3003e3a52001c00305d6333400a800701c634d41b3836b193e0864177803080173334071836706d6327c18980b8800f000c00a8ccd05d60bbc55c8d85193e0022001c0e50016006c00a88c9002a006c005802b003e0bb406b82f115522ba450d80030182282450585ff0212001a001c81f0212000c2d48637021214a41c9401b80360054005807b00362a8c00a802b1412007c0d0840b1752135c1f0802103822e7a00dc01b009a068200dc00b0056073400a803903860bb400d89df142a280c50581fb194e040c1788a130192057450c821f1409006e005802b039a005401c81c300362dbc0808ca68037002c01581cd05da00541788cff180e28a2005c00b003600f4020401b805600540eb803d1845002e005802b0386331c0d0816f152a006c15b8a6303ae2e72005cd810cba005402c81c300a2073c1fd84b5003e01cc5b18edf001601240448c230dba08f2024c4af00a2007c02480d9082e3a02039c1c300a201640e7801f02b2066c03b807300a2016469e86e880ef07e413e812c80b3014402c8283004d016632e801500562a5400d82b700b2286c06b8b9d00ee298a02cc05106d2073c02881c3012e112c374405181ca197407a82ef00dd010600a885080370144504400f803602546c2836b0b060cf406580590082038c00a80df0b6e033418d829901660ae427f8569040601d40078437167232f41408acb0fc5006e1b5801b01c501ae1ae856480370dac0458d81003501661b5827f01a2036a00dc36b0026160c07480170036024c04f820501b9006e1b584c50036005419e8b11014e06b2009c00b0026016403540ef8fd203bc55440db885e2c7c1aa40c19432277c6588a0a817f01f40294027804e052c1144027817e00f45788b0509b60f6c17682e914a22bfc0608afb05d600ac29382db15f22a1c62d8027066e119c1db8aef0cc6392c30082d0818302fc01e82e915fe0bb45288af1160a136c1ed8b05150e120c6868a58817f00f458040ab80c2078a046c08d14dd01ee1768c2280c300e4041802f805e005406d405183ae276a015c10b142e2ac40288bdb05820b1415d8bb717ca2f1416d82ed05d22084205802b179629ac5f0817700c201ec581809b029a2fa417a81c680f701445ed810b142e0b0401e8bb680a302ac01e80ab1562042c50b8b97160606140608be5017e0af45e282ed05d229ac5f080510136041c5e98be900f6054a060c10b142e2e5c581818501562ac400f8be9191629ac04d82e917c102ae558810b0f462f9400f8be91aee102c5db80c1015607045e9410b821605dc00a8b03172e35fc0bc8433169e0cf41e9410b802a2c0c20f8bb71562042c5ed832f0ded042e20f8bb7002a2c0c1f58ab1129e17142fe8bb7156232c45f4801f17ca0b0c37c8a17064a0ad45e983e7178904063af80da81f700f474040f9802e1dba07ac2eb038603d41f68961167210b207ac1c312c203ce5e18df3142101361b280fc8067281c019804d01e600fc14f8b8a81e7281c078c30d05e20c2a01fc03f171103b60bb8d97032100fe01f8a068083010420584130a0103ae6c2843318f903a621484c70a01039e1b383b281cb0054071406580660192050c26b0141038608d822281bb107c6254051830a014203bc1d700ed036613e8074815314d429884790151035e4ef81891549018e0318c4281ab065c00a819a817b0aa407140bb83de161205ace150df901e62368cf88047) (ReplayFast.packedGroup 6 0xb540008367019d001e0ce8021006a00ac00e80270d0e136c018804f0002029415f80cf000e0d1c0174029807600a401f80190a8e293400f83ef180a102c0288494807f00fc00a803d06d6284201fc36b006a00bc15f8095006100ee01d8015010900ee01484d700560074113803b0032151c0278687014a001c05b8cef036216b404780e28077089c00e802b09ae13fc013835906d2013c0528313000d00e616a80268053055c014403786d600da000c00116b500de0f6855e801b06d4006403580022c02019c169001900c60008af4805f000457e402b80022a1a011c00113d500860008af0803b0004582401b80022bda007c2010019001e0008afa800b2bcc000c14b04420004002848f07f2003c0168248800b1064000cccd000a000c000814b0452123c071801f000e0dac00e801b0f4e008200ec02d16b1006e0a5822903d600bc016804a800f000464f40058296000405e800505e600140a580010046000c003801b0056239c17885c5155239f2003c005000e0bc4001814b0002008c54681510b8a17f40158aa90c65001e00282f1000600ac5528bb9000e2eca00dc00102960072002c005001f000407140058002052c007800502ee310c1f68062800b006c00780030002052c2ec800505861a147258313072a0d940b28b50800b000c2ec8001029600144f28e7f02c9006e000814b003a003c5528a611772026c1778bb2801f052c5468003000205542e285fd001e00742ec80c1030a313a007c00f00062ae42ec400f8056000c5dc8aa5000e0ebc5d940058002052c4d489e5016e0a741a387571c26133a000c005006e000469e8026800b33340078c95002e00c40008991000600b40a5800500362f0c1eb83af00ca099a018c02d029608a4110848f00522d6407b4029808a2ce40f5401b844e0c4c342400f8002160c1b58cdf005203ca002c00f00aa26a400d803e8003052c078805b00020dac6c484c501be0bc416e806d00be0b9411440019a3200b47618c95199a052c113800300320c4c34285d9000a00045c4400f806205dc58b814b000603b4007830d192a342c14e814b0066061c5c540339d2e3a0a018c177001e0c34044400f82ee07540bb80f0801b3334006802d109a00ec0188049087e003c425836b1b0a0cf464a805d072a20c44228053108e0d74127400f801a00b4426843f0942212407c800f07160d9c422869f0cea19b431585e70cca00e4050884700a60e5412d400f801a212421f83630842355441880e3192a037c2608055108a031c3058840801b0034016800f10d2005c3bb82710065003621f80350942003402083630d2637e433b80170be602d2020c43f06c6090421f8035001a010400b84210ed615ec66d82710085010621f8035002e0102021c4a10bda17ac337866509c2153c4fe404180861bf40208cda8087000c0188049009a0f1c66d80530746010a026c4a1001a15ec2f685ef0cde196c2108ea4808317bc32d85eb0cca003413889fd0aa233e201ac02d001a15ec00187230d661ac400b81390ef210841b18693048220dc0268d17133a01fc2f6855308d211ac337849d09c100ce016800f001a1c8443488570af6347c2f7865b0be218742d181391bae1a2415e8040801f005c1b5800f0062012402e8034801f0034019800f0006010c291805880bb160c07484c5012630140ab8071035e07a41788d88806b003401a800e8067000c01880490e26160c1b5833d00cd003e14d800e801b00340168866801b003400b877510ca00cc21f400d801a0cf441a400d801a219402e843e801b08ac00680310092160c1b5806781d2004c0ba80cb098a024c60281570d72048c058405d8f56005c3ba403399b617ac332871f027200cc05087ab10c620f428f883480b304dc02c403580a609942ba805d0d1e1c6c23680170dfa028c21d84710bd2107404c80351ce20e2c21f405d80a6099463d805c806b114428585e3006a094202ec053078e17ac33280170ee20174050843e80bb04e442b80599b0a0e544298033087d014e0168ccd107e014c00b876c80a720e441e871904e231ec41d404d8062012413682630fea0e8c41f403b80061fc2018c177199a00c4024804d00a6108c0168723002e1bf401d871a80a7005c0268049006215ec09c86cd08460134018802d10b21dc466d82710bd626743328551087e00cc4fe88530d9e215a026c03100921c7c0168867002e1dd466d85f10b46190442a40498092005c3a440498092333401840498e0e04d4029802d0f6e15cc66d8d2b0f6901062368c9c807711b4138899c8067336c2f885e70b6209c41c58509059604341938d588033006401e83f11b2e0a0c64840318076000c01680410066015400b80570e721cbc37f8715071600c42198737094234e4398869f0cea19b431585e70cca00e405087330e5203fc6f1851f02d900c6020802d006600ec02b87390ae6005c37f872f00aa361419e8725072a1cb4399846d006234e43984033806636141ca803300920a7c2c1836b008a013458b80b300b23b8c4584059862a0c4427c826e809b00cc1b58395007601042118049053e285424a854701fa0c54771403380b201741b3804d053e005c58b8015170210cc020803b075e019c2c380330302034c3cf406780ce2d446ea82c680cf1e3c000882e80bb01640268c95162e)) (q (ReplayFast.packedGroup 3 0x7600384e88037001c3d3400b867a0272000c0d506ce342c000801501f5000601c8000800f002c01480070866006c01a8ba5002a018410f8a69155e2e540828017199a1d2c01e8cb313e630fa00dc007005202fc03e80250e8a015c00d801500c228244ed801713be041426e401b8052001c05f802500fa1d1402b84330112008c05d80470052001c2198035005e02fc15f80ed0061002e01480070866009c1128229002a00a4003843300163a52008c01900620b0415980231bee006a003c157000e00a4008822904e6007c04180ae8023001c114801103d5001e0ce8035000e0074017802b857e0a8c018401d833a) (q (ReplayFast.packedGroup 2 0xdac00d801d172900160008003002a00d41b5801c8003001400080e4800b00140008011005d001600080e3002e0004065802d002a02c40108035005e137c00480070009002600980d509fe00dc51983450066003c00680748003000400c801f06d60d9c0b08d9b045200540058e6b15720022003c007048d) (ReplayFast.packedGroup 1 0x333400180010866000c000836b00a2038a001c00501c600040018015006a007400a8035000a00bc01584fe800b00140008003193e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18582 : (runProg 6 (evenMask 217) (s18582,get4 s18582 0) p18582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h94 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1179 u88 88),Z6776,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2596 49),(R (R Z7637 u92 92) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3642⟩,⟨⟨(R u102 Z282 102),(R Z5636 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7031,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7845,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3879⟩,⟨⟨Z669,(R Z6103 u74 74),Z669,Z669⟩,⟨Z2083,(R (R Z7212 u24 24) u88 88),Z2083,Z2083⟩,(R Z3122 u92 92),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨Z979,(R Z6455 u92 92),Z979,Z979⟩,⟨(R Z2347 u111 111),(R (R Z7498 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3294 127),Z5121⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5402 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),Z6814,(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨(R u36 Z2664 36),(R Z7683 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3701⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5735 u106 106) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1737 u38 38),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2977,Z4168⟩,⟨⟨(R u15 Z731 15),(R (R Z6178 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2143,Z7256,Z2143,Z2143⟩,Z3177,(R Z4811 u72 72)⟩,⟨⟨Z1025,Z6550,Z1025,Z1025⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3395,(R Z5191 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5456 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,Z6874,Z1401,Z1401⟩,⟨(R u113 Z2731 113),(R Z7723 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5841 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u36 Z1833 36),(R (R Z7127 u74 74) u94 94),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u63 Z3025 63),Z4512⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6255,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2198,(R (R Z7307 u24 24) u88 88),Z2198,Z2198⟩,(R Z3226 u94 94),(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨Z1075,Z6619,Z1075,Z1075⟩,⟨(R u113 Z2526 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491,(R Z5244 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5493 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1502,(R (R Z6949 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u102 Z2798 102),Z7782,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3832⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z6019,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7169 u74 74),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3092,(R Z4656 u106 106)⟩,⟨⟨Z922,(R (R Z6366 u24 24) u88 88),Z922,Z922⟩,⟨(R u36 Z2250 36),Z7361,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3253 127),Z5082⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R Z6738 u74 74),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u49 Z2546 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3585,(R Z5296 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1256 u26 26),(R (R (R Z6795 u24 24) u88 88) u94 94),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2622 113),(R Z7647 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3651⟩,⟨⟨(R u102 Z293 102),(R Z5656 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1630 u24 24),(R Z7043 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2940 113),Z7851,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3883⟩,⟨⟨Z690,(R (R Z6123 u74 74) u92 92),Z690,Z690⟩,⟨Z2107,Z7221,Z2107,Z2107⟩,(R u63 Z3127 63),(R Z4771 u72 72)⟩,⟨⟨Z986,(R Z6475 u92 92),Z986,Z986⟩,⟨Z2358,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2358,Z2358⟩,Z3317,(R Z5135 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5409 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R Z6824 u92 92),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨Z2682,(R Z7692 u94 94),Z2682,Z2682⟩,Z3719⟩,⟨⟨(R u1 Z414 1),Z5741,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1791,(R (R (R Z7089 u24 24) u74 74) u88 88),Z1791,Z1791⟩,(R Z2990 u26 26),Z4188⟩,⟨⟨(R u79 Z747 79),Z6198,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2147,Z7264,Z2147,Z2147⟩,Z3195,(R Z4838 u72 72)⟩,⟨⟨Z1052,Z6558,Z1052,Z1052⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3415,Z5197⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5461 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1452,Z6882,Z1452,Z1452⟩,⟨(R u113 Z2744 113),Z7740,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3794⟩,⟨⟨(R u15 Z531 15),(R Z5852 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1871,(R Z7134 u74 74),Z1871,Z1871⟩,(R u127 Z3050 127),(R Z4528 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6287,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2218,(R (R Z7314 u24 24) u88 88),Z2218,Z2218⟩,(R u63 Z3232 63),Z5058⟩,⟨⟨Z1083,Z6667,Z1083,Z1083⟩,⟨(R u113 Z2530 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517,Z5257⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5508,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1509,(R (R Z6956 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u63 Z2808 63),Z7793,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3854⟩,⟨⟨(R u15 Z621 15),Z6042,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7184,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3097,Z4676⟩,⟨⟨Z950,(R (R Z6378 u24 24) u88 88),Z950,Z950⟩,⟨(R u76 Z2278 76),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3259 127),Z5087⟩,⟨⟨(R Z1127 u94 94),(R Z6747 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u49 Z2550 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3614,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1264 90),(R (R Z6801 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2633 113),(R Z7655 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3663⟩,⟨⟨(R u15 Z309 15),(R (R Z5690 u106 106) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7050 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2952 113),(R Z4008 u72 72)⟩,⟨⟨Z706,(R Z6135 u74 74),Z706,Z706⟩,⟨(R Z2131 u106 106),(R Z7228 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3152 127),(R Z4782 u72 72)⟩,⟨⟨Z1006,(R Z6494 u94 94),Z1006,Z1006⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R (R Z7507 u24 24) u88 88) u92 92),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3325,(R Z5145 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,(R Z6836 u94 94),Z1349,Z1349⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7699 u94 94),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3735⟩,⟨⟨(R u65 Z447 65),Z5752,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1817 u103 103),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u90 Z2998 90),Z4365⟩,⟨⟨(R u79 Z752 79),Z6210,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2152,Z7282,Z2152,Z2152⟩,Z3208,(R Z4853 u72 72)⟩,⟨⟨Z1059,Z6566,Z1059,Z1059⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z7526 u24 24) u88 88),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3456,Z5207⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5482 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1471,(R (R Z6903 u24 24) u88 88),Z1471,Z1471⟩,⟨Z2764,Z7758,Z2764,Z2764⟩,Z3816⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5963,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1896 u38 38),(R Z7142 u74 74),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3061 127),Z4552⟩,⟨⟨Z887,Z6311,Z887,Z887⟩,⟨(R Z2236 u111 111),(R (R Z7319 u24 24) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3238 63),(R Z5066 u106 106)⟩,⟨⟨Z1093,Z6683,Z1093,Z1093⟩,⟨(R u113 Z2534 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536,(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5597,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1516,(R Z6980 u92 92),Z1516,Z1516⟩,⟨(R u63 Z2820 63),Z7834,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3861⟩,⟨⟨(R u79 Z646 79),(R Z6059 u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3108,(R Z4700 u120 120)⟩,⟨⟨Z966,(R (R Z6390 u24 24) u88 88),Z966,Z966⟩,⟨Z2318,(R (R Z7409 u24 24) u88 88),Z2318,Z2318⟩,(R u63 Z3265 63),(R Z5094 u103 103)⟩,⟨⟨(R Z1150 u24 24),Z6758,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2570 113),Z7601,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3618,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5397 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1273,(R (R Z6805 u24 24) u88 88),Z1273,Z1273⟩,⟨Z2645,(R Z7676 u92 92),Z2645,Z2645⟩,Z3680⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5725 u103 103) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7062 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2958 113),Z4144⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z6155 u74 74),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z2138,Z7251,Z2138,Z2138⟩,(R u127 Z3163 127),(R Z4801 u72 72)⟩,⟨⟨(R Z1020 u92 92),Z6535,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u112 Z2378 112),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3378,(R (R Z5175 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1389 u92 92),Z6847,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2706 49),(R Z7718 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3746⟩,⟨⟨(R Z455 u74 74),(R (R Z5822 u103 103) u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u36 Z1826 36),(R (R Z7113 u74 74) u92 92),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u90 Z3009 90),Z4468⟩,⟨⟨(R u15 Z766 15),Z6223,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2156,Z7289,Z2156,Z2156⟩,Z3217,(R Z4858 u72 72)⟩,⟨⟨Z1070,Z6595,Z1070,Z1070⟩,⟨(R u49 Z2512 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3463,Z5235⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5487 u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1495 u94 94),(R (R Z6932 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2788,Z7765,Z2788,Z2788⟩,Z3828⟩,⟨⟨(R u76 Z600 76),Z5991,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1923 u103 103),(R Z7162 u74 74),(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3085,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u90 Z904 90),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2241 u111 111),(R Z7333 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3248 127),Z5075⟩,⟨⟨Z1108,Z6705,Z1108,Z1108⟩,⟨(R u49 Z2542 49),(R (R Z7558 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3561,(R (R Z5289 u103 103) u120 120)⟩⟩,⟨⟨⟨Z249,(R (R Z5625 u103 103) u106 106),Z249,Z249⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7004,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2850 127),Z7840,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩,⟨⟨(R u79 Z657 79),Z6087,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1975 102),(R (R Z7207 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3118,Z4732⟩,⟨⟨Z972,(R (R Z6399 u24 24) u88 88),Z972,Z972⟩,⟨(R Z2342 u111 111),(R (R Z7491 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3271 63),Z5101⟩,⟨⟨Z1168,Z6763,Z1168,Z1168⟩,⟨(R u113 Z2575 113),Z7620,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3635,Z5341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5356 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1180 u88 88),(R (R Z6779 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2598 49),(R (R Z7640 u92 92) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644⟩,⟨⟨(R u102 Z283 102),(R Z5637 u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7033,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2920 49),Z7847,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩,⟨⟨Z671,(R Z6107 u74 74),Z671,Z671⟩,⟨Z2084,(R (R Z7213 u24 24) u88 88),Z2084,Z2084⟩,(R Z3123 u92 92),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨Z980,(R Z6459 u92 92),Z980,Z980⟩,⟨Z2348,(R (R Z7499 u24 24) u88 88),Z2348,Z2348⟩,(R u127 (R u112 Z3296 112) 127),Z5125⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5405 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z6815,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u36 Z2666 36),(R Z7685 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3703⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5736 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2979,Z4172⟩,⟨⟨(R u15 Z732 15),(R (R Z6179 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2144,Z7260,Z2144,Z2144⟩,Z3185,(R Z4812 u72 72)⟩,⟨⟨Z1046,Z6551,Z1046,Z1046⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3397,Z5192⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5457 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1403,Z6875,Z1403,Z1403⟩,⟨(R u113 Z2733 113),(R Z7724 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3769⟩,⟨⟨(R Z484 u26 26),(R (R Z5844 u106 106) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1834 36),(R Z7128 u74 74),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u63 Z3037 63),(R Z4524 u103 103)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6275,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2212,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2212,Z2212⟩,(R Z3227 u94 94),(R (R Z4887 u72 72) u106 106)⟩,⟨⟨Z1076,Z6623,Z1076,Z1076⟩,⟨(R u113 Z2527 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3493,Z5247⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5500 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1503,(R (R Z6950 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u102 Z2799 102),Z7783,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3842⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),Z6023,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92)⟩,⟨(R u102 Z1957 102),(R Z7171 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3094,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨Z935,(R (R Z6367 u24 24) u88 88),Z935,Z935⟩,⟨(R u36 Z2256 36),Z7387,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3254 127),Z5083⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z6739 u74 74),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591,(R Z5297 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5366 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1259 u26 26),(R (R Z6796 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2623 113),(R Z7648 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3652⟩,⟨⟨(R Z294 u72 72),(R Z5660 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1631 u24 24),(R Z7047 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2943 113),Z3885⟩,⟨⟨Z691,(R (R Z6127 u74 74) u94 94),Z691,Z691⟩,⟨Z2108,Z7223,Z2108,Z2108⟩,(R u63 Z3128 63),(R Z4773 u72 72)⟩,⟨⟨Z990,(R Z6479 u92 92),Z990,Z990⟩,⟨Z2367,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2367,Z2367⟩,Z3318,Z5136⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5415 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R Z6826 u92 92),Z1341,Z1341⟩,⟨Z2688,(R Z7693 u94 94),Z2688,Z2688⟩,Z3722⟩,⟨⟨(R u1 Z415 1),(R Z5744 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z7090 u24 24) u74 74) u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R Z2991 u26 26),(R Z4288 u106 106)⟩,⟨⟨(R u79 Z748 79),Z6199,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2149,Z7278,Z2149,Z2149⟩,Z3196,(R (R Z4842 u72 72) u106 106)⟩,⟨⟨Z1053,Z6559,Z1053,Z1053⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7522 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417,(R Z5201 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1453,(R (R (R Z6887 u24 24) u74 74) u88 88),Z1453,Z1453⟩,⟨(R u113 Z2745 113),Z7755,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3810⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5860 u120 120),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1892 u38 38),(R Z7135 u74 74),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3051 127),Z4532⟩,⟨⟨Z864,(R (R Z6294 u24 24) u88 88),Z864,Z864⟩,⟨Z2219,(R (R Z7316 u24 24) u88 88),Z2219,Z2219⟩,(R u63 Z3233 63),Z5060⟩,⟨⟨Z1084,Z6670,Z1084,Z1084⟩,⟨(R u113 Z2531 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5587,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1510,(R (R Z6957 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u63 Z2811 63),Z7795,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3858⟩,⟨⟨(R u15 Z622 15),Z6043,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7186,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3099,(R Z4684 u120 120)⟩,⟨⟨Z952,(R (R Z6383 u24 24) u88 88),Z952,Z952⟩,⟨(R u112 (R u76 Z2287 76) 112),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,(R u127 Z3261 127),Z5089⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R (R Z6750 u24 24) u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u49 Z2551 49),(R Z7572 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3615,(R Z5310 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1265 90),(R (R Z6802 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2634 113),(R Z7665 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨(R u15 Z320 15),(R Z5691 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7052 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2953 113),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),(R Z6139 u74 74),(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨(R Z2133 u106 106),(R Z7233 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3153 127),(R Z4784 u72 72)⟩,⟨⟨Z1012,(R Z6495 u94 94),Z1012,Z1012⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R (R Z7508 u24 24) u88 88) u92 92),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3372,Z5146⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5435 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1364,Z6842,Z1364,Z1364⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z7700 u94 94),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3739⟩,⟨⟨(R u65 Z449 65),(R (R Z5818 u103 103) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1820 36),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z3002,Z4367⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z6215,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z2153,Z7283,Z2153,Z2153⟩,Z3209,(R Z4854 u72 72)⟩,⟨⟨Z1063,Z6571,Z1063,Z1063⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R (R Z7527 u24 24) u88 88),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,Z3458,Z5209⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5483 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1490,(R Z6906 u94 94),Z1490,Z1490⟩,⟨Z2768,Z7761,Z2768,Z2768⟩,Z3817⟩,⟨⟨(R u79 Z550 79),(R (R Z5974 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1897,(R Z7159 u74 74),Z1897,Z1897⟩,(R u127 Z3062 127),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R Z888 u26 26),Z6335,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2237 u111 111),(R Z7320 u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u63 Z3241 63),(R Z5070 u120 120)⟩,⟨⟨Z1094,Z6691,Z1094,Z1094⟩,⟨(R u113 Z2537 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3553,Z5266⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5601 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1520,Z6992,Z1520,Z1520⟩,⟨(R u63 Z2823 63),Z7835,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3862⟩,⟨⟨(R u79 Z647 79),Z6062,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3109,Z4704⟩,⟨⟨Z967,(R (R Z6394 u24 24) u88 88),Z967,Z967⟩,⟨Z2327,Z7479,Z2327,Z2327⟩,(R u63 Z3266 63),(R Z5095 u106 106)⟩,⟨⟨(R Z1153 u24 24),Z6759,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2571 113),Z7602,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3619,(R Z5320 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5398 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1280,Z6809,Z1280,Z1280⟩,⟨Z2647,(R Z7677 u92 92),Z2647,Z2647⟩,Z3683⟩,⟨⟨(R Z374 u24 24),(R Z5727 u103 103),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7065 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2965,Z4148⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),(R Z6159 u74 74),(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨Z2140,Z7252,Z2140,Z2140⟩,(R u127 Z3164 127),(R (R Z4805 u72 72) u103 103)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z6539,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2382 102),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3380,(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5446 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1390 u92 92),Z6855,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2707 49),(R Z7719 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3749⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5823 u103 103),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u36 Z1827 36),(R (R Z7114 u74 74) u92 92),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z3012 u106 106),(R Z4484 u103 103)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6226,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2189,Z7290,Z2189,Z2189⟩,Z3220,(R (R (R Z4876 u72 72) u103 103) u106 106)⟩,⟨⟨Z1071,Z6607,Z1071,Z1071⟩,⟨(R u49 Z2518 49),(R (R Z7531 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3465,Z5236⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5488 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1496 u94 94),(R Z6935 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2789 102),Z7766,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3829⟩,⟨⟨(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),Z5999,(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7164 u74 74),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3086,(R Z4644 u103 103)⟩,⟨⟨(R u90 Z905 90),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2242,(R Z7341 u92 92),Z2242,Z2242⟩,(R u127 Z3249 127),Z5077⟩,⟨⟨Z1109,(R (R Z6717 u24 24) u88 88),Z1109,Z1109⟩,⟨(R u49 Z2543 49),(R (R Z7559 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572,(R Z5290 u103 103)⟩⟩,⟨⟨⟨Z258,(R Z5626 u103 103),Z258,Z258⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7006,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7841,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3873⟩,⟨⟨(R u79 Z658 79),Z6091,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1999 u40 40),(R (R Z7209 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3119 u92 92),(R Z4752 u72 72)⟩,⟨⟨Z973,Z6411,Z973,Z973⟩,⟨(R Z2343 u111 111),(R (R Z7495 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3273 63),Z5115⟩,⟨⟨Z1174,(R (R Z6765 u24 24) u88 88),Z1174,Z1174⟩,⟨(R u113 Z2576 113),Z7623,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3637,(R Z5345 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5360 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,(R (R Z6793 u24 24) u88 88),Z1181,Z1181⟩,⟨(R u49 Z2610 49),(R Z7643 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645⟩,⟨⟨(R u102 Z291 102),(R Z5640 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1606,(R Z7037 u74 74),Z1606,Z1606⟩,⟨(R u49 Z2921 49),Z7848,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨Z688,(R (R (R Z6114 u24 24) u74 74) u88 88),Z688,Z688⟩,⟨Z2104,(R (R Z7214 u24 24) u88 88),Z2104,Z2104⟩,Z3124,(R Z4768 u72 72)⟩,⟨⟨Z984,(R Z6463 u92 92),Z984,Z984⟩,⟨Z2354,(R (R Z7500 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3297 127),Z5127⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5406,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R Z6819 u92 92),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨(R u36 Z2667 36),(R Z7688 u94 94),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3716⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5737 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1765,(R (R (R Z7085 u24 24) u74 74) u88 88),Z1765,Z1765⟩,(R Z2988 u26 26),(R Z4180 u120 120)⟩,⟨⟨(R u15 Z735 15),Z6194,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2145,Z7261,Z2145,Z2145⟩,Z3186,(R Z4827 u72 72)⟩,⟨⟨Z1048,Z6554,Z1048,Z1048⟩,⟨(R u112 Z2390 112),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3399,Z5193⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1412,Z6877,Z1412,Z1412⟩,⟨(R u113 Z2739 113),(R Z7727 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3771⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5850 u106 106) u120 120),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u36 Z1838 36),(R Z7131 u74 74),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u127 Z3045 127),(R Z4525 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6279,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2214,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2214,Z2214⟩,(R Z3228 u94 94),(R (R Z4901 u72 72) u120 120)⟩,⟨⟨Z1081,Z6659,Z1081,Z1081⟩,⟨(R u113 Z2528 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495,(R Z5255 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5506 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1504,(R (R Z6954 u24 24) u88 88),Z1504,Z1504⟩,⟨(R Z2801 u120 120),Z7784,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3847⟩,⟨⟨Z618,(R Z6031 u74 74),Z618,Z618⟩,⟨(R u102 Z1959 102),(R (R Z7174 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3095,(R Z4668 u106 106)⟩,⟨⟨Z948,(R (R Z6370 u24 24) u88 88),Z948,Z948⟩,⟨(R u112 Z2274 112),Z7395,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 Z3256 127),(R Z5085 u120 120)⟩,⟨⟨(R Z1125 u88 88),(R Z6742 u74 74),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u49 Z2548 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3596,(R Z5300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5367,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1260 u26 26),(R (R Z6797 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2624 113),(R Z7649 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3654⟩,⟨⟨Z300,Z5661,Z300,Z300⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z7048 u74 74),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u113 Z2946 113),Z3886⟩,⟨⟨Z694,(R Z6130 u74 74),Z694,Z694⟩,⟨Z2128,Z7224,Z2128,Z2128⟩,(R u63 Z3140 63),(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z999,(R Z6483 u92 92),Z999,Z999⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3320,Z5137⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5416 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1343,(R Z6829 u94 94),Z1343,Z1343⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7694 u94 94),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3724⟩,⟨⟨(R u1 Z423 1),(R Z5750 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2992,Z4292⟩,⟨⟨(R u79 Z749 79),Z6202,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2150,Z7279,Z2150,Z2150⟩,Z3197,(R (R Z4851 u72 72) u103 103)⟩,⟨⟨Z1057,Z6562,Z1057,Z1057⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7523 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418,(R Z5205 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5463,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1456,(R Z6891 u74 74),Z1456,Z1456⟩,⟨Z2750,Z7756,Z2750,Z2750⟩,Z3813⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5866 u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1893 u38 38),(R Z7136 u74 74),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3056 127),(R Z4544 u120 120)⟩,⟨⟨(R Z885 u26 26),(R (R Z6295 u24 24) u88 88),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2229,(R (R Z7317 u24 24) u88 88),Z2229,Z2229⟩,(R u63 Z3234 63),Z5061⟩,⟨⟨Z1085,Z6675,Z1085,Z1085⟩,⟨(R u113 Z2532 113),(R (R Z7552 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3524,(R Z5261 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5591 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1514,(R (R Z6958 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u63 Z2814 63),Z7816,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3859⟩,⟨⟨(R u15 Z634 15),(R (R Z6046 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z7188 u24 24) u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3100,Z4688⟩,⟨⟨Z964,(R (R Z6386 u24 24) u88 88),Z964,Z964⟩,⟨Z2295,(R (R Z7401 u24 24) u88 88),Z2295,Z2295⟩,(R u127 (R Z3263 u111 111) 127),Z5090⟩,⟨⟨Z1129,Z6754,Z1129,Z1129⟩,⟨(R u113 Z2568 113),(R Z7574 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3616,(R Z5311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5390 u103 103) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1267 90),(R (R Z6803 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2635 113),(R Z7673 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩,⟨⟨(R u79 Z340 79),(R Z5692 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2955 113),(R Z4028 u72 72)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z6147 u74 74),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z2134 u106 106),(R Z7236 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3154 127),(R Z4788 u72 72)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z6503 u94 94),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3375,Z5147⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5440 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1366,Z6844,Z1366,Z1366⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7701 u94 94),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3742⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1821 36),(R (R Z7108 u74 74) u92 92),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u90 Z3004 90),(R Z4444 u106 106)⟩,⟨⟨(R u15 Z760 15),Z6219,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2154,Z7284,Z2154,Z2154⟩,Z3214,(R (R Z4856 u72 72) u120 120)⟩,⟨⟨Z1065,Z6587,Z1065,Z1065⟩,⟨(R u49 Z2509 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460,(R Z5214 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5485 u103 103) u120 120),Z141,Z141⟩,⟨Z1491,Z6912,Z1491,Z1491⟩,⟨(R Z2778 u38 38),Z7762,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3823⟩,⟨⟨(R u79 Z555 79),(R (R Z5975 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1905 102),(R Z7160 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3063 127),(R Z4628 u103 103)⟩,⟨⟨(R Z889 u26 26),Z6343,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2238 u111 111),Z7329,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3244 63),Z5071⟩,⟨⟨Z1095,Z6695,Z1095,Z1095⟩,⟨(R u113 Z2540 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3557,Z5267⟩⟩,⟨⟨⟨Z244,Z5602,Z244,Z244⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6996,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),Z7837,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩,⟨⟨(R u79 Z648 79),Z6063,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1968 102),(R (R Z7205 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3111,Z4708⟩,⟨⟨Z969,(R (R Z6395 u24 24) u88 88),Z969,Z969⟩,⟨Z2328,Z7485,Z2328,Z2328⟩,(R u63 Z3268 63),(R Z5099 u120 120)⟩,⟨⟨(R Z1154 u24 24),Z6760,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2572 113),Z7618,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3620,Z5326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5400 u106 106) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1287,Z6812,Z1287,Z1287⟩,⟨(R u36 Z2653 36),(R Z7679 u92 92),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3686⟩,⟨⟨(R Z375 u40 40),(R (R Z5729 u103 103) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7067 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2968,(R Z4160 u103 103)⟩,⟨⟨(R u15 Z727 15),(R Z6163 u74 74),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2141,Z7254,Z2141,Z2141⟩,(R u127 Z3165 127),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z6546,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u102 Z2383 102),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3392,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5451 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1392 u92 92),Z6870,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2719 49),(R Z7720 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R Z481 u12 12),(R (R Z5829 u103 103) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u36 Z1828 36),(R (R Z7115 u74 74) u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3018,(R Z4488 u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6227,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2192,Z7291,Z2192,Z2192⟩,Z3224,(R (R (R Z4880 u72 72) u103 103) u120 120)⟩,⟨⟨Z1072,Z6611,Z1072,Z1072⟩,⟨(R u49 Z2524 49),(R (R Z7533 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488,(R Z5240 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5491 u106 106) u120 120),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1497 u94 94),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2796 102),Z7767,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3830⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z6011,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7165 u74 74),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3087,(R Z4648 u103 103)⟩,⟨⟨Z913,(R (R Z6362 u24 24) u88 88),Z913,Z913⟩,⟨(R u36 Z2244 36),Z7356,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3250 127),(R Z5080 u103 103)⟩,⟨⟨Z1112,(R Z6731 u74 74),Z1112,Z1112⟩,⟨(R u49 Z2544 49),(R (R Z7560 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575,(R Z5292 u106 106)⟩⟩,⟨⟨⟨Z261,(R (R Z5629 u103 103) u120 120),Z261,Z261⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7027,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7843,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3874⟩,⟨⟨(R u79 Z659 79),Z6095,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2001 u40 40),(R (R Z7210 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3120 u92 92),(R Z4753 u72 72)⟩,⟨⟨Z974,Z6439,Z974,Z974⟩,⟨(R Z2344 u111 111),(R (R Z7496 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3291 127),Z5116⟩,⟨⟨(R Z1176 u88 88),(R Z6767 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2577 113),Z7624,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3639,(R Z5349 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5361,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R (R (R Z6794 u24 24) u88 88) u92 92),Z1235,Z1235⟩,⟨(R u113 Z2621 113),(R Z7646 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3647⟩,⟨⟨(R u102 Z292 102),(R Z5650 u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1629,(R (R (R Z7039 u24 24) u74 74) u88 88),Z1629,Z1629⟩,⟨(R u49 Z2927 49),Z7850,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3882⟩,⟨⟨Z689,(R (R (R Z6115 u24 24) u74 74) u88 88),Z689,Z689⟩,⟨Z2105,Z7218,Z2105,Z2105⟩,(R u63 Z3126 63),(R Z4769 u72 72)⟩,⟨⟨Z985,(R Z6471 u92 92),Z985,Z985⟩,⟨Z2355,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z2355,Z2355⟩,(R u127 (R u112 Z3300 112) 127),(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5407,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R Z6820 u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2669,(R Z7691 u94 94),Z2669,Z2669⟩,Z3718⟩,⟨⟨Z406,(R Z5740 u120 120),Z406,Z406⟩,⟨(R u36 Z1770 36),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2989 u26 26),Z4184⟩,⟨⟨(R u15 Z741 15),Z6195,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2146,Z7262,Z2146,Z2146⟩,Z3194,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨Z1051,Z6555,Z1051,Z1051⟩,⟨(R u102 Z2394 102),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3412,Z5195⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5459,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6878,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2743 113),Z7738,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩,⟨⟨Z512,(R (R Z5851 u106 106) u120 120),Z512,Z512⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z7133 u74 74),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,(R u127 Z3049 127),(R Z4527 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6283,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2217,(R (R Z7310 u24 24) u88 88),Z2217,Z2217⟩,(R Z3229 u94 94),Z5057⟩,⟨⟨Z1082,Z6663,Z1082,Z1082⟩,⟨(R u113 Z2529 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496,Z5256⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5507 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1508,(R (R Z6955 u24 24) u88 88),Z1508,Z1508⟩,⟨Z2806,Z7791,Z2806,Z2806⟩,Z3848⟩,⟨⟨(R u15 Z619 15),Z6034,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1960 102),Z7178,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3096,(R Z4672 u106 106)⟩,⟨⟨Z949,(R (R Z6371 u24 24) u88 88),Z949,Z949⟩,⟨(R u112 (R u76 Z2275 76) 112),(R (R Z7398 u24 24) u88 88),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,(R u127 Z3257 127),Z5086⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z6745 u74 74),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613,(R Z5304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5370 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1262 90),(R (R Z6800 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2632 113),(R Z7651 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩,⟨⟨(R u15 Z308 15),Z5662,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7049 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2947 113),(R Z3991 u72 72)⟩,⟨⟨Z695,(R Z6131 u74 74),Z695,Z695⟩,⟨(R Z2130 u106 106),(R (R Z7227 u92 92) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3151 127),(R (R Z4781 u72 72) u120 120)⟩,⟨⟨Z1000,(R Z6487 u92 92),Z1000,Z1000⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z7506 u24 24) u88 88) u92 92),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3324,(R Z5141 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5417,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1344,(R Z6830 u94 94),Z1344,Z1344⟩,⟨(R Z2695 u120 120),(R Z7696 u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3733⟩,⟨⟨(R u65 Z446 65),(R Z5751 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z7092 u24 24) u74 74) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u90 Z2995 90),(R Z4303 u120 120)⟩,⟨⟨(R u79 Z751 79),Z6203,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2151,Z7280,Z2151,Z2151⟩,Z3200,(R (R Z4852 u72 72) u106 106)⟩,⟨⟨Z1058,Z6563,Z1058,Z1058⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z7525 u24 24) u88 88),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3420,Z5206⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5481 u103 103) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1470,Z6902,Z1470,Z1470⟩,⟨Z2753,Z7757,Z2753,Z2753⟩,Z3814⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5959 u74 74),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1894 u38 38),(R Z7141 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3057 127),Z4548⟩,⟨⟨(R Z886 u26 26),Z6310,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2231,(R (R Z7318 u24 24) u88 88),Z2231,Z2231⟩,(R u63 Z3237 63),Z5062⟩,⟨⟨Z1086,Z6679,Z1086,Z1086⟩,⟨(R u113 Z2533 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3525,Z5262⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5592,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1515,(R Z6979 u92 92),Z1515,Z1515⟩,⟨(R u63 Z2815 63),Z7833,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩,⟨⟨(R u79 Z645 79),(R (R Z6047 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z7202 u24 24) u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3105,Z4692⟩,⟨⟨Z965,(R (R Z6387 u24 24) u88 88),Z965,Z965⟩,⟨Z2300,(R (R Z7408 u24 24) u88 88),Z2300,Z2300⟩,Z3264,Z5091⟩,⟨⟨Z1141,Z6755,Z1141,Z1141⟩,⟨(R u113 Z2569 113),(R Z7575 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3617,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5394 u103 103) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1268 90),(R (R Z6804 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2636 113),(R Z7674 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3670⟩,⟨⟨(R u79 Z343 79),(R Z5706 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7058 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2956 113),(R Z4048 u72 72)⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),(R Z6151 u74 74),(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨Z2135,Z7248,Z2135,Z2135⟩,(R u127 Z3162 127),(R (R Z4796 u72 72) u120 120)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z6519 u94 94),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u112 Z2377 112),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3376,(R (R Z5165 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1388 u92 92),Z6845,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2700,(R Z7702 u94 94),Z2700,Z2700⟩,Z3745⟩,⟨⟨(R u65 Z452 65),(R (R Z5821 u103 103) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1822 36),(R (R Z7112 u74 74) u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u90 Z3006 90),Z4452⟩,⟨⟨(R u15 Z761 15),Z6222,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2155,Z7287,Z2155,Z2155⟩,Z3215,(R Z4857 u72 72)⟩,⟨⟨Z1069,Z6591,Z1069,Z1069⟩,⟨(R u49 Z2511 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3462,Z5221⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5486 u103 103),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1494 u94 94),Z6916,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u102 Z2787 102),Z7763,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3826⟩,⟨⟨(R u79 Z557 79),(R Z5983 u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1906 102),(R Z7161 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3071,(R Z4632 u103 103)⟩,⟨⟨(R u90 Z901 90),(R (R Z6350 u24 24) u88 88),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z2240 u111 111),(R (R Z7332 u92 92) u94 94),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3247 63),Z5072⟩,⟨⟨Z1096,Z6703,Z1096,Z1096⟩,⟨Z2541,(R (R Z7557 u24 24) u88 88),Z2541,Z2541⟩,Z3560,(R (R Z5285 u103 103) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5605 u120 120),Z247,Z247⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6998,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),Z7839,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩,⟨⟨(R u79 Z656 79),Z6071,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1969 102),(R (R Z7206 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3114,(R Z4728 u120 120)⟩,⟨⟨Z970,(R (R Z6398 u24 24) u88 88),Z970,Z970⟩,⟨Z2339,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2339,Z2339⟩,(R u63 Z3269 63),Z5100⟩,⟨⟨Z1167,Z6761,Z1167,Z1167⟩,⟨(R u113 Z2574 113),Z7619,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3632,Z5340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5401 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1323 90),Z6813,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u36 Z2661 36),(R Z7682 u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3697⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5732 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1712,(R (R (R Z7068 u24 24) u74 74) u88 88),Z1712,Z1712⟩,Z2976,(R Z4164 u106 106)⟩,⟨⟨(R u15 Z728 15),Z6174,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2142,Z7255,Z2142,Z2142⟩,(R u127 Z3166 127),(R (R Z4810 u72 72) u120 120)⟩,⟨⟨Z1023,Z6547,Z1023,Z1023⟩,⟨Z2384,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2384,Z2384⟩,Z3394,(R Z5190 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5453,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,Z6873,Z1399,Z1399⟩,⟨(R u113 Z2727 113),(R Z7722 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3763⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z5840 u106 106) u120 120),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u36 Z1832 36),(R (R Z7117 u74 74) u92 92),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u63 Z3024 63),Z4492⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6238 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2193,Z7292,Z2193,Z2193⟩,(R Z3225 u94 94),(R (R Z4883 u72 72) u106 106)⟩,⟨⟨Z1074,Z6615,Z1074,Z1074⟩,⟨(R u113 Z2525 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489,Z5241⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5492 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1499,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1499,Z1499⟩,⟨Z2797,Z7768,Z2797,Z2797⟩,Z3831⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),Z6015,(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7167 u74 74),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3091,(R Z4652 u106 106)⟩,⟨⟨Z917,(R (R Z6363 u24 24) u88 88),Z917,Z917⟩,⟨Z2245,Z7359,Z2245,Z2245⟩,(R u127 Z3252 127),(R Z5081 u106 106)⟩,⟨⟨Z1121,(R (R (R Z6734 u24 24) u74 74) u88 88),Z1121,Z1121⟩,⟨(R u49 Z2545 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3579,(R (R Z5295 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5635 u106 106) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7028,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7844,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3875⟩,⟨⟨(R u79 Z660 79),(R Z6102 u74 74),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2002 u40 40),(R (R Z7211 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3121 u92 92),(R Z4757 u72 72)⟩,⟨⟨Z978,(R Z6454 u92 92),Z978,Z978⟩,⟨(R Z2345 u111 111),(R (R Z7497 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 (R u112 Z3293 112) 127),(R Z5120 u106 106)⟩,⟨⟨(R Z1177 u88 88),Z6775,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2595 49),Z7627,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3641,Z5350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18582 ok18582)
