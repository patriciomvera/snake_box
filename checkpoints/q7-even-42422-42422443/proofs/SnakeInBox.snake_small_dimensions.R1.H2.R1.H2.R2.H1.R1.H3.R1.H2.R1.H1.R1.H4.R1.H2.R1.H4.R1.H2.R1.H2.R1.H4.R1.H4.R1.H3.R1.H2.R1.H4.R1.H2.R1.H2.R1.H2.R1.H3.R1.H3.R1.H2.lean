import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s31439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 8707854098070271393852) (lf 57349)) (node (lf 1237135) (lf 9150269686876188377104) (lf 1237135) (lf 1237135)) (node (lf 15906463885) (lf 8043744285419708792884) (lf 15906463885) (lf 15906463885)) (node (lf 62129722662957) (lf 7231754255613330292744) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981793255562) (lf 810731499300421656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426915254355) (lf 8855446079352376918102) (lf 65426915254355) (lf 65426915254355)) (node (lf 2072819) (lf 7969660049559096819724) (lf 2072819) (lf 2072819))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 10134659219) (lf 10134659219)) (node (lf 100617260679318) (lf 783712100156801052) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555816989) (lf 1004396185324437524) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227422780) (lf 909808493555810324) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 720660063086346376) (lf 1135006070465912884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 1080966172666970156) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 122610042732600) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8707755008982864412714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8707908148962381332554) (lf 1204363)) (node (lf 1319065) (lf 1116971880478507024) (lf 1319065) (lf 1319065)) (node (lf 16040714443) (lf 1008906378532159542) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 9150368770466037219352) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571222) (lf 14965792824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7748434228663000907788) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931263069331460) (lf 1134996726765027356) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064487979) (lf 7896017197248293535772) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 990873288258060308) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 8117540251321749930004) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1008908582051905594) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 1080983764853276716) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 1004413780731969604) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 8560172053591711318066) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 9150422809263519252496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470404365078690807826) (lf 9150593969139103825978) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1657386792662171752) (lf 891787497708126216) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 107212047745040) (lf 9731956875) (lf 9731956875)) (node (lf 32439284424723) (lf 9150404799263056248856) (lf 32439284424723) (lf 32439284424723)) (node (lf 12691900403601495359512) (lf 1004411577682149384) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872528070710259417144) (lf 8560136003903971360780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 123151745310764) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 8043708243428550230044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827023) (lf 1004421475300212774) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 990883183661088806) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 1008919579315667022) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 927837185985019950) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 1044943972181205062) (lf 7584161895) (lf 7584161895)) (node (lf 3260709) (lf 945863679390810168) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 860217) (lf 9298167898639304491024) (lf 860217) (lf 860217)) (node (lf 14832787605) (lf 1135026961187029064) (lf 14832787605) (lf 14832787605)) (node (lf 7986896979) (lf 8707745983091911983112) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187983) (lf 878287699444989976) (lf 1187983) (lf 1187983)) (node (lf 11363464596172608782356) (lf 8265069170114444247064) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 50033349713947) (lf 122604942196748) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 747678905762365460) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 1008901984982138926) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091067) (lf 837768490630152236) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 1004418177570586674) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 891806189405798442) (lf 17249018081) (lf 17249018081))) (node (node (lf 516129) (lf 1117015865977405536) (lf 516129) (lf 516129)) (node (lf 99740291233317385788735498) (lf 8855274923874838855732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1044957723190165586) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 1044956066809086008) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 8560181070686570725444) (lf 155655)) (node (lf 1318945) (lf 702640711539064848) (lf 1318945) (lf 1318945)) (node (lf 1941725) (lf 9298122882434240004148) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314407980) (lf 8559919828922833928200) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 7315234859) (lf 927825091356885016) (lf 7315234859) (lf 7315234859)) (node (lf 65426781003847) (lf 9298239994716249522262) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072825) (lf 8560036924712169029644) (lf 2072825) (lf 2072825))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 85766739165212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1567305453124927516) (lf 122605479067668) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599021) (lf 1044916484390191124) (lf 16980599021) (lf 16980599021))) (node (node (lf 972865490711134344) (lf 963877534855512118) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630403) (lf 123151745351724) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 129749620613176) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 8707908131370195288106) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 1843407) (lf 8043708257722201391158) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 7231889363602151653384) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 16040452263) (lf 7600869289869380583448) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 127558314950719) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 891789696731381772) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 100066497314860) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 9150395794262824747036) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 1062930883168428052) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 8560054953404329705510) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1117015860944044076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1004421477313478724) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 8707755013380910923826) (lf 3440925) (lf 3440925)))) (node (node (node (lf 882786900221427845) (lf 3490139) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 819750800901554310) (lf 1080943082922901520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16309215443) (lf 1008919572671742024) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 990866690986672136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 7896044216647034552344) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384921) (lf 972852292678778888) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070709319761976) (lf 8560172032700990390284) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12282175639) (lf 136350381572140) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504365) (lf 8855401011470265925660) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738600517664) (lf 1004410480452206634) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153058960071049438) (lf 8560136018197622521894) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 103914654638229) (lf 981902379597906006) (lf 103914654638229) (lf 103914654638229)) (node (lf 57730333745221) (lf 1135002771931070510) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161865) (lf 945866978798223434) (lf 7584161865) (lf 7584161865)) (node (lf 3522857) (lf 1062957271447273528) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1677860873) (lf 3342691) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 6420169582758764707864) (lf 1400875) (lf 1400875)) (node (lf 14832836805) (lf 1117024657037197384) (lf 14832836805) (lf 14832836805)) (node (lf 7718199347) (lf 8707754990291166740488) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 878300893584719896) (lf 10805715085) (lf 10805715085)) (node (lf 12685058197) (lf 8265105198911463276568) (lf 12685058197) (lf 12685058197)) (node (lf 138003542139091) (lf 909804096918732812) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 765693304271880212) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054144109948558278664) (lf 1116999921649516590) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091061) (lf 981883680853491756) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1062947375842844722) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 990885382684344362) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 1135039060579942512) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 963869282075738164) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 1044957723592818776) (lf 16846266603) (lf 16846266603)) (node (lf 3473719) (lf 7748515319844572790844) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 8560280149878373056580) (lf 1138821)) (node (lf 2214797329) (lf 9297861653864642740240) (lf 2214797329) (lf 2214797329)) (node (lf 1062970471896088716) (lf 9298140896832749518900) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 7231790284410349322248) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 4094009357) (lf 1116976278525018136) (lf 4094009357) (lf 4094009357)) (node (lf 103367511432038939215052822) (lf 9298167939321234718810) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039989) (lf 7231889365801174908940) (lf 2039989) (lf 2039989))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 1008892084880769052) (lf 3825655833) (lf 3825655833)) (node (lf 15101305051) (lf 891794096455729172) (lf 15101305051) (lf 15101305051)) (node (lf 17249050861) (lf 7969840197942238478356) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259681833026) (lf 1008919572671741996) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 827461) (lf 1004413780195098684) (lf 827461) (lf 827461)) (node (lf 3178773) (lf 945853783786061874) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 4630585349) (lf 4630585349)) (node (lf 368645) (lf 7896017190651223769104) (lf 368645) (lf 368645)) (node (lf 15101190289) (lf 9150666024534118629430) (lf 15101190289) (lf 15101190289)) (node (lf 16040911023) (lf 8707628889501600137224) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 1433745) (lf 8855247886883911794712) (lf 1433745) (lf 1433745)) (node (lf 48934106505241) (lf 747672311309844488) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 990868890009927692) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190661) (lf 13086818348) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001394393259) (lf 9297996768450533867548) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 1004406082137194534) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 7748434242956652068902) (lf 909407) (lf 909407))) (node (node (lf 51131384569877) (lf 119859854393416) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 1135043453861691436) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 1044957722250641476) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 882808885621522488) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9150512881256066826256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 981902372551442504) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 7305757404690416893960) (lf 16175177961) (lf 16175177961))) (node (node (lf 9346855575561) (lf 927848735286345744) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 927825091357114392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950553) (lf 1044957718224109576) (lf 16711950553) (lf 16711950553)) (node (lf 17249018089) (lf 8707754992490189996044) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 9150566931048665137180) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305049) (lf 1004421475568648234) (lf 15101305049) (lf 15101305049)) (node (lf 8658034801) (lf 8560199068592405823526) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 1135024766928781398) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12101532535098123534344) (lf 9150666020136072118318) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803301) (lf 990902975072010314) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 1044943972181000248) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 7600761203478323494936) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564237461) (lf 8265105228598277226574) (lf 14564237461) (lf 14564237461)) (node (lf 1990867) (lf 8707836055084459556872) (lf 1990867) (lf 1990867))) (node (node (lf 1187977) (lf 927848735823216664) (lf 1187977) (lf 1187977)) (node (lf 65424633258007) (lf 8265123213309972791320) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407790235) (lf 1004421473555382284) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 7231925398996240449556) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107194376) (lf 963877534721294388) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 1135006070465789996) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 122608700391480) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7969840210036866383914) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 6715299469142098378768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1116991671688036404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 7969885255928744820796) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 8560262136579375169606) (lf 1138823)) (node (lf 10805813393) (lf 79169669398544) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339946054) (lf 9150666023434607001652) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 7600842268271616311320) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 9298240000213807661152) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461781422260) (lf 8560054939110678544396) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10182728842672787832836) (lf 1008913529384468508) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120639541) (lf 7895990175650529263644) (lf 8120639541) (lf 8120639541)) (node (lf 16980353243) (lf 945837291984273428) (lf 16980353243) (lf 16980353243)) (node (lf 16980484317) (lf 8560172037099036901396) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361555) (lf 102265520717882) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 1080981565829988396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941733) (lf 1044957721713770556) (lf 1941733) (lf 1941733)) (node (lf 3326229) (lf 8560136024794692288562) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 9150395787665754980368) (lf 1368103) (lf 1368103)) (node (lf 131956429406352) (lf 1116994970222919738) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 7969795155348894924808) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 734170311808974864) (lf 5301739535) (lf 5301739535)) (node (lf 16107552912) (lf 819738699897421848) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769369) (lf 122604673761288) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 7305757406889440149516) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 117660831105068) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109979) (lf 1008892084880998428) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1004411579695415334) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 891803990382542886) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 136352529055816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 8043591159733843034158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 945864779774967878) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1044938474622779448) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 3825524745) (lf 8265123208911926280208) (lf 3825524745) (lf 3825524745)) (node (lf 14564352197) (lf 1135024762163740744) (lf 14564352197) (lf 14564352197)) (node (lf 17248952553) (lf 7305793433487435923464) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971784712) (lf 1080971122617221136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3557187605) (lf 1080947480969412632) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454570648) (lf 747674510333100044) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153058410315186392) (lf 8560280119092047478796) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1253401) (lf 927848737299611694) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 810743593928343596) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005191840) (lf 122607492333618) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 801734195918815274) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519692063694914) (lf 9150404814656219037748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136355080093924) (lf 1004421478253002834) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457327) (lf 1044946171204288568) (lf 3457327) (lf 3457327)))) (node (node (node (lf 83572078723204) (lf 3408241) (lf 83572078723204) (lf 83572078723204)) (node (lf 102816082649227) (lf 8855139800492854706200) (lf 102816082649227) (lf 102816082649227)) (node (lf 1613973) (lf 9150666037728258162766) (lf 1613973) (lf 1613973)) (node (lf 16846315699) (lf 666609714423037964) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1080971123154092056) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 9150593950447406153752) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1044957718492545036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889492573) (lf 8707664924895688933396) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88520954912905) (lf 1080971125033140276) (lf 88520954912905) (lf 88520954912905)) (node (lf 2105505) (lf 1116992771199516716) (lf 2105505) (lf 2105505)) (node (lf 1990891) (lf 122609103093816) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 7305793452179133595690) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 7895891089861657165840) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 8265069185507607035956) (lf 1663117) (lf 1663117)) (node (lf 9224444023324234301610) (lf 6124949611188743929864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 8117540273311982485564) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 8707908141265799938108) (lf 90117)) (node (lf 1826967) (lf 9297843639466133225488) (lf 1826967) (lf 1826967)) (node (lf 1810629) (lf 8265105214304626065460) (lf 1810629) (lf 1810629)) (node (lf 68727060930605) (lf 7305541231908302716936) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578863022218) (lf 819738698689380376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106587159) (lf 9150593984532266614870) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980533429) (lf 6272640659568023879692) (lf 16980533429) (lf 16980533429))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 10403094675) (lf 10403094675)) (node (lf 135252212596902) (lf 810733698323677212) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725718605853) (lf 801722103908155412) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 945837291111645204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7969714099905612644488) (lf 1135014320561684532) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 614467) (lf 113254932742188) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 122610311200824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 8560199070791429079082) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3359055) (lf 8560280160873489334360) (lf 1335435)) (node (lf 15100813465) (lf 1134986279256424464) (lf 15100813465) (lf 15100813465)) (node (lf 13893197967) (lf 1080963973643829302) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3441021) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 6715425574329711493144) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061472918) (lf 122608163479612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113038991888536552793096246) (lf 8560090967907697573900) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665770) (lf 8043591149838238384156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 1004423673115541524) (lf 15101304989) (lf 15101304989)) (node (lf 1056887) (lf 8707908119275567382548) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 1008913531397734458) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 1117012562409111596) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986815079) (lf 945863680263340100) (lf 7986815079) (lf 7986815079)) (node (lf 3522841) (lf 8707746006181656166450) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 927820693310603280) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512451469747699730) (lf 9150666026733141884986) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657395039200723052) (lf 909801896486043656) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 11745222795) (lf 11745222795)) (node (lf 63225878470707) (lf 9297978751853001097240) (lf 63225878470707) (lf 63225878470707)) (node (lf 12691900407449987383320) (lf 909801897895477256) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872528070710259286072) (lf 8707709956493916209164) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5838921751) (lf 123158389325868) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486385306) (lf 8265069172313467502620) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843297) (lf 1044926379995160614) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 1044926379994841126) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 1080977173353726030) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745223) (lf 1008901980485648430) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161893) (lf 1044957722384859206) (lf 7584161893) (lf 7584161893)) (node (lf 3309861) (lf 972885277557686328) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 860169) (lf 9150666003643397701648) (lf 860169) (lf 860169)) (node (lf 1728709) (lf 1080987063388209224) (lf 1728709) (lf 1728709)) (node (lf 7986896947) (lf 7969885227341442498568) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417976457) (lf 89620398571544) (lf 88520417976457) (lf 88520417976457)) (node (lf 103915996995733) (lf 8855364980474223640600) (lf 103915996995733) (lf 103915996995733)) (node (lf 104575551798932480008470554) (lf 882782499154460684) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 6936723450620822208532) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 1008913530592428078) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399665309) (lf 98960878764076) (lf 103916399665309) (lf 103916399665309)) (node (lf 942187) (lf 1004423675128807474) (lf 942187) (lf 942187)) (node (lf 2105593) (lf 909820588183715882) (lf 2105593) (lf 2105593))) (node (node (lf 778273) (lf 1135030262339436640) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 9150422829054728552500) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 1062970465587003448) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 8707755023276515573828) (lf 155659)) (node (lf 2214830105) (lf 8043483056850111528976) (lf 2214830105) (lf 2214830105)) (node (lf 1810573) (lf 8265123228703135580212) (lf 1810573) (lf 1810573)) (node (lf 13429788191944845590572) (lf 8707493781512778776584) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 963853888912719896) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 9298276023513268551766) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582581) (lf 8707610877302113878028) (lf 16980582581) (lf 16980582581))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 927827290380140572) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441861148) (lf 1004406080929234964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599005) (lf 1062930883168108564) (lf 16980599005) (lf 16980599005))) (node (node (lf 972865490711117960) (lf 981884785264377910) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1663171) (lf 131948912115756) (lf 1663171) (lf 1663171)) (node (lf 860261) (lf 129757338239032) (lf 860261) (lf 860261)) (node (lf 3457297) (lf 846774590507515954) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 6862999522521609830416) (lf 1400995) (lf 1400995)) (node (lf 1974479) (lf 8265069186607118663734) (lf 1974479) (lf 1974479)) (node (lf 16040943823) (lf 7305676339897124077576) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537279629) (lf 3359103) (lf 10537279629) (lf 10537279629)) (node (lf 96218744414351) (lf 7896017195049270280216) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 630578720997998600) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 909804095509299212) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 102265520603180) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648923) (lf 9297969746852769595420) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 1062972117538930708) (lf 2072797) (lf 2072797)) (node (lf 1007727) (lf 8707628905994274553894) (lf 1007727) (lf 1007727))) (node (node (lf 18143888187405) (lf 1135014320964337722) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 1135030259721961516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 990899676537126980) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 8707809056576439468082) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652258) (lf 1116971880478736400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 1080977167783411784) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 1044909887320424456) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 878304191582781456) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 8264979098121896673304) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136904298930391) (lf 1004421473286946824) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130793) (lf 8707745985290935238668) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429659287) (lf 136352529055788) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504349) (lf 9150548916650155622428) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 1004411579963850794) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 8707709970787567370278) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914654638221) (lf 1008923977362178134) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166948361) (lf 9150512897748741242926) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 1004418179181199434) (lf 8121032777) (lf 8121032777)) (node (lf 3162411) (lf 909835981346619448) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747504683) (lf 6641530511643681980440) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810649) (lf 1135039055815114824) (lf 1810649) (lf 1810649)) (node (lf 13651140118578511626290) (lf 8117513223126915891208) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1187981) (lf 837759151089598488) (lf 1187981) (lf 1187981)) (node (lf 103366241173652) (lf 8855401009271242670104) (lf 103366241173652) (lf 103366241173652)) (node (lf 138003542139083) (lf 945832893937762316) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 7305676346494193844244) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210772) (lf 1135002774548742190) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 1008905279020367916) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 122608163455032) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 1044928579018096682) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 5756068777307456864272) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 981883680853655604) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 1062968266563772504) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 7969876248729490063420) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 8707854102468317904964) (lf 1204357)) (node (lf 6509830169) (lf 810727101253910544) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 8855446060660679245876) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 7305577260705321746440) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 7315365933) (lf 1134990677302935576) (lf 7315365933) (lf 7315365933)) (node (lf 119311441748167) (lf 9150666044325327929434) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072805) (lf 7305676342096147333132) (lf 2072805) (lf 2072805))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 1080949679992438812) (lf 8120639543) (lf 8120639543)) (node (lf 1810651) (lf 1004411578487455764) (lf 1810651) (lf 1810651)) (node (lf 17249050845) (lf 8560136008302017871892) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959644179) (lf 1116999922186387510) (lf 3959644179) (lf 3959644179)) (node (lf 1459205866317692932) (lf 1080977167783411756) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906709733) (lf 1004418178241675324) (lf 15906709733) (lf 15906709733)) (node (lf 3227925) (lf 972875381952938034) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1409392645) (lf 1409392645)) (node (lf 827437) (lf 8043591143241168617488) (lf 827437) (lf 827437)) (node (lf 1974497) (lf 9298276005921082507318) (lf 1974497) (lf 1974497)) (node (lf 16040714415) (lf 801715504221143048) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3506559) (lf 1140973579) (lf 1140973579)) (node (lf 1974447) (lf 9150395792063801491480) (lf 1974447) (lf 1974447)) (node (lf 66526426882073) (lf 765686709819359240) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781943) (lf 1044912086343680012) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 113260637044780) (lf 10268876933) (lf 10268876933)) (node (lf 138001394393243) (lf 927827290380369948) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 882796792805621798) (lf 794719) (lf 794719)) (node (lf 909375) (lf 8560090982201348735014) (lf 909375) (lf 909375))) (node (node (lf 51131384569869) (lf 123156241842248) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 6862999539014284247086) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1062957271447494724) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 945859281344233528) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 466983) (lf 8265105194513416765456) (lf 466983) (lf 466983)) (node (lf 133605092909203) (lf 1008923970718318664) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175177961) (lf 7969840191345168711688) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1482805) (lf 963853888912949272) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 1062924286098661384) (lf 15101272217) (lf 15101272217)) (node (lf 17249018073) (lf 8117540246923703418892) (lf 17249018073) (lf 17249018073))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 1004423674591936554) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 8560262118987189125158) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 1008926174237950042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101532535098123517960) (lf 819754093060210740) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117024664621465828) (lf 1004423676739420234) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 1062958370958917688) (lf 3359023) (lf 3359023)))) (node (node (node (lf 684626317392527492) (lf 3342701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783114616842) (lf 7895909108658213191704) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1777813) (lf 8265123242996786741326) (lf 1777813) (lf 1777813)) (node (lf 1990835) (lf 8560280116893024223240) (lf 1990835) (lf 1990835))) (node (node (lf 1319057) (lf 963859940656201752) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407855654) (lf 8855419023669752184856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 990868890211549196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 7305712375291212873748) (lf 16846119099) (lf 16846119099))) (node (node (lf 84122774184073) (lf 981891933230809140) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 100060390408236) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 108858027065400) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 8117414162626811232298) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 6862873421732043227152) (lf 1319067) (lf 1319067)) (node (lf 1663173) (lf 1135006070465953844) (lf 1663173) (lf 1663173)) (node (lf 16846250187) (lf 1062977062656868447) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 8560181066288524214332) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 8560280150977884684358) (lf 1204359)) (node (lf 1319069) (lf 963849490866208784) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339945998) (lf 9298239976024551850036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 747672308692598792) (lf 7584211051) (lf 7584211051))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 7895990173451506008088) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8707628891700623392780) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331474) (lf 1080953531236483100) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 6862999529118679597084) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853149) (lf 1004418175557320724) (lf 14832853149) (lf 14832853149)) (node (lf 16980484285) (lf 7453376399873705295892) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 1117010363385823276) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 891820484734795844) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 8707709977384637136946) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 3691372583) (lf 9297969740255699828752) (lf 3691372583) (lf 3691372583)) (node (lf 1728595) (lf 1135009369000837178) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 8560090965708674318344) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 882780300131205128) (lf 66526426767385) (lf 66526426767385)) (node (lf 66528440295513) (lf 7748479264659274694668) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6641530511650192507012) (lf 119857706909740) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260044443) (lf 1080949679992668188) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 909818390569893926) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 909818389160460326) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 138549404860488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 8264952088618760306734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 972886377539240006) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1062952873400696888) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 7046897703) (lf 9298140877041540218896) (lf 7046897703) (lf 7046897703)) (node (lf 1777875) (lf 1008926169741606984) (lf 1777875) (lf 1777875)) (node (lf 1974505) (lf 7969876220142187741192) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971768328) (lf 1116999919636250640) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4094107701) (lf 1116976278525247512) (lf 4094107701) (lf 4094107701)) (node (lf 1794139) (lf 765688908842614796) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 8707854071681992327180) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 963865988708352046) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570745373) (lf 95662343831596) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 882803389875388466) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 7748434245155675324458) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 837768491569725492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355549880550) (lf 990907373118521426) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506479) (lf 1044950569250865208) (lf 3506479) (lf 3506479)))) (node (node (node (lf 83572548509830) (lf 3441009) (lf 83572548509830) (lf 83572548509830)) (node (lf 129204361715851) (lf 9150287705672744402968) (lf 129204361715851) (lf 129204361715851)) (node (lf 990910679371776148) (lf 8265123247394833252438) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16309182643) (lf 7231790286609372577804) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 1116999920173121560) (lf 5570224147) (lf 5570224147)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 846758097833099284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 119307817394325) (lf 1116991674574110772) (lf 119307817394325) (lf 119307817394325)) (node (lf 17181409440) (lf 1135007169977434156) (lf 17181409440) (lf 17181409440)) (node (lf 1925315) (lf 115455096930360) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 8560172049193664806954) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 8043465042451602014224) (lf 1269911) (lf 1269911)) (node (lf 14832722117) (lf 8855364995867386429492) (lf 14832722117) (lf 14832722117)) (node (lf 1941613) (lf 6272523563778688778248) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8560262131081817030716) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 7969885260326791331908) (lf 155653)) (node (lf 1826959) (lf 702640709660016656) (lf 1826959) (lf 1826959)) (node (lf 1941701) (lf 8855401024664405458996) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314408036) (lf 7969624018563054534664) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3539315) (lf 5033385995) (lf 5033385995)) (node (lf 4094009387) (lf 837753097467297816) (lf 4094009387) (lf 4094009387)) (node (lf 65426915254343) (lf 9298167937122211463254) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990837) (lf 747674507715854348) (lf 1990837) (lf 1990837))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 12013707411) (lf 12013707411)) (node (lf 135252212596886) (lf 819740897712635932) (lf 135252212596886) (lf 135252212596886)) (node (lf 68725987057693) (lf 1004400583371014164) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050138345532) (lf 972858889278521364) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 972865490711134356) (lf 837769597188259894) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 680003) (lf 117653516124204) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 127550328922168) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 8707836073776157229098) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3408207) (lf 8707908156658962727000) (lf 1597579)) (node (lf 1319057) (lf 6641611572038928285712) (lf 1319057) (lf 1319057)) (node (lf 16040714439) (lf 1116992771199664182) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 765686707202113544) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 6862999526919656341528) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 122609640030271) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 846753699786588172) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190675) (lf 95668450738220) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 8264952078723155656732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 1044916484390510612) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 765703199876530214) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 1080966176089964602) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1135026961187029036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 7748524321546269409330) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427527) (lf 963849490866438160) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512453668770955282) (lf 963883575726948424) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200723048) (lf 945830694041878536) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 837753098406936600) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101272279) (lf 945830694914506760) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543862660726840) (lf 7305793435686459179020) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893331) (lf 131952334995500) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 8043744272225569259548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555800609) (lf 1062940778773078054) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023663) (lf 1062940778772758566) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 1135020366734786638) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933166964745) (lf 1080959575597318190) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 1062958370959122502) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 990899676335603768) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 7046897673) (lf 9298275985030361579536) (lf 7046897673) (lf 7046897673)) (node (lf 14161584277) (lf 1117015860944044104) (lf 14161584277) (lf 14161584277)) (node (lf 8255332435) (lf 8117459179931387346952) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 107212584615960) (lf 9731940489) (lf 9731940489)) (node (lf 12685058227) (lf 9150512885654113337368) (lf 12685058227) (lf 12685058227)) (node (lf 104576584825608357357961242) (lf 891789698409218060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 8560036929110215540756) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 1080959579020197934) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021045) (lf 927840484519739436) (lf 139100906021045) (lf 139100906021045)) (node (lf 13060808272824844976194) (lf 1044932977064927282) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105585) (lf 945849385739550762) (lf 2105585) (lf 2105585))) (node (node (lf 221207) (lf 1135030264486920288) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 9297996781644673400884) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 1062977062656868408) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227975) (lf 8117540277710028996676) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 8264843985735028801552) (lf 2214830097) (lf 2214830097)) (node (lf 1941645) (lf 8855419039062914973748) (lf 1941645) (lf 1941645)) (node (lf 13429788193594314358828) (lf 666607515399782408) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 1008889885857513496) (lf 59927477723179) (lf 59927477723179)) (node (lf 103366625961301253300994070) (lf 8855446081551400173658) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2040037) (lf 765688906225369100) (lf 2040037) (lf 2040037))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 963856087935975452) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846489067548) (lf 882786897200971796) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980598973) (lf 7305757411287486660628) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 136347495497772) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1004410481660166204) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 882803388063350834) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 810727102596153360) (lf 1466531) (lf 1466531)) (node (lf 1695889) (lf 8265123229802647207990) (lf 1695889) (lf 1695889)) (node (lf 16040943791) (lf 7969759126551875895304) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 3383707) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 8043591147639215128600) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348761) (lf 666607518017028104) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 945832893065134092) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339658901) (lf 107214866432044) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393267) (lf 8264961085922410414108) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810589) (lf 1004396186532397094) (lf 1810589) (lf 1810589)) (node (lf 1007711) (lf 801731996895559718) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 113262784528456) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 1117024657037197356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1004423676336767044) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 8707836078174203740210) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1134986279256653840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309248211) (lf 1117005965339246664) (lf 16309248211) (lf 16309248211)) (node (lf 16175194345) (lf 1062924286098341896) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 89619861930000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 8855274908481676066840) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509721) (lf 1004423672310235144) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130777) (lf 7969885229540465754124) (lf 16712130777) (lf 16712130777))) (node (node (lf 12282159251) (lf 138549404860460) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 9298122869240100470812) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 1004413778987139114) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 7305793449980110340134) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386137229) (lf 1080981571400237142) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 972888576562495562) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 972886377069330488) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899086345) (lf 3178861) (lf 4899086345) (lf 4899086345)) (node (lf 32438613270539) (lf 6715317487938654404632) (lf 32438613270539) (lf 32438613270539)) (node (lf 14832836757) (lf 1135043453861691464) (lf 14832836757) (lf 14832836757)) (node (lf 2023667) (lf 8117540244724680163336) (lf 2023667) (lf 2023667))) (node (node (lf 10805715081) (lf 89620398800920) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 9150548914451132366872) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 1004418175020449804) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 7748398204264028389396) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252196339615170568) (lf 837768497676632116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135011022429913244) (lf 1080962874132037676) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876163) (lf 107756703440952) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1062942977796014122) (lf 3219847) (lf 3219847))) (node (node (lf 516119) (lf 684626311150501904) (lf 516119) (lf 516119)) (node (lf 129207314800843) (lf 1008905279020531764) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1044957723861254236) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 8560172059089269456956) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8707908145663846449220) (lf 1335429)) (node (lf 6509830161) (lf 819734300642869264) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 9150593965840568942644) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 8117233999950018412552) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 6641611576436974796824) (lf 7315234829) (lf 7315234829)) (node (lf 135804250415303) (lf 9298276025712291807322) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072757) (lf 7969759128750899150860) (lf 2072757) (lf 2072757))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 1116978477548273692) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 909808494965243924) (lf 16980353243) (lf 16980353243)) (node (lf 17249050813) (lf 7305793440084505690132) (lf 17249050813) (lf 17249050813))) (node (node (lf 3959644171) (lf 1135007172595253302) (lf 3959644171) (lf 3959644171)) (node (lf 11953940559313576148996) (lf 1117005965339246636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908965) (lf 1004421476776607804) (lf 1908965) (lf 1908965)) (node (lf 3277077) (lf 1044932977064607794) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3277139) (lf 106501) (lf 106501)) (node (lf 434181) (lf 8264952072126085890064) (lf 434181) (lf 434181)) (node (lf 1843345) (lf 1008908577555415098) (lf 1843345) (lf 1843345)) (node (lf 8855513644349823500462) (lf 7231925392399170682888) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 16174669969) (lf 9297969744653746339864) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769417) (lf 801715506838388744) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577650871) (lf 1062926485121597452) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147957909) (lf 113262784528428) (lf 12147957909) (lf 12147957909)) (node (lf 102816351084699) (lf 963856087936204828) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 1004410480183771174) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 846767993437749286) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 123158389325896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 810743595270570030) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 909835982755938374) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 972880879511109688) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 319497) (lf 8855401004873196158992) (lf 319497) (lf 319497)) (node (lf 8929206034056095482002) (lf 1080981565829988424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952557) (lf 8560136001704948105224) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224988445433233416) (lf 981891930814890000) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825639475) (lf 981868287690866712) (lf 3825639475) (lf 3825639475)) (node (lf 16711884953) (lf 666609717040283660) (lf 16711884953) (lf 16711884953)) (node (lf 16712016089) (lf 8560262104693537964044) (lf 16712016089) (lf 16712016089))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 14429905047) (lf 14429905047)) (node (lf 33538661785629) (lf 9150666010240467468316) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821465) (lf 1044957720505810986) (lf 17248821465) (lf 17248821465)) (node (lf 8657969249) (lf 8560280133385698639910) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939724) (lf 1008926176385433690) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 7896026217641687826484) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1044957722653294666) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408175) (lf 945866977925742648) (lf 3408175) (lf 3408175)))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736881380184383498) (lf 8043483061248158040088) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1810629) (lf 9150593980134220103758) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9298140881439586730008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 7748434233061047418900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307280507029) (lf 1008905283517022260) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548449) (lf 1008906378532012076) (lf 1548449) (lf 1548449)) (node (lf 1892547) (lf 122608834625592) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 8560136020396645777450) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 684626313029550096) (lf 1319063) (lf 1319063)) (node (lf 1810635) (lf 7896134304032744914996) (lf 1810635) (lf 1810635)) (node (lf 16846250155) (lf 1062977070374420584) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 8560199080687033729084) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 8707908146763358076998) (lf 1335431)) (node (lf 15100813469) (lf 1008885487811002384) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 9298276004821570879540) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 6936723444023752441864) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 8264925054926368129048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 9298276037806919712880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 801717703244398604) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 1080971123422527516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639513) (lf 810733699665920028) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 972858889748545556) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980353213) (lf 8560181044298291658772) (lf 16980353213) (lf 16980353213))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 1135024762163740716) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 1004411581708681284) (lf 1876165) (lf 1876165)) (node (lf 3424537) (lf 7305793456577180106802) (lf 3424537) (lf 3424537)))) (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 3691307015) (lf 9150404794865009737744) (lf 3691307015) (lf 3691307015)) (node (lf 50033618214931) (lf 8265069188806141919290) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 846751500763332616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 5301723143) (lf 5301723143)) (node (lf 32439284441139) (lf 8264961083723387158552) (lf 32439284441139) (lf 32439284441139)) (node (lf 12691900407449987498056) (lf 1004410478170505224) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 7969840193544191967244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 119859854393388) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 1116978477548503068) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827035) (lf 945847187588923430) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 945847186716295206) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 138546787188803) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166964805) (lf 8855247898978539700270) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 1004421477447696454) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 891820483057057848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 7046750217) (lf 8855446040869469945872) (lf 7046750217) (lf 7046750217)) (node (lf 14564352149) (lf 1080983764853276744) (lf 14564352149) (lf 14564352149)) (node (lf 2105585) (lf 8117450172732132589576) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 1134996725959720976) (lf 9731956877) (lf 9731956877)) (node (lf 3825639445) (lf 1134990677303164952) (lf 3825639445) (lf 3825639445)) (node (lf 51133398278219) (lf 801717705861644300) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 8707908114877520871436) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346069) (lf 963877534318641198) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107381) (lf 927837185984806956) (lf 12685107381) (lf 12685107381)) (node (lf 876645) (lf 1004410480989077554) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 846770192461004842) (lf 2105597) (lf 2105597))) (node (node (lf 270359) (lf 1080987066810892384) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 8043618184630142189620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355549880548) (lf 1004423677276291154) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522863) (lf 1044953867785797688) (lf 3522863) (lf 3522863)))) (node (node (node (lf 83572548509828) (lf 3457393) (lf 83572548509828) (lf 83572548509828)) (node (lf 837765199679471754) (lf 9297861658262689251352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 16980582643) (lf 7305577262904345001996) (lf 16980582643) (lf 16980582643))) (node (node (lf 5570256915) (lf 89620667007004) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418967) (lf 9150666008041444212760) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 747678908379611156) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 882786895388934164) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 119307280490633) (lf 1116999922052169780) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 102259413696556) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 122609640030264) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8707746001783609655338) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 8264825971336519286800) (lf 1269903) (lf 1269903)) (node (lf 13624713357) (lf 9150512901047276126260) (lf 13624713357) (lf 13624713357)) (node (lf 62129722712109) (lf 630578718380752904) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178821) (lf 8707836083671761879100) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 8117459212916736180292) (lf 90119)) (node (lf 999887088542466190) (lf 6641530507245635469328) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613965) (lf 9150548929844295155764) (lf 1613965) (lf 1613965)) (node (lf 13429734148749317144620) (lf 8117197971152999383048) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 3020251149) (lf 83567715909656) (lf 3020251149) (lf 3020251149)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582629) (lf 6936723446222775697420) (lf 16980582629) (lf 16980582629))) (node (node (lf 14161191059) (lf 878300893853155356) (lf 14161191059) (lf 14161191059)) (node (lf 135252212498582) (lf 837755296490553372) (lf 135252212498582) (lf 135252212498582)) (node (lf 1567320846489067610) (lf 81370236256276) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020102025498287898684) (lf 990873288056438804) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 972861642219094152) (lf 107214598111286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 119852807815212) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 127558314950712) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 8707854088174666743850) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3440975) (lf 8707908158857985982556) (lf 1335443)) (node (lf 1843361) (lf 7895990169053459496976) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 1135007169977581622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 6936741458422261956616) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 810731500642664472) (lf 11745419407) (lf 11745419407)) (node (lf 1777753) (lf 122610042732607) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 882782497342423052) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876947) (lf 98966985670700) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 8855247889082935050268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 1044957719029415956) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 6936741474914936373286) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 1080971125435793466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 1080987063388209196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 972885278027612228) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8560181060790966075442) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 1008885487811231760) (lf 127005875298439) (lf 127005875298439)) (node (lf 14698602707) (lf 981897974504865864) (lf 14698602707) (lf 14698602707)) (node (lf 1657395039200706664) (lf 972852292208754696) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 11745222791) (lf 11745222791)) (node (lf 100617462112403) (lf 7600896311467144855576) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711885015) (lf 1004418174752014344) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 7969876222341210996748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893319) (lf 131954482479148) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695256) (lf 122606955462698) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 8117414160427787976742) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 1135020368882270286) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259986953) (lf 1116988373153153070) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 1062972120894373958) (lf 8121098345) (lf 8121098345)) (node (lf 3424553) (lf 1044942872669356088) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 1333122668064718856) (lf 702645107706527768) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1728661) (lf 1135030259721961544) (lf 1728661) (lf 1728661)) (node (lf 8255332403) (lf 8560181037701221892104) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940489) (lf 783715955561054232) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 8043744270026546003992) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357895706) (lf 1004411577950584844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 6567806583544469602324) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1116988376039227438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 963869282075574316) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 1044957721042681906) (lf 1892581) (lf 1892581)) (node (lf 2105569) (lf 972870983906426922) (lf 2105569) (lf 2105569))) (node (node (lf 221199) (lf 1135039058432458864) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 927840484519903284) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1004423677678944344) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 7305793462074738245692) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 8560262135479863541828) (lf 1106053)) (node (lf 6509830173) (lf 9150287701274697891856) (lf 6509830173) (lf 6509830173)) (node (lf 15906414733) (lf 9150566944242804670516) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091627) (lf 6936642379230459625480) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 1080947480969183256) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151126) (lf 9150593986731289870426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711983285) (lf 6936741460621285212172) (lf 16711983285) (lf 16711983285))) (node (node (lf 14161240211) (lf 107212853280796) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 981870486713892892) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 1004410478975811604) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180221) (lf 7748479269057321205780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959660571) (lf 1080963977066709046) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 138546787188780) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 1004411581171810364) (lf 893029) (lf 893029)) (node (lf 3522833) (lf 891810587452309554) (lf 3522833) (lf 3522833)))) (node (node (node (lf 73733) (lf 3162451) (lf 73733) (lf 73733)) (node (lf 434221) (lf 7600869285471334072336) (lf 434221) (lf 434221)) (node (lf 16175079631) (lf 9150593966940080570422) (lf 16175079631) (lf 16175079631)) (node (lf 16040911055) (lf 8560054936911655288840) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3408255) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071952929991475342) (lf 8264952076524132401176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526426882121) (lf 1004384089891045384) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880247) (lf 972854491232010252) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537345173) (lf 10939334700) (lf 10537345173) (lf 10537345173)) (node (lf 103916399583387) (lf 837755297430192156) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 122606687027238) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 6936777503711955402790) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 117660831105096) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 1135039055815114796) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1044942872669577284) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 8707908135768241799218) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 8265069165716397735952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 1135020364117164104) (lf 14698569875) (lf 14698569875)) (node (lf 1974511) (lf 7231970428395444469768) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 107212047974416) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 9150422813661565763608) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136903762043033) (lf 1044909887320743944) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 8560181039900245147660) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642899) (lf 138551552344108) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 8265123215508996046876) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450662432) (lf 1004418177033715754) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 8560172046994641551398) (lf 8658067553) (lf 8658067553))) (node (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57730333745161) (lf 9150593962542034059310) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 1004421477716131914) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 990900775847247928) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899151881) (lf 3244397) (lf 4899151881) (lf 4899151881)) (node (lf 58827831877675) (lf 702645109585575960) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777861) (lf 8043744299713359953998) (lf 1777861) (lf 1777861)) (node (lf 2056435) (lf 8560262102494514708488) (lf 2056435) (lf 2056435))) (node (node (lf 10805715081) (lf 107212584845336) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 9298122867041077215256) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 972854491702034444) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 801722101290909716) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210760) (lf 107214463893556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 1116991671687872556) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 107758515421240) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 7231970447087142141994) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 6641512492847125954576) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 1080962874132201524) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 8707746011679214305340) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 8117540278809540624454) (lf 1597573)) (node (lf 10805813401) (lf 837748699420786704) (lf 10805813401) (lf 10805813401)) (node (lf 43435743043599) (lf 9298167918430513791028) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 8559955857719852957704) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624369291) (lf 3539321) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723149) (lf 783709902878392344) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441649815) (lf 9150666047623862812768) (lf 119311441649815) (lf 119311441649815)) (node (lf 1876149) (lf 8117333081340843999244) (lf 1876149) (lf 1876149))) (node (node (lf 83417800140907063963435012) (lf 1008895937198424092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 1134992876326191132) (lf 3825639449) (lf 3825639449)) (node (lf 14832853149) (lf 1004413777510744084) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653501) (lf 7748515297854340235284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 1008923970718318636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 1004423675799896124) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 1062947375842525234) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 1315106070263595012) (lf 8855247882485865283600) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1974417) (lf 1080966172667084858) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 7305712368694143107080) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 95668450910254) (lf 3154255887) (lf 3154255887)) (node (lf 1974417) (lf 6863008534118911098904) (lf 1974417) (lf 1974417)) (node (lf 53332287234073) (lf 74773166489608) (lf 53332287234073) (lf 53332287234073)) (node (lf 9150697582724241866934) (lf 7231970430594467725324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312389) (lf 117658683621420) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 981870486714122268) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 891803992060379174) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 882796790993584166) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 131954482479176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 7600869301964008489006) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 990895278289027128) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 860199) (lf 9150548910053085855760) (lf 860199) (lf 860199)) (node (lf 14832836819) (lf 1117010363385823304) (lf 14832836819) (lf 14832836819)) (node (lf 1974509) (lf 8707709954294892953608) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971784716) (lf 1008913528579162128) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4094074931) (lf 1008889885857742872) (lf 4094074931) (lf 4094074931)) (node (lf 136904298930329) (lf 1004384090159480844) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956185305) (lf 8707836057283482812428) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7896026202252887867526) (lf 95668450951214) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810925) (lf 9298275991627431346204) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101272225) (lf 1062972119015325738) (lf 15101272225) (lf 15101272225)) (node (lf 17249050873) (lf 8707908129171172032550) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414155484147122316) (lf 1080983770423492698) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 50033081278475) (lf 8264961099116549947444) (lf 50033081278475) (lf 50033081278475)) (node (lf 131957033582820) (lf 1062960569982378058) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440943) (lf 972888576092618808) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79174032212100) (lf 3375473) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736881380318601226) (lf 8264843990133075312664) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1810581) (lf 9298167932724164952142) (lf 1810581) (lf 1810581)) (node (lf 16846315731) (lf 6567707499954620760076) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 8855446045267516456984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1044912086343999500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8560090972305744085012) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507017) (lf 1008913530995081268) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105533) (lf 1080963973643681836) (lf 2105533) (lf 2105533)) (node (lf 1892515) (lf 111057050353720) (lf 1892515) (lf 1892515)) (node (lf 3457287) (lf 8707709972986590625834) (lf 3457287) (lf 3457287))) (node (node (lf 1319055) (lf 7600743184681767469072) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 8043708256622689763380) (lf 1941707) (lf 1941707)) (node (lf 15772246187) (lf 5460866824533992112136) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 8560235109484052758588) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 8707854105766852788298) (lf 1597575)) (node (lf 10805780625) (lf 1080943082922672144) (lf 10805780625) (lf 10805780625)) (node (lf 13893198023) (lf 963870381587365942) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 7969741112153366380552) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 8855220865286147522584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 122605479125012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 7231925394598193938444) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 1116999920441557020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 7600869292068403839004) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 1004421474092253204) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 7748542319452104507412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698127515) (lf 981886984287633466) (lf 14698127515) (lf 14698127515)) (node (lf 47833655336967) (lf 1008926169741606956) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892455) (lf 909834883244310596) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 7748515314347014651954) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (node (lf 6912663591) (lf 837748700360425488) (lf 6912663591) (lf 6912663591)) (node (lf 12470512453668972421186) (lf 8265105217603160948794) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323242088) (lf 882780298319167496) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 89619861700624) (lf 5301985295) (lf 5301985295)) (node (lf 63225878454323) (lf 8855256894083166552088) (lf 63225878454323) (lf 63225878454323)) (node (lf 12691792317210438467608) (lf 891787499385962504) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872528070710259417176) (lf 8117414146134136815628) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3691192343) (lf 123156241842220) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 1134992876326420508) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827031) (lf 972868785353195558) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 972868784883171366) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 138551552344136) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 9150395804158429397038) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 909834881834975288) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 466953) (lf 9150593946049359642640) (lf 466953) (lf 466953)) (node (lf 1810643) (lf 1117012562409111624) (lf 1810643) (lf 1810643)) (node (lf 1990771) (lf 8560172030501967134728) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 1135014318145765392) (lf 9731956873) (lf 9731956873)) (node (lf 4094074901) (lf 7896134288639582126104) (lf 4094074901) (lf 4094074901)) (node (lf 51133398212635) (lf 76972189745164) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 6567788569145960087572) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 981880387217866798) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 819754091852234796) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 1004413779524010034) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 882798990016839722) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1080987068958376032) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 8264979113515059462196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 1044950569250971730) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 1062968266563715128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 1053944579064422562) (lf 783709901133545496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48934106587207) (lf 9298140915524447191126) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040051) (lf 7748299120674179547148) (lf 2040051) (lf 2040051))) (node (node (lf 5570453523) (lf 107212853051420) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 9298275989428408090648) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553852) (lf 891794094777892884) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 119307817394313) (lf 1135006073083625524) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 1008908577555300396) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 118753631862840) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 8560181056392919564330) (lf 3260685) (lf 3260685))) (node (node (lf 1826971) (lf 8855121781696298680336) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 9298086853637220974644) (lf 15906611403) (lf 15906611403)) (node (lf 68727060930661) (lf 6936606350433440595976) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 8560280145480326545468) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p31439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x926114824887730e241dc44a58a7e1292251c53f0945128629f84a085a308b416842cb845a0b2a167c22d059d0ede1c483b687670e241d943b587120ed224ec53f0939127e29f849e8ab314ec2ac44fb8a7a13ea27bc53d09ed13d629e84f489f314f427c43bb87120eea875c22b21d5418e29f906283b308b40ec5103a20604ea89fc8570f3b22443ce40d3841a028406981e7036944f60978182849b16ec12647b38f6607c289dc03b072d44e607c910ea26f15cc34c47c791221f1a3f3c8910fcd44d602e8206a26706740e742ad8e920ab410343bb80ca16ec1dd5131818e030c015439786fe0e5a897c575003e429a896c6ab2257052418251298b261762893c20f10be06e43d7c7fb0f5d06de0dc8297036d4496374833ea247028485281b68a9f14cc2a751218b62176288fc6250c46160a88ec1490601446e42b888f9122223a88cc5b10ba9445e02c9115808201ca889c2a104fd444653d8acf069e2a42887c37f00760474866839680fb011403e510d83e607ec0c047d18ff21f42885c1f904060602884d0fd042e07ec0e95107802e007c0395105a1fe4402881c01b00e5440602c824ea1ff16e42da8748a1fb085c0c050fb8dd20d02848c759212143e63ae837aa1ef01040be8078a1eb0e242d783b6a1e708a42d8824aa1e30884825c36906f51f4e82587d2a1df02dc14f50ed833a0752875c5f701320a0a874c74b0e014066318862d0b05130623f84c0a01f020413a5005a032403c1e39004a0ff0a3c83f5019879a0f0480c50e78976314a872c4b3095a12c463250e3a1c605940b08e78a1c73abc0af8e80884310841f850e19c4a3ba40b08f66a1bf1cfc39b86d8a1bb1d3438050db8296128286cc0370731435e0438274873316341cc507f8b1a178c1bf8081006e41fa402c851100943560f981fb0311434e3e0811c8f2f21443cb46598cb219343a450d1845a051c084824f0ae60b32867c5990e361a62866c8070f331fe43cc50cb8ae215cc37a50338b7640ca864c741048a0aba863c767044e0dea862c75d0e3d430e30f8373016e0a72860c89f114221e285fc61f0c06190a85ec5330eaa153285dc58f0bc602048408273208e1ef285cc3890a8214fc1dd50b7810e09ca0c5c25f04aa3cda0c3c18703ea062a85ac11108a90bd61b882f4872b00c41ca424d84520194154824ca16722b43e950b190aa1e9e45087a6a15f0884856c14b0311426e34f909aa1571d54299861d083a1914854d04b10451b8e37286e30b05429e114824ca06708a481950a583ce035a851c6e70a3a1c7a850c19109cd427e30f8644a13b187c11d829e90b7217442d509b86e208ec30f829f03d60bda84cc045020200aa84bc1490442062284ac6e1032e0c92849c6f12123188c3a4508f8a76148c2ac508d8a7a1bcc3a441d98cf6044416641d783ae07cc0ec50838aca420c305508b8b5201441d5507b81ce01da03fc07f20f542263748748a10f1dac3df508590121ff21c8c37f0721420e436889910c1420601a8295046d41d62f08606a0e30dfc1cc506f8bc60a3c3034f93842e0612437c0af037e071c1034819872a182c3b9c8010ed7221c43745858c6e0ae2076c1cb01c602ba03fc7730ed601fc2ce8fc3007a16647ef85850ade15b42b38d8120de08dc169825704c63cfc72380591032093c1268f67054e41d478282d91f260be4838802b021a081c0769080a0e3178c1bf85850ade15ac009803f059e3abc18f808104ea0e543e5d0710f95420603990798442061283ac56f0ada0104015810102f203b4039506f80fe16647ef856f0ad20a247b38281054241b612b8f3e8ed716747e1837f0b323f7c2c2856d0ace0efc1e68fcd1c8e016c1db8413083e3f5c3b58f67103315bc2b3825720dd1dae2f0808705120f7440c85c90ed621b4303407f8b3a3f0c01e837f0b0a01fc83c839480ff16647ef906d00fe00642b785670ffa1dac3e582571e7e09341508299208a3d9a3b9c7c30ee620142ce8fc3007a41d283fc2750f961dac3fe8398a0fb1ad40aa8304a0f341e483dc5951fb941e600c8011079a391c83bc0f100ed41a60459068a0eb0dfc2c28398a0e72064838c8990ff941be79f82a1049941b614482951ece0234757506b84c6391a834c01900220224073807520cf05e40b98206a0cb19e437982cea0c71ad40aa84a0a0c3047c3e0c7c10f2b21d43ca505f83e2211c45087b28ef7206444c877aa0bb1b2c3688748a0b7050434e816f20b31b1c3d0c7a110ba225236bc6e709ed01f604680ae80f701f4007807a8d9f174c306c6cf0dae1d22304c60d0aba182282bc5e10c15040e04682a1050103a609d8021020203a405741018206040410350558a8218cc213505380c600aa817c22d05ce40ba828c1490301413e15082b8a09b1cd432288ab209722b443b504991322062404c76b1011411e44c87caa08b178c13948358296081a3b7c76f106921ae2d283a88edb1db4435480b8eda202a821c81d110e20ca820c65b0bad1f3644387cca07f036c81ec8590f1721fc3c5503b829e054c015503982a205340155037828e05140155035816e0362819c065049d40c63f788ad1139034e05080d2855708a4155827ca05f041433982cca05b07d40fd81d4a05707dc0fe81d49cc70efc1e683c91cc50e4e1bf8392a05300bc01c80351bed) (ReplayFast.packedGroup 6 0x46bc51c8215214a2ca410d842b17e22ff403680b901b21e2c42c854d0a9e13f427f84a7096e12a46078ab3180e04bc0cf844703a246ce203847aa29b45342a650a5a35a305410a874f068e14142a6885510b21e9c3c590a4a36316c485351af856e10628d6c433083146ae0a0816ea353067c27c51a7888e13ca8d2c61d083510661bb8418a33b16ec1dc45278dba139a20cc52706d610628cac3e309f1464e14a9081210e182a20ccb291832149c1a3836116de2f8c0c791a5182a1d541078419147202848c484fd0a02303c3738bf10b9201b406d9195233946261079192883330641a3852716de0d845f191a5182a2fc4107875522e6462444084b710b62acc2a6852b0832140460751a5831e10d451c8bf10b9245d403687850f1a467c3f788810e420c9c1448640a347085c09781d0a3430f9c04d4527983230748d08527182a0d1c1af8b6f17c6180c36f9113177e2fc42e48641110221dc3c687ef056228e410a806d01b2036c0f39199850e0c9a8bcc74d2332435a889c6df1132187c135887721661fbc8bc829c8a4f1d3410e85270ab210d42148a3917fa2fc45b7806d0c3a172430191130c7a08444408ab3105613348c28c06a343306460e874d068e2ca48d08c150a0a083c2a691990c062dba8d0cb29183230745b7860317e2172432088810f1a45d621a8a39041a01b48ba519f841a10a48ba919d97fa1e3430e88810c89466e1f18647834a1bcc27c46418c8e1c94320519990aa216443a887d0e061cac32150ef97e201b487751978e560c9a8b9c42d22e62fc2877c0d9017243ba8cac75507c613e427981fd088e301c254854f10ae2164409887d07a219141cd8619084d10662e487550dce10b48c48bfd094e12a430e8c070c8a052c223888109e6127c41583d5073610628c9d0d7232342c40dd518f8ed21e4408e518d8172106a8c5c78b01b1462621b842d18322ff42e487550c3a45f43225187831e06ea8c2c42908662ff460c80b9230718741ce841ca3031e9c3cd517f822607428bed16d0a9d444e2199113086610a460c8bfd0b92180c05c916b0c8d45ee1ce83d0a2f3079c19351778f6e01da8bac0d9017210a45fe517397fa17248b8c61d0c8945be2a6916d90b622028b5d0b701b145a64118784a2cf147c2ac516581e201ea8b1c5c9213d45862698558a2bf188414f47c98f92220a8aec0d922b742dc32251598376455e06d91558f161eaa8a9c76f1005454636e84e4a29f02e43ba514d8e06452e43a8854a293435c8a3d03d01b145163e887b8a24701a405080da8f6f015402b82068ee31dc43db51138e9a3062882c5930ba942965b780a1214a06ea877c42b17f940fe81f90d6a1a307c443350bf85662efa85dc0d70c8642de3c78882a14300fc057909b803201ca848c0a90055416e05c80d8916b1d3c459c5050a9522c63fb885e915f09a419348ad822219ec16740e9808a03a2455c20d224521be022886e88430e2c210481986fe2062450c2292209227e189909a913712cc82d48998e9a42fa448c6e5212122261149112910f0dcc8774885829243421ccc37f073121fe14a90ba872b0dfc1ca486b8bca42da42ec535214121461c0886a81db00fc0764849807e41ea081c22b02050a761b9829c87c30e0c1f0454d8a6615321d2c38107490eae1c083aa85ef0dc417b429f86e60a7a1eec38307b90bce1b882f286470dbc19147fb80760e4a221c38508850e9e1c083a687530e041d443ad87020eb221fc385087d11061c2844089c714d427144e78a6a139a20dc53908351ec63fd87b08fef1fec3fb47ed8ff61fb23eec7fb0fb91f263fd87c88f471fec3d1478f8ff61e3a0f8c85d03e11eb642e87ac90572174415481790ba21223c6c85d0f191fe642e8816801b1fe400647c58ff21f123c1c7f90f051de63fc87788ee321443b8478190a21e02029c87f00a521f643f887c905321fc414481590fe20523ecc87f0fb11f8e44887e29077224441d48139122204a43ac8a1113d211e45088468fe322843f847e191421f82431c8ad10c51dd64568774908b22b44224839915a20e2411c8ad10451fbe45687ee8fcb22b43f246a390ea1a8a427c875109d210e43a8842909b221c426481d910e20723bec8870ef9210644d88408f7722643dd476991321da2417c899105d1cd645a873490d322bc39a486791661cd2432c8b10e69218e45587348d472224351466b910a19aa2b2c8650ac9218643185648f7721842b247b990d215923dbc8670ac907c63dc81f08f6b1edc0f847b18f7607c23bbc7b503e11dd63d881f080a71ddc029400d8eea00323b8c77100191da63b4800ca287083c299854d10aa228444f91418dbe1c02192c36f06490c9e1b7832689cb14d4272448f8a6e123a246c5370919124629b8490883314e420c441d8a7210721edc38307b50f7e1c183de87b30e0c1ec4445870a11122a5c5330a95151e29985468a9314cc2a446d78a7a1b5a880c2292201436e29f90daa1af085485e50c98bca435a063c0c7219142d633d90b4a103163c840508f843a423a832c22d20c942561b79094a1170e0484544278a82109a13ec22b04f90a06115828084ff08ac13f44f38a7a13ca1f8c38b07e1093e114824e849708a4125425184520942141c22b05050aae04882aa859308b416442cd845a0b3222ac38d08a9)) (q (ReplayFast.packedGroup 6 0x171c8b84c8b99164a0c2558c5f09fe31b2941cb350a0a3162645c4b5095231f427f8c8aa4ef12dc93b528182aa12928edc21323b529f627f8a7ca4ff1b748a6527d842605ba93dd27918ae12e45695279895612b456d5277896a12a457652758d3a1b0a939c13f24d1042e087810b040d49c62e483d0a4df010c03c526d888e1272935c1d521da066c14152698ea6084c25c91daa4cf06741035265833e0fa427c520580d64812094c52d026e04a401552638eaa180c36e84ff0e0549860cd91a1818a4682916c1432459497e2f68280a4bb1b840cb92198fde0c9a8dcc6e12371478e28c91e28bbb063c3708501064e48640dd45db8bb6159c2ee525ba3e2496681e80d6980f1d5410a8c06824f049c099802aa4af303c06b415d842a14cc06c87850f161dd442c815d0a9d495601f80aea4a7111c2505157a2ae06d2928c5990d31493e035816ea49b17d4141524b822a082c0dc5249841e47c2923c6dd0e05491690c81b88837106c414c82910b1066618086af059d04a60cc812903a1490e15e9094a4830af4192523f82aa128a91ec14b094548ee8de854aa4731fb439a514d8e9e453291bd14b0a9948ae91584470e7e13da91ac38d071613d2919c19f0a5a04a422781d107f213d290bc26b2186485c1935231833a074a848c52d03f6051c0a291a3026e4242917c1eb01b148b635082f4a457111c27a84a107d640ea914c3eb244f068c27c50ef8c3a1e143c68823110243ba912c01b027546068c081b4a3b31d3410686032177028485d4167a3b2059a911c1490302019c06c5221a2d2036290fc4c90945487606c91550371486e3d781baa4331eb43fa52178fe21f52454c18f0dbe22a40dd51798c0645e290ac045015d450e2829142a42701a48a35211888e418a907c7c704cd48363c18806a4171db43ff520980821edc01551f58f6e01ca8f5c5b7077146563739194a2e705240c250a5850209f42fb90a4891b12b40a0854f091a20ec42b50bf84d20d0a423c84710a93066108806901b1305605c80d6980f187405c90ba883320e4429854e83c3106421b8419086a07825fec18f23d52fc630f909d17b31f4c3214bbf8332066c01541e1982a306485f81df03c2084c5598419085a2ff430e8bf10eaa0ac45df85c922e642ac43b839d2166301c84e829f02962f6411c91f4a17f42fc60a51eb86a647aa85fc419085a2ff485f80bf05622efa902c13f02dd42fe85f8c18a1df10741e18644a17f10640788bf10eaa0ac45df917306e6220443b885b2166153c84e84a7096e2f6484b8ab2983b17240368641216e036a607c78b0f69209611c83068a4b211c41244198a4a10648634be38b9201b48ae4b6fa3b20362292cc0f0a4a42fa51cc217025e0612292ca39181e10ac5fe80b917e22dbc32d86570cba305410a852508324814905874f183a14bc38f86e917c64824877520b8172085420c854d0a9e13f425b8ab3042e04bc0eb81d3013a067406b8be324131e141359207a16647e2902c6210172214c42c90b310461e2c8fc841d01ae036414783c70516400a8fac6b5060d303e60a8c1923ea2dbc6078c1d0a4a106410d90f8a407153c89f8170981f13f451c82150a4a180c27f8c0f033e149451c8419043607540e9809d025e480c559888100d21e3406d51f596de306451c90d710b221f44298845042a149420c92030bf6180c60e875d0a5e428c38f8c0f0db61ba45f1819709ce0f54902809d23e948160eb84790821480e32085c917e147ce30f80b710a62164859878b10fa430c8f980d6a4031e0c43951ff8d5a1d228fec621083547ee33a8748a3f3188414e51f7843643b28f9c28f0c8547be42d854ea37f00dc053519f816e187c85d518590260f428bac20d23e22ca61a991be92f702dc06b452594722ca44bd843318322fc42e4806d0ece089c8ba919f0f0a1d344118c1d230a149460384c50ab125ee5948a39041a106460a91f3183a25ec215865d0cae43bc5f88bfd23de1e143c580b9104621642a685490e4a129c25b84a9083a2acc603839b0a56052c251897d8e7e43124bdcc15183228e48f98c1d12fa25ec3ae91f709fa14048f78c0f0c2218541fb853d0dce0ae427c84f303fa06940d1844d0506160c87f8631055d47de1068b6f014247d681f806d17e147ce106850523e221643c590ef18322dbc1ad9188a3e314143a7854ca3df106427e85010e3e1b9c60751ed831e47ae36f8326906b14fc41a4815902a2162095c12b024600aa8f4c26b064d479e03580d8a3cb04bc0c351e38dce47860cf9194a3bf45f432151dd8bf610428edc54f227e05ba09bc0ad026e07428e8c0a123a147663ce8788a3af1f1440351d580d612dc06d91d3a07a153a8e8c0b704d6035c86191cfa1661e128e6c2230ab1472e81c8306a39302fc20e51c78c0642ea8e2c5052311470e37984faa313083c05090d7231221640f3878b01ad47063508143092146fe36f85050e9e46f642a88750e01463630e918ca14b069427c48a98e061ebe3d788a8883342941b58418a35b065c3708326a32f3a5414a8f84883310648528b29235a30545f88437147201b4107834706c20acc5b78be3177e02840c780b704d6036c3c290b30fde465c14e51bb8376455406b51b9832e139a8dbc149060d46d602c90a6a35f0f8c27a50a5a35a305460e874f0832) (ReplayFast.packedGroup 6 0xfc2644cc891a4e0fdc6fa9277070a436483f8807063e1f1484082d31b0e0b546b38105221719cc1674c8999120fdc6fa4c899912442c93bc3f31b61442e01980f9070a4d0486c4c89835e0fd46f641b7836e32242358de88913442c6e144158916122420b841521a1481e00c80ae991306dc23a8db1036e02ac23b845f1a4e378423f8dc323f21fec64487fca3f314fc2a083cb076a016c6684c89836e32241fa8dd49913150429f80f91b6200ec1bf8c8919f2020c885c76900960ed2644c40b036d02f62548aae817702ec05e876898fb10346fa4b4d8bda2d2e32b8616969314ec29e92b8963314fc29e933095eb008400d81052172359c2b8930907e213746ea4ab386ce074a0dbcded0a7614f40db8ab316321a5453aca7516922bc42828af4969314042818afa963306dc55981f903fe0d9c09c81d2956737b4055853b0a7e14f45578aad09fe2ad43448ab3095613646f441b79b0e02ac101853f0e8e150416e82d51a4e359c239902f1bd2119c18383bb1bc211fc6e140ab8e7a14ec29f81f90a7a02ac5738ae9036e37b428084ff14e62bbc1b5837a836f11ac23a8db10a7e14ec0558ae91b0e1cf43a38de90db249dc23b845f1a4e378401d80f90ff6201c3cc82dd023902ae10181f9015606dc0978a5588d606120dbc0ab081202ac2018db1169633e401b837f0a5613f429d853f0a8237d486c88070f060fd46ea80830146289c0db8c851902180c05280cf087106de2f0837f21b21ff4824808307be064498788070f0600dc29f820f163232248ce929d0142215452a87a701e206dc089910a9633020c30e9346944f2d3405386031691028e2f0837f21b21ff4824808307be4c3c400876b100e1e0c2c680370a7e18dc21b919d0c0a0a3c63e8a270146085405c82b3253a2c649038852944f083c050929d10a60acc8598a2718ff02fc8fc4c7d8a7614fc5a380a114a52d2e20580ab9b0e14ec29f853d1bda2d2c69380ab18f631f45a38503190a1a5416e8c0298fb14fc29e853b015631ec4e58b4b1a4e37b40ff81a92346103420383f91bea36c46ea803b0b1a41c426e88071bc21e6485a811901ee359a055cb4b1a4e37b40ff8c7d234606a429d8541015610e4206840707f218dc6fa8db11baa00ec2c690710bc21ff4403880120921e643b581190c0a002c27f83de98fb2d2c6938ded18fe1a5463e4c838c2610e263ecd8705ba4d0a5a5cded1b0e14fc29e812f026a320c63f93430d122d2c280831918f92d2e18c8b4aa68714fc29e8c010a022c8263fd3430a7e14f463f4c83826a361c29d853f180611cc39e853b0a7e1d1c36c831919054d1e99d875501464d1610793390a9931fe63f850116994d0e29f853d09fe14145a25341a19a046299fc4bf267b21043ff533b8eaa435c99cd16d0c894cde0ee854ea1cb1ae429d853f0972439299ac4b318054cce9978cf8a6630e3485a511781e2445a997c26119c14cb602d83b4a6571d6c294929aa6071bcc0d28342a33b178487dc58d260529f6032919c86cb0d9487d4a7594ea29f453b53298ebe1b62844c75921114c9e15090a6a5f7020c97d5325850e38c2830c29120c14c8e3ca877ea6430ca4875531f8dce13ca98ec2a124bd418616f81ad20c208da98dc281263315c485353178106029298ac19f09f54c4e19482cea61f020c98753118b4a0f1c02683a8a61f17841ee530d8bc60a3c80750d3a1a64202940c6b525014c2e01e8236805f00d40178e00a5a3454c838477180b6212211fd2d1046d08f611e823f0ee14c2607f866908894c1e08f8795100641c2982c5e30c0d4c0e83887730c0d4c0629b8442a5ff196c2e952fd8026006c96652d1a5a21f0a97dc4dd07bd421e8438606a5f3029c97bc50320ad4b7637d92dca5eb20243fe8396a5e71f2c1cb52f1a08e09d296fc27f25be09f2977c0e725db01040be8074a5d7050493a92e98f4205aa973c5790d314b9604080a4a5c7178c3dd51ef8bca0f723f5d1ef0fd54b863b7880ea5bf15c400c8250a5bb163c11b908720ad4b6e1de8396a5b316941d252d780b60ee296ac0870bca0f7a969c083014d4b464029070a59f039c03a52cd81e201d2965c7dd0e694b2633982caa58f020405352c587960e5a961c08d04f94b0623786d8a57f00f41c952bd8cd203fc22152bb82c6047295ccaaf256f2ab427f8ab4a56b04d40c252b380b20922948c4b325214ac658e8bf306a62f6a229c573076e114c25251fb8cf247ea957c6df0e054ab6340869320314aae34e84af0d7d47f605f91fca553052c0c151f183ce036237ed2370df946f627f86dd0e9e083c8f883592379106e10a80b90836153a829c2070216414a953c1a50de613da91dc74f24754a9629192a38ec24a6a950c18f253f1b7c192529d8e9e13fc2a6529b843a15628b3c76122cd4a6610a8c14a52f08542a752958d42050c17b51ed86b609ac8f652938a0a06ea948c1410d3a123a947c35109fe4002383d14b0e0d22a61a988a8a51b215c42c888f10fa1b1c397863c858f40e401582c706094a2e30e8642a13302341159098a323083c0c885012322152a2eec20f0bb949ce18a9272a5130c5409f869f05ed439e8728af915ae12bc57450e5a1ca439c641528797522e2425d8a8ca4f749dc93d4e81836206cc7405285a5062e942808b16a50713fc2828b0ea2e3))) (q (q (ReplayFast.packedGroup 6 0x161c39e8747051e415c37b86fb1a160b9436c8698815711e407d808508f2119c23980ab082a02043f08de71bba374c6d683850bca162401b90710ffa201c823882f107a11146b180ff0cd2110c00687bb08fe012c2cf90b91b7d1f86042847908ce11cc0558415010207fc3a1873d0e8e1f846e58dcf1b42162401b90710ffa201c4178af50ac62d046af867305ce11141a186d9219d2d062338dcb070a11cc6e7853f0a8203fc221800d08fe012c1da8db695eb20bc8238385010220f42228d5f01fe19a4221800d0f7611fc025859f217236da3f0c5e50fc2369426e92fb1042207c3e8876f26123574222883d863e0a1c80747e18bca162401b90710ffa412497d86f984c235f2190c32121911116339810505ce0b3a20ac53f0a8235246a68d4f1aa2354c2c4803709ba41c43fe9049105e4bec2b1843f08fe352c1dd82571a5902ae23c809d0156104207ec08325f103ee04e8410815717b42cc8085082a11e42338473015602740fc81ff0a7a075407d8da51b4236b46c684dd03662c3a07dc0350b1641c401a858b0ffa201c824882f0f061f1498582611af2020c05387e11b2e364c26e8d792612020c1ed80a707be02942b1820d0172111407d80fd0df21f860d98d828df314c465182e10fc21eca055c0350b1614fc2a082910c0a36346cb8d951b26364426e90710ffa412441792fb0ac610fc23f8d8f0776095c69840858156021467c8291050e0a546cc8d551bea18162f68599082b1c6c5a540ab968a36c40428cf9006e02ac2c89071100e1f1498583171b0d06de8a99308823f16449854085823e37a422d846b1bc237b40db808509ba2bd20dbc11f1bd211cc69380ab02b2361c0af8cd1007e4b3a042c11f1bd211cc69380ab0a7614fc0ac808509b2361c0af8cd10d2206dc10187470a7a150402d80591b860c1c1ce8c29061a2fda042c11f1bd211ac6f6845b1bc20fe46ea84dd07f237545a28db1023e37a42398d2700760e4c3fe882f209202ac0db814108b6378407c837f195214ec298853d088a158c3308b4101760f7c0428415092220f462d82130f61105608f8de908b637845a28db108e6349c01d846b1bda0e4c3fe882f01f211141bf8807036e2d041d0800d0cca157c2b180ab195214c40428c7d10021dac401884f0c0a1424283820b0df21052302c2130c0a10525a0c11f1bd2116c6f08b451b6211cc693803b07261ff441780f9088a158c82483d915e906de0db8af587f237520dbcb451b62047c6f484731a4e11ac6f6845b1bc203e426e844123f231f208fc11f081637b208fc0ab02b214f42a081b70ffa20bc5a0811f1912119c0228de108fe4d1c6e18af50275047e0558b41095a06dc401884f100e1e6427e84a7168a36c429f853d035214242868b9d1a4e11ec01d838d216a359c07b82d9023d2e7623381cd1bc2366426e86fb1baa10046fa4b41836e1ff44179049015605646448467008a37845a09347027607345ce84011baa1374220843f0016158c1ef53478e7a07e49a0c2e906f52d062338de101ea04145a04b9d9bea13f43a1873d0a7e366438f86fb05262e720dbcb451b6206dc95f4c898a7a13f42538b4508f614fc3388455003602ac693816119a200fc0ac92ce968b101c2318de108de37a405584791a4e0584668839f1b8611fc23a8ded0a7614fc0fc81ff19f207440d78b47096e2cd2302c7550e9e18121d4c0510b520ea25a0cd670cd2110a52ac4dd16822d141ce8b368f2b446c3634791851e4b1a3bfc31d11350e8e839839881571e446f0877f1bda0e8c6ea84dd14aa36c405591f92612359c3ca8d2705ce32228fcc5e110661dbc40e880307be000c1cc4c898f2a349c52a8db10efe37b43c88de10746375426e80ab0b1a178401e83990ffa2004824882f0ed60f7c98480871ace35543398105059e0ca46cc86fb0526182a3caca551b621e446f080ab007603e41cc88070f32047416e8d868f2302ac52a8db10a7e14f41c690b51ace119c693803b01ee4d041cc44898f3204621cfc53f0a824cb2055c0ab18fa33e20dbd1f9077a370a055ca551b6200dc1d18dd50efe37b40418383015614fc29e81b71bc20e3485a846708b6359c6938de901ee06bc08c87910f2a1da4401839323f20e7c6e141b78efe29546d88037074637546f680ab040614fc3a3854109ba06dc2398de908fe370c1dd91f907261ff441793091ace0c1c81741b79bda0e8c6ea84dd036e02740ff91a31b6200dc0418383015614fc29e85411a4e06bc07c8b4102322cdc3c8839d091129560db80ab040614fc0fc854108c611bc23c8de11bd2060c23f932d1b851dfe23b81b7040607e452a43fd8ae60b321d1cc891bc20e8c2338d2687f715e422a43a38a7e14f46448de10a820e8c6fa85eb268d0e8e1fe8cf900664ae46aa80810a7e14f41c58c891bc242d46b380f7051e0e8c6d883fb1bda06bc053877f0f2a04621d1c53f0a7a32246f0854107464d1e1f88021268719c422a43a38b1a0dfc95c8d550bc60ff467c8033010214fc29e838b1912378485a8d6701ee02ac2b8857908aa006c86c907f21721ff44038dc30ed21e641d1811d057e1eea1fec53f0a7a0e2c6448de1216a359c07b84011bea0ff46d8858d007641c49a0c8070f320b6408e4c8999120fe467c4c89a57232246aa52b98a7a150493bc0990bee) (ReplayFast.packedGroup 6 0x83c0dd44878ea649d220cc53b0a7a316c59b850518c10f5e3a9821308324a42038c3bf2275013e6a681f903fe16fc027807108c6365c1eb8cf11bb2028c089847503a216fc0518de7035e14fc29e854107e629546e743d780e2118c1eb848708ea3772243c07108f216fc6a6807108fe21cc07c84750b7e21cc6a6804f00e2365c1e183d7071e364467a848700b2010c58c86f90066434c2028df0890f080c29f81f9030633340b08ad287af35341e18d9700e20f5c23f84fd0a7e07e40ff8487166a11e40e8448788fe14ec29f853d18a2140462943d789fa35341e18d9700e2118c0278d9103f207fc2df8ced014606bc08981d107ae0164243815924dd121e6cb81f909fa07fc2df807108c633b4051811303a206bc0278203030a29ba1ebc113040607e40c18cc702c229ba1d0c47f257901c62df807101464cbc6a6804f19f22bd42df80711a1e21cc23383a10b12353c1fc82611afa362c6bc803d08fe17841cb87fd101241241d5800707be137423b8d82874309846c0407180e2013c089820303f203c40c2807a870303e407b8d60817703dc6c34071809e01c441e809f82c6058465c40718226013c0fc8203030635342df8af519f2162401d8397100e1de43cc87fd0e7a14ec29f87470a7a15045698ad515a22b5c5138b4b00e203e46ec86d924f101c61d083810a62046405d8769041e06441eb8487194e332c6ec80710916027c92b44878a62121c23f8ca520be138a5a5c11303f2080c0c1853b15ae14f456a853f15a600ec1cb88070f32117c33884551bce03d46af4a27822614fc29e84fd0a0211ec08c867101ea115237cc1592599199633986988357073403e404f84c2315c13085bf1b2e338405180331a9a0efc2c4839710021dac40387c50f061ff482386f901f232846c883811a9e14c41319061197235ac02c8b4b1b16420414a82d91ab236fc6a38a270bc6020483f92e5258e1984332860704e61da40c781ab0c7618e405b804f21a136fe1508329236a15c413f4b4b8b321c6c5a585710bd617b48538d791a8e0a646dbc28710d536c62cc85ed1aa91be622d86f89b5b1664867871b0af2185a6ccc03f1b3136863a991909b3301649674d9784c236441318cb91b2b00fc02c907a9b270234150827c9b2309846974d8f85ca1a626c6c15900e9361e16c910e9acf008400980ae968f140c5a34d6380020e5a58cc2dd1632315e2378d709633358c6a683c305b20b7408982030e7a14fc0fc87470b7e35640c286d9163235f423f8ad321ca315a6b1c2dd1b01357e887811924f21a248de8adc9aaf14b40e84d558e36185a6a9c0f92575354601c811c9a9f169c2d28d4d84c2352e29f85411aea0eec6974d4984ae0212698c657057134b604682809a4f17b40814d178a7614fc68b9335155d345e25584b91555343e051840d266521ce439808499f30f0c1df8da899a3085481f4a278b0e4b8a051c08519a2028c1308d8a81470214051887384c23422051cd0f0bc6028c95c8cd119f200d4042858b144e06a44394a279a1e178c05192b919a233e401a80850b16289c439d2c70f06201c439860704c217241cb83f31ae1289e0518cd11a1e02141fa85e3257233e42c58a270c16345c691c2611b05289e2f1808104061d1c4369047261a09cc131831f0532098412b8d2f1972111402c8a269a2f14ec29e850325062e7a687c0a3257202141308d4699f30a541438d5699a30fdc0514ca9a4160e5a651d071193f48340534c7d841a4872607c47f1ae90e561e68394973b012c02090768157010496640a3815611dc0514a27860a09221cfc5ed050502969068396814702ac68b839f08ea343c01b80850b120efc1cb87fd070631f42048d2b0bc214ac2968ca31a0a2c6468d8037010a16241df83970ffa41240418d2b0bc20f7c2708c7d100e1e0c9878383193e02945ce8037010a16241df83970ffa41249878417100e1e0c40480830a7e14c41d580a3009a013c513820d181e0362651c7bb0cd2117c68d40a5852a02921cfc0851a26150429f839e991302845c8439f87760e7c67f825d195d31f629f85410b4e169467f83bb1a2530a659e850118c92e960be9164973b10f41d08768968b02e410a8b41a3a6036257ac2611ae120f61318cca8fff041416747e181e210e220ac05b21ed03f62f6861681f745b432140ab813a02140fc81ff0156348c68b81d1010603ec69584150fc21ffc2318d0f0b1200dc83887fd100e1e0c05381b301fa342a3ffcd23013a07e40ff81d11a36137429d853d161e2e7c0d992831a161c6c5d247e181060b4c3f0882f0b1600d43b687c30f02201405390710366343c685846305ca346c1c28d048fc30b4c3de876d8b16167e01a8236882b02ac6918d17013a07e40ff81d101f634ac20a82911a1510562cc871b050e2d34680438589ba4c2207ec71b105e41241b680fd1a36137497d93090bca34141948d0081fb1c6c2cc87430a7e07fc29e838d216a118c22d8671068a343c68f90cf045617b42c4803720e20f2435c85830c2e1ffc2cf86370eda173207dc083010a161c2f080fb1a36118c687803720e21ff4403880120921e0c3b583df052a03f207dc5e10706021426e92fb103e41243b787fd10da4c2486c8d051a1e167423780fb1a020a542c390570dee1bec685832905ca0db207dc673010a)) (q (ReplayFast.packedGroup 6 0x1cd43f687f72793353c0f28324a78f067c8d1503f897640fa9e2c2bd10d21fc46e953c3915a4a023d0c1410f4249d29e0c13903ad4efe09c932691671d2c25c88b2a77b143c97c53bb898a361a266c4cd03094d261119348a773102c5134f8b9df60b647c55395825a43f22d4c2c5272a0d02028c0510b514ede01f80749a1f1d3c68753b5842a4b3a9d9c4252405420e2f09082a76322b4222847aa75f0d3459753ad9f9a3f741df8fc2902b20541e853ab8ce60b329d4c44b09414e9e5f98bed09fe2faa9d2d3a507920f3c72753a59fda0f2c72a4e539ff63fac1e68e52a747361c8734c938a02324a93dc5b30765439e93d90e6a7434e8c9d093a5095626ba9d1d3a313c14e9625a93a0a747273c25489b8a743272c25789b4a037406c1e09010a66f0e7420e8827104620ec429933723894e7e0458089040d011e02380aea73b043419582c8a00b1a741ce900509214e6e2f88280a45b0af49165399812a081a9cbd397190e12a46345397896a12ac62a539583f60c129c9c51309e540c68f69031255d12961cd84a4a1630e3495389daa0af14148589056a6ff17c413f43098c5a18c43a2838d26fe40641148308a72324c44978582a52b08ec94a4829873a20a42a7538f8b56175a414c8292391118611186250c4e1cec3a284cd240611842ac46c3827e1a7c361538d860a0c0c0a890a682d71d3c08a850502d5112622484a0a71707ec36b529188764a42226c44d07c613ca9c4c04502754e1e2f38616a64f14b40eb5245845208b4181416b8416152c42b88550f3a1e9c993816a8c5f374c1a9818f248918ae317862a8d931324364513fa27e05a29c2d3810b054e0e250849d02a60eda9c0c38d071212729bfc22d071a19ec2c148e591c623942c1494b9292252c2c14943927e250c2c14b9ba6fe2ea42548b9aa6ff12d42578b968d93112486d46c58d921c8c36244618e8a43941d990db08c24aa29bec51909f14dee34f9135057a44ec44581dd0fca353a90fc14b243d4de60a584c924a5122e2458548a6ef07ec2524ca5827e32923d7c6dd03221c043d781b885eb1f9c17a5371a6e213629bac13f096e1d3c8ed53738b960f4a9b8c44725014ba60cf851b09f146a628e91a88d874ba4361536f8ea6153a9b6c1550611123e0a1848e8e0f141492483590e0d449e893854ca16342c42a5448ba162122a87bc5c721ed4dae37f87290d854da61b08369059d4a0e9418c630976325a87bc21321ed18f63a8863ca6c712ec0a0936286cb0b141b2536783f60c229b2c20f230f0d3c8c347eb8ea61faa8c0c11523014d8e1ce93618d3a1242446c87511191fae10987eaa6bf1d542a7535d8eaa151a8c0c20b230205aa9adc4d30a421562802c1eb08391fae94484b90fd5398e8028e62a6b300f483853578d3e0c5436350f78eaa43dc2a75355821a081a9a9c4b117351e863d0816ea6a3111c26c45a98b520eb29a7c16f0f421b0a9a6c155060d4d2e7c48f7d077e3e029a4c51f22c14d1e25b9296a03b39d480a83c120390bde3f282f6a5270434949533587e6100c27c53338322486c923532fa54a13e2847c4c5211d05c622f906282db05c40ee816ca64f07940dc531389a64c2e28f8a26a5f3131451341bd8a0a492485881bc9bdb1d3c6f652eb89b2115c25252e380c2093a96dc2e526254876045921ca59f1d4c89d52bb834a0d1295cc065214d416634f9059207d398e7378e631cb54a960d2819f06d94a86031849707714a4e19582cea50712dc25c8c68a4ff12e46d052798e961b0a937c4b9174d4996008801900f148fe3a982130972153a903c00f240d48760e180aea27b011489e520d896e476a905c7730731481625991aaa137004484d5203899a48f28c2d185104d20461ce917b092220e44084815902a153a8f0c32f05054756269908ea3a712d454351c5873a12428cac1050599402e1e383cd2015459e2688438a287154421c513d839a04ec01080aea27712d43ca854ea26b1a7c363512380b643d2889d11b0a9d18f631e86c7111e21ea87bc85910fa18f2878c1090599439602d83b6a1b3006414050d380360b42868c03521a5433e2689166a17312cc97550b58426480a84ec21123a942461069122884317bc21048198b1a2062652c4b7194941ee01d9070a0c300dc96d505f89fe49fa82bc20f252540fe10892049beb07d48484df186a2444a6f6c34d22850e462c683908df3140437c4de981ca49521ebc4ab07ad35562cc8d5480e316240384de7806e41c26f0c4d5256937761108180826f14b409b4dd986b647126eac373213936461478d90805f00f40174dd386a64a826e7c51b24c9372e28c91949b87146c8f0437f86fe43626dfc4d12549365e3ae90f0872b16241ca423f8b2208fa6c8c0812089361e35a923e9af3165436a91209ac316ac2d687489abf16c49934cf58a2e33d26a7c69f05e9343e2a68829083933d62238ce1833e13da653c21722793296037831124f9328603183b498af07ec0fa81d088a7006c0a784529697017c1034b19a1fe093c0a3913491eb47ec16748f391e623d42c144878956121a426c84d10650b8615e82e08c5718ac2c14af58c061d343214a558172187420e4a27844e1d9c2ac423f807a08fa41ec08d05051de610d837a8ed3187499d46f98322122a298c20f0371138e10a929c8917) (ReplayFast.packedGroup 6 0x4ce4a284941841a4742445c5710af20b3c9c648618b8e099a3fbc2851d351fb62c8858b1f8d1fa62b885690ba91f962bb856f0ba91f7e11594428fa3361c95c934c8f7305349aa87938d560c12335ce911efa0a1c76545a1883e448a17bc4b50ea6172c189823b226a44ec44581dd05ed161e2f1860a8647480496342f38a7e1504a46405380a6196c2a082f3199a14ec3f042f384be360a0cacd49009d064e2c986530c2d014e6918084801b0c3c15e869f0dbe1d2c3f287df1116227417092790d821c0437f80390b0e13f417987f31ba64254192832303ce07940f48193032a178c1448d4f0fee1fa43f686390b42172c1318257001a04643c9876b0c0d003625384b9096619ac006880f10161dbc02988608cd7289c4a0400d801a20dc3dc8053888219aa006c7d1001a09cc029862107490bce36f874b057a0c3c3f2869f11161b043f3825705e51f963f287ef27915266282820f2475525e354849ca92b1a3433f8582a92718c43a4549185d20612a47c2e520f952362d783b28d5b146491441a383461ab20c1c2170305522e22384f4a91320241d24c899912293a90dd21b0e010fb6375858307da13e2670c66f0ce23382a43c22106f54e0e2d792d6a087410ca3c45eb871616642f546ad834200aa228c6eb08a2160c1f484f288a311443569382a7270fa49c954858c4e4e3a82cc31520b1470e0d291c28dd71bac3778582a90716b43568582800714e429a80028bd717ac2c1464b8c961d22a40c5390a6a021c2f283e0a8ff14dc2998c3f172e0d446424003901a202440e87fd07b6000c1cb54798a7214d4a3c40e381164e7c83380e3276d51f629c85350bc20f6296cc5390a6e4b62a3dc843097d51e604183da909b06bca3a884d0a1151de0d78508a8eb14d429b80f9088151ce1ed90491095041e083802aa8e301341d343df8bc20f7aa26c4cf2899048605f8120a8d71aac3a45059897641623bfc21100d21dfa7bcc4bb26ad3b36032946a8ba317442e785829c533de47bd83c71c513b1e7638ecd077e3b52a37c50f09a6289aa36caa700d228b2a35c5bb076d51a6037806d13dd519e35884a2a49b0cc492654658ae215a42ec5463a3f60b2a71cce391c6e0ef471a546180d229baa2fc5b1049d223644690e8a8bb19bc3368748a8b708341ad80a103751136375844ca177083485d515f817e457a6c0cd81040d5166310823b110d515e39786c68d4b1a9c3528582a8ab1d8ca1754538d3a12cc3635361828212cc9b0509fa2fa427a927c211249d51463aa92968fa7171c3a880b7213e1f4c6ea544f8ea24a5c42b8859111e21f435f872f0c89126624c80630771513635484a2a8970ecc93d94498b6e1d22a23cd610ba5511625787c089af1d8426b8558a88708a41575441a1d60aba9a1d34308f550fe02f83b4a7b3187c8fe52cb8c3e0a7c3e991fd8ea24f62090c62123fa048414f50058a720dcc31092cb053d1f0630e87510b8a191443d88811076401208bc7c1022d40164159004a87b1714363543b825e074aa1cc92f126200aaa1bc5670ae2185aa1ac05b00ed50ce106835b01424ccaa18c5e90c2d50be1b38778a7b71d449ed52f98a424be2a16c5d10b9e1b8a090c82b0fb5013e027808482370484002811aa85716bc2eb53458eaa4d12a14c0f901ee3e7aa13c5c90c814b1601692c4a0c3163483044498d5a11229adc22326b5472631091c888a71ab422951a98dce46a2364c6ad0d914d3635a934ca57316ec95c4dcf8dde373a829c38920a548ae91a922a97e30dcc5f854259d663aa41df8ea6a7bf4f7c9af506da0da3f729f9c64927e5508e2e385cb2843318c62e850116753d4e13082531ea5475e8eb9080a27f084c89f541f9e82095c7f04ec3a83a3b0a748c29505123a42a0ec29328394fae9f58edca83b0a541448e8ea8370d3c5a9540180b25002a07c291050a3a0c12b8e98a32f465ca07463d8b8e18f207dc75501f64d72a0cc5b5049545162f2914510d545be3aa916f0c85505e1448f6aa82b0a4474d5413826a061a711d41304be094c71154139c9a09547a254119d6a0a1c7b653ed852a4fb2a07cf85050e3b5a9d2d3a51eae095473a53a584c6095c7114e53a74a394a701ce03077e38228f7c08723dd3a0e14882851d05503675e82871ee137ee1428dfaa81709547445409844a0da487c53f9a80e0a1c9fc54079bf2095c70453fd823e475c95f4e21a80a4ff413082531c414ff69fe8e4aa80b097c13182551e85500e2c5858f0b224052a00c5b5214d4ffe2da82a9214d4ff612b8e1aa7f73d141448f24a7f338bc12b8e18a7ef4fdc72a82571c394fde12a82631e914fd683983dc8917083c24553f38b564fc62c985d69e7f391c12a8f3ea7df098c12a8f28a7db0a246fd53eb850e3e22992d3251c15465e1449196a7d33df41428feea7cf40dc0c453e5850a3ff29f1c2891c494f861448f5ea7bf1d5499c53dd852a3f92361c3150d85477e3aa821323bd3dde14a8ec09d873b0c1438f76a7b74d7c2e29338a7b3171432253d78322140429853d5a6ba4f4e8b68640a7a30f0476753cf8eaa477a9e6ca91096e2e328e9d2870972474a9e5c44b09b12ff692488b117f94ece3a293b2a70b166433252378d9213249c25113a46e1c02243c7530956444c243409b83f6080404d90368fef0dbc34f830f057a)))) (q (q (q (ReplayFast.packedGroup 6 0x85492c854c89bf1d84268851f2692305209fd4e711c2248a07dc2b109be04fc29680fa86fb171c0f040fb856603eca6d8911123a02e430e851f123208543aa8be3121d06ee3a880b90c3a171c8ae413f89be04fc07d94db037624d405c894f041a0df2290c141095a476a1bec2b3128e18743a68be3126106ee15980fb0142083427e94db07160e341be89c313d202e406b87870f4e516c0dd8191134e470c4eb437d81f6028410684fd29b60df429089c7135602e40c7834f23751486050820d0e9a180c45494e913350df61c6838b238603ec050820d09fa536c290835d06fa0d6c4e380b901ae1e2c42c90d7218e27921bec0fb29b6431c1be452181420834117898312e61d34301835b26650df605084fd06fa46244eb89e9122a1be21bec9df13ca27543a69134827f04fc26f436584c6502a09fc1a90566009400b80af0a421d7407d84fd29b615fc2b6857b0aea0df41bd81f30442441c292894311ee028409f806902ce37f4270897706220a0c1b2898c8a4b083429280a10b820d541a785c321ae334442c878b253201a447845c391f225e44d3806906ca37f418889908b8302848c48dff00d223e2292c57f0ada15ec2ba8935128e239405c921321ad0df637b84fd068e0d843ca851906fa251c4eb89c301424a648aa86f886fb14cc106837d0eaa462486b8935127a24b442980b90c3a1da40c886e106de218c8b785c30b821494423866121051e56106857f0ada15ec2ba89431382268c05080b9031e46ea09fc389071a04fc0a0898d2502272a07dc0fb0a3e235a07dc0fb0566236207dc0fb117a083c27e87550a9a215443a879511b6230446888cb118e0d6c1aa88df0d162312463c38d0716470c46a9263118d23463aa84fd069e1f04463c52b11bd1f0630192ae8f2b13f407d88bd29b6234430e85c7268914be0f9837a81f7536c468853909fa0e2c1c680fb118e0dc43ca88db0ea61a7c15988d90c3a1f0442988630db64c5446a86dd0a5e237a3e0c7530a8e12d446740fb81f6236c3cad455118a08bc46040fb87120e3494088d30436536c46884ab0f2a23141b390f90566237c46c861d01f6180c460479587120e3494088d30d3a12ac3a98319056623642e387950a8d137e26f82b329b6234446c88cf20b2236c21c8a27098a129c3e088d2a0b3536c21c9167144d137e26f8e6b20b143de30e90f6a34b15fc2b68387071a537c23d5059a9b60acc82c90c7087141662bf856d06ce1a64a6d8dbf056610e2735c21b06d643e26fdc7510b8e416226fc025002e02bc26f48e191c2279260ac029070e005c1c6847b0d2204ea48ac20d0f561e9c3c58855249230544e044df8566137ca6b856d0af6185a470c50113b5137ea6b85fb29b600a400f8025002e184c26f820d0d2a238449a8947017250e4a13806d22d523fe3c680d891c30834a7744e19bf637fa26fd4db29ae1c6ca7686130eba17ec1c688ff1222247448a853901721874a7a890b06e253c46cb910711c2084409f806901b21e144118775234a138426f8e6aa9eb0e241c692811226431c1bd8919041208849e794f3895a23823bfc7510b8e1dfaa78c22f120d53be050822f12f230744b754ed87160e3498f54eb96524922a74c0b90c3a4762a73d4e70a0614144ea54e7923213fc48a4525a34a149442e54e58296127aa71c6a92701538642c878b2531537e09c8698a7b712d49ed54dd8446135a9adc75b26b5536e31983890716032c2135001a9b240041448f72a9b30a141498f86a9af0e1c1c58410a00f0f1c803505581964152a6ac3430e6e50ba9ffc217025a074a0a8c6ab060a0c0c101815127fe1d22559c21b1565534e10b9266a9a3065c29354cf8296133c0c254cd950212dc5b154cba99612ec25a8aaea9972fb425c8aa6a9934a9419990caa98b531418354c78aba0f72a62c5b70d6a4b5a8c2d18523910bde34f82f6902b1d542e284b51029530e1078501224d530625a85cb102952fe26490da916322c46e954bd8a0a083c8a654bb8b6e1aa496b522b8a2648aaa5cc5e70bd21d22a5bc4b9027e0c5493e47578eae1b62973c56925cd04460889062a7531aa49d454b58e8a1cec36c46878cfa1a1c2c154b38ec63522a58c739094149be9378a8ea95f433408d54ad82961aa426784a0a957083c280854ca4e34d7c42b881324e1427e2e48755096e427aa54c21526dd18fe860863ea94f529c036806f13d9529e50c8069150d4db635a936ca94b088482851cf8b8a473aa51c6f106895286290875b0ab1527e20f8ca0a93b107c76645f7813217dc140547ba8f6203aa4dc65b0bb5510e00c801120ed50f620f83b6a7931aac8db53c38d3a12bca1e41bb831e0d4c0dd53338a064cca9ccc763290d4dee9e1907c908f083c28090bd108e13929aac8051bcd4c662b9856b0bb147fe29f91fea4f347ec16841a18342113c27a5221854e429a8e8c5911bcd041e020810681b70a8498c810281ab03540ef80daa39f12d43aa937aa35302e49108a5489cf153442384e6a27702e485551358c0650ca86cc25904ba1b1a851c6e92189222e13e827f0042222a7bec24b049215c486c4e91a7a6435a006c34d001914763b187788803067c8d4851d214610040ea4d8384fa02449cc4d4fa39e03626a4c6ab0db1059e18b8069042204540b390909a4712dc2a74ccd8eaa) (ReplayFast.packedGroup 6 0x137c13a84a7070e0e2c1c6891308f6044c09a897109ae272c10788690d122744282874f06b21ebc4e491c3133a1114317912d057a2622434c7b31226137c26b89cb041e0e342538275070e11ec09a8971022615fc2b689cf0d321d4ca7689c90322140489383551271135e1c684a704ea0e1c23d81350afe15b411184d729421a623d9c4df04ea129c1c3838d025e11ea26fc275094e1ecc26f8a271395137e13a84a709be305443484b3096226e2434c8fb095e23ba26fc275094e21a426f932b234921a613a84a7254623a23d9c7b30afe15b42bd8575095212dc47947b3935e12b447744df91ee12cc4f04275881609d2261c21711bd120e261933d072511f62e3904c84eb137c3d984a9095a120c28f853708fa09d415d93a111de44b4295852d0a26261c4df890f13620dc40a1874f0322083c2158437295626b447888ce8f67120c28f84df08fa09d415d89b5274212c447b912d0a5614b4289898d13ca24644ea81430322139429b84fd0afe15b42bd8575085610dc4e088d7041a02e43d987a728b6250a241c51f09be09d447c848309ca196429b847d057613f44da93a1096223dc896852b0a2626344f289d50d421d3436e886910ea4374470c347273113961b988e08907147c26f827505761d5425484ad0a6e11f49d088ef225a14ac2968513130e26fc48789b106e21a84924820f0dba214c272848310c523e628f84df13be12a44db48f1a29e214a423c39d2391196630e861f1382536c4b144838c3e1864399872b0a6e0e241c58191108e120c3ba80b1084e03ec4ac44e58eaa187447844df89be129c46c94e30a3e139432c88ee91e3247443348e181f6258a32cc9b5097226e2272c4a729c6139425b84bb13c1139625388d929c623dc25a88fa89bf15fc2b684e5068e14ac26f89cf0a3e196448983670d31196628989cb09fa23e226fc6591396148c26f465984ea139429589d1068e15fc2b6857b0aea1964479869112e22384109874f09fa0e2c1c681150f5e27248e18ded1339196629586590d2225c232cc2bb225a26244e8838b071a0af44ce91c306be27248de891289cb23c437b8659139e13944898275057613f42bf856d0af615d428f85131396272425c88f312460d644b88911826a0baa47cc923139123c629589d08cb313943b1852b13a223c4297865891e31d3c26f89ca8cb31394489852b13a203ec4ae8275057613f4012857b12720a041ad833d283a40c44ce44e58a4614744e584a70afe15b42bd857511e109d632c84e504ea2382478c9cf097223cc10b812f11bf073c46dc1fb030909d627282750a3e236c29694f31231236e296891909564e6448f44e58a3e236c48a8275095623e40c884b3095e1ae427e852b13ca1d2c49688df11e200dc1c988070f3211dc36e857f0ada244434c870105a6229c08e881701f21392496c4ab0afe15b42bd857506b6250a48ac8db0cb213f428f89cb0a56144c4e889c9122a248e3a989d10dba1c04453891d90b652aa48ac35b1271236e28f88da92230e241c68f0d08fe3c3a478c38707120e3447848f98a262752478cfe908fe3f9a46dc65904ea236c4f089cb273223a647b84b11369236e32c827511b5237e1c4838d1d7211fc75d48db91b615fc2b6857b0aea273c9cc88f3096e26ba46dc4a9095a4e849cc88ee8cb309d4253938107120e3439c849f0aa707d41bd4275894e154c169827529c61c742bf856d0d3109d62a982d3094e15fc014856d0af615d432c88db059a09d447984770f9708848b942758afe0b4c01482cf06520c7c1c4847704ea237c47488f10f963aa416e8e7c91e30e241c58f1b05ba3f2a474cf6105ba3baa46fc38707123ef416e8f1484eb11fc13a838707160e3416e8e7f1e2e3c7c77687cb810600d42c882870bca41c497887fc84eb0e1c1c5838d1faa3ab47b28fc101060a1c2f28275077a1f2c95f48db8aa6236c23b88de91b7154c38e88db13a1237e1c4838d11d20b747c7847f1f2119662a982d30afe15b438e86990cb212c425688de91d30e241c68ef508fe3bca46fc51f136919662a982d3068e13f4253857f00520e2c1c688df059a0b3c355868923860cb44e889c90ec635241af8913022a082c3d7874d0e9e27344e5853b0cb1237e2a988df11c314b448948df82b20b4c01480170352045409d83171ddd236e296851f0a26244c4e591bd139123661c4838d29c9154e2bf80290ada1c7423b88db0d322364166896f094e538c4b884a9096225dc474855322e5236e17288d98af60e1c1c688d91d3e3bc47c6942902c643447d1826103263e8246cc8d911b6009401e83bd11be3bbc73b93fd050e0a541298ee71df24c7476f48df88fe009407c83bd0b224ff41cb910f0ffa201c0b188090f8a3a748459081050e3cb47cb931d1eb1236e1c383891f3a3bcc7c7803d0b2241ec8668d5291b300941c38389071a3e7c7d28ea11f220ef49fe8253050e0a547988f5b263a3eaa15ac2b500ed23560ff8748870b00f42c8838491a70a547574385a5a20e12468c6530bad232e3558302918f067419e48c5a9c25142460cff1077e3fea45ec01f002e41da454c4370bad1e563a790568ed31da4723879504c239ba3cac56d0aea41023b4c25f0ada15d413190411fb919863b091cc8b8711dc20844dd89ba4b522e0c21501ad120624084e48a4b)) (q (ReplayFast.packedGroup 6 0x3d22480c0230afa08ac00a890113ba1d9448180af1d86064c11e4903845e50bc4ba49018462161614c858491f7088487c426d856210e2118c231056209b247ccf5320d923ce2e3864491e308b448848ef86a60d6c49548e791ce23bc4958355121923be1a4834b11f9239e493896d069e2412461c8c3124e25b41a8897e9187230c1a683571255230e4a68349135122e60a5944c8f531d5430e915b253109b611882b304da1ea421c48b79e8a1f7e12b8fe48f5310cc989801d002a4b343ef42c38ade08a42bb82c30f51228e16184330fbf15bc2bb85d70f8308a471047ad84561c1a17ac06d00de22e2161c01d002a01da160c365280d09be74282551bf909b606586330fbd08f6114823d1d0e095c760423d845208ac1438f2704ae3dd2119c11500d205b2118c925046208bc47c423191e21eb4477801d045208ac00a82311e4e095471387c100e508c61188233116e0bd44aa88ef1146254c478826f04da0a24461825711ce0b0c160823c91cf08b42b785771f323e6c32985d491871eb447388ef003a08a400a87c1118601cc0348e1c91e3228c4a9837511e1228e3d688e7045a08a49b6895b028223bc17a8955004e08ac00a88cb06060c044b3869b0e7207d4259837b114625ac7358369120204ec4a88925031e045418d9181050e3ba2451c7ad11ce259c259814111de0bd44aa86df0e9623cc4b288a311ee2492451c7ad11ce12cc451888f0d7e17144ab48f38f5a239c15b88c3042201a418e934e8f5b08b411487ad223a254a3d6c8f30f5a23e6348895091ef1d3430186fe91e70884478412d845a04b41b382ea91e3259c477857d04560c4c47889650fca171c7b58fb91aaa3f94144892491e30bd44aa88b7045a008c114822b002a1d9415b837b124a230c117895106ce240405780a11d0a3a3474e826f04da0b0c1608233046208f2477c34705ea255411688ef12a20bac34a896b06a604e448048ef85ea25541a489248f83259c114822b056e25943f289250b8e4fdc7ba828701ca3b023d6c22f12490d163a687c085eb08b411582f506ba04fa17ac22d045604fc4a8822d0456135c48081a512be06441a3836112d6140c1a288e7249604543d688a7034a257c36e822d0456135c480850305ea43744b0843312c90d164a88345262625821a2c36112d608b411584d7120206948de895e834b06941a248e98c5a0aba297c73f0e720d74297834090730e744118839083a1cbc8e248e186d6431246fc49314f923661a0833d11af17d469648cf9562180c55a48c78d9a1b4c3a448bd98ce2ce42818c5a8b7b1a9c2de4869808601da2e8c0170dda1bc42e8482991ba01b44dd4819806220621a2c22d04561bcc1a247f3888e52b23f1c1550d6a4bac6c347b38f66393c1e38fec8f670f041df8e548f5f3f7c1448f668ed30f1c7de45759d660efc754456d9c820efc725438b87820f347e840fba7c63932012d24f00d62dba00fc4270871005e3d780fb003e15b42ba8017225e175c012807980f23882012c01f002e41dc1c580250ed11ebe07d912f002e0adc00f80770ec11da626a87688f53175c71047618cb63882383d3ed26491c161e68f7e8cc31aac183454b8e9e152a32cc35f0ef118be0ce94d48aff397473283bf1ce515ee2e583132769156611084e586c243e226fc36b01d6075a26bc35f118d120618b831d03c10e2e45e838a871b08548a3438b81f60e2c8978e20871715b42ba85d88713188441443878b964aaa1b1c765285d0b8611c915e84eb0d8c91841bda51252dc12e9356837308941bd413f867a0cfc0f980298e6e0dea012c029070e005c1c4838d094e09d40129381093e236439c81f508f604fc9a0813a827f129c13a802529c639ac8d2402584ea129c0128387002e0e3426f87b3037a135c330891908f61a44344811312ee27941ac848113be0b8409f89d50dba06e43d688a70e0a17ec15b80af29ad06e60c881b9041a0adc46b42e1837a129c13a84df09ae198434489e50f662464348897706b20e341c3847b022615fc014838b2386268c167912d131a0af46e987f30fc60c2c1704481837a129c13a84df09ae198434489e50d2225dc27287b3123218bc29b857f00520e2c1c686590e9a12048e184f313460b3c36d912d131a1a849e24481837a129c13a84df09ae198434489e50e9a19643d989190d2225dc1ac84e50c5e14dc09f89d503221b7486e88a7113a205c24088628a631d842ac44d789be135c9d041bd8c5e1ecc26f8275094e15fc2b6857b070e15d41c684ab037a247c23d8113026a078434c94ed13b214c41aa894a8a634f5c3d487e7044203ec4b4857f005244bc298899302920c049b490f88a630c2c94a41bd8f66137c13a857f00520e1c1c5838d037a1a4448380fb120644bc9e4890b059a0c2c11d8f411e5a3cec79e83851e6d06f626f88e10c5e12a413a84a7070e0e340de868908f6044c4df82f58a02083c3a787ae837b1ecc26f82750d2206f43a793990d1242c41b641bd8d221a2431784df04ea129c1c3838b071a11ec08981bd238648d42798531088a063436d8505225a260c4d58997057a050c350832506160bd43f941bd841e09d41c3838b13b625cc0de8707013a4772298c11307160e348e1923509e611140c686db225a14c43d287ad0fde229c3808983135649044cb462f8f66) (ReplayFast.packedGroup 6 0x218c39a88530fba457c49984311193492449f48c385d2533a3f2c1a5056e1a443f244d786ba008a0d2c5d91146249c1858079004608b4114822b1e5a0b6415e8ee11256069426b8361127623f44a684770a063d022ecc8a3045224a403c801d002a176446e890f12920c743f28437117e01cc45dc0691c351f96451894900f208a44a287e50b8e3d0a2ecc5810ade15f42bb892911ba239203cc2310476228c2b785770bb208c411d88a3117601e22ecc5d9121e24a245dc8dd125122ce12b8f08914722cc45d801d002a01dc45148bb916603c445148b384620a6469880f10ade08a42bb88d11c41228e114822b1c460a24451825504be4fea451c229045638941298e1880f308a400e801500f1219679282571ed5217674282571d651f0635c91d28f2b083c3ca434586a20d122bdc69f0af505463b181508f5b084c69147258ea24f0a31fc213213d184e26393a8889b1b9c9be43898ec6412a19fc51308990c56046924c8587005c14c823122610a6e3a5936a851b12a41c4416b86b205aa138c20b116508f618a903e82770a24716402788560fc2011c0231cd60a32011d0c7004608b4115828d224a239c34a828c804708f449f88fd041e0a341148023004e0adc09d852b1e8d04ee4a2828d045215dc27e850112761b9c8628689220a240c4a440af8a022172013c2310c7e08b4114936d126e0adc4a2875511ba243c471894904a6095412b889a804708f449f88fd041e08b4115828d224a24ac19f823104e20b0c01182310c7e08b4114936d126e237448788e31292094c12a82570ea6226a011c015004602bc116822b051a449449586f7004e08a47978e870c263d2c2c7919305a60af416c89291dc6237409d423d867e08b4115828d224a08c40118229002a09ac48689a1050a0a1c144823d015e23247618e87016e0a6c32b89a50eaa42ea11ec28d047a184c485423d845a08ac14691250ade15dc075822f047a1f044b6433f867e08c443282b7127e22fc05b87ad11461f6c14e872511d5228e15b88bf0f5a08c405b88fd041e23fa3d6c22d04560a3489285810ade15f42bb87ad00d2239c6cb88e490cb0a34118829910520ae231fc23b12510cfe116822b051a449419f89a1045a08ac14691250462008c114801510ca02bc4648905283a18fc7478e9b134a194ca074865851a20a611290f88f831a442ea433f867e08b4115828d224a241ca0488e6867f08ac146823100460054057941d067e245c45d863f12361f04309822b28291f06146822b0c263b0a31fc61f0eaa2f64861433f851a08c414c822b069e3b0c30982b8867b067c28b91a285eb085ca1d42ed806e4b1a146c231045a009c114822b002a0bd415b88ed067a0a344a6823b0e9a18fc26b833f11fa1b6c39b82ed0f82249c0ac8359022a04ec771463f91da0bd4146894d0e9a08c419e823b056e08b4114892b0dbe0bb44618927057a3cba176c2310476187c1b982290d2223c43f2894911c6171c34f92891a8648e2146c33d11da15bc2be82f5056e185c118822904560a34301890b04762192146c28d067a15bc2be82f5056e185c1188229045626a411d826b1e4e0a4c795428d867a15bc2be82f5056e185c1188229045608ec4808231067a0bd42b7857d056e185c47682ed047608b411584d7124208a41aa8e8312fe039434888a30fca4e9414693ee85db08b411584d705da08a4301863f105221961428f2a8c7f08c4114823b1e950cf611888ed0c3e15bc2be82f5056e185c1168229045621940d284d7067a262c48489951252140c1ad874d0c063d2c12b863e90cb23b42b7857d05ea0adc30b8865132a24a446686031215219611888ed0c3e0dcc116822926da2374477894d11c624ac49b874d0dbe14dc48789490d3a219444785c7063a514a487c22d0452232a483c22904563c9c1298f5c91df15bc2be82f5056e185c1188229045623bc4d4826b121e3b0c79387ad120d243e47789a9045a230c1a782eb02722482477c56f0afa0bd415b861711da08b4301890b118623bc1a882eb02722432485c22904563b0c7a580e504aa395a476c56f0afa0bd415b8617046208ac4f3894511da08ec4c7833d134a09ac1a887ad1d86241e12980e51c790cf6116822904560cfc19e873f26cd23b61168229045623b44d284d712360d6c480cf2705123d2a476c231045208ac13583511e4d18fe31f924685eb08c414c82f5057123761168229223923364ca83511309228e114822b050a3862414c23106b608ec48447ad845208ac3d647c18b0215bc2be8577290e23923d6c2551e4d0bd63d682f5002a007403b856f0aee20a403487c111d920a63d6806d05eb005400e80770ade15dc46682f50f834e642ec87c08f5b228c48088290e9e005400e8077004623ac46e80af0cae1eb2482c90d01422322475c2310b0215bc2be8577117e4e4405b821501b21e2c42c8d23252e239425a939912952376116822b09ae005400e807711ba2664117896d119208c410a9035207a1d3c94e854d09fa267c691819f27fe23aa46ec23104560d441358e269053005400e80770462228c480822d045623744a68829042a40d43c290b3120a135c4d4826b18fe10ac4e24905929a2374011822b002a02bc49080a109c124064f18901127e08b4115835b06a2268426b89169203240449f49038b8e))) (q (q (ReplayFast.packedGroup 6 0x117c6638393100e1e646a984428ac30bbc029846b1262080c39e853b0a7e07e43a381891996439c2b086d89263097c04f456189821582496c5912271229e0c894c285e72a9c102c2770a7614fc5f484ad17d907fe25581e0813f0814101873d0a7614fc0fc81ff0e8e32e445381130302027c2718d8121ce0f1436c82f31ae9027e0fc8203114e044c0c08cb905de014c102853f03fe138c6c0809f08be24c45698d7d05e6303a48ac2ef0816014a2b0c2f3126a15846de474385de102402945618ac202141798cc1079636722b0c3c9125914f69738d5489830bbc23a8052888711dc65743bb85de014c23584751b510eae010828284ef06541dd89151ab20b4c17780530b2a09dc295866484ef0eec29e853f122a35649988d7d083234240ff8205040607e42718d81030a03e416982ef00a61d0c39e85410d7211d46b8803b127213048918d7508fe0ef41c987fd208e20244178929088634bc2b1856111ca0eac8da8007053209dc97e910a84ef0c7c19482771a8d13062c88cb9013e0f2c96288031086130412a8d4a922b0b641dd88a78832342244ec00f2449138e177846b00a50eee1778053083211ac49b841905de014c22f84a709c6094c16e853f0a8224541dd8d1b08fe344a271c30b062e080c29f81f90e8e138c11c83070832061455d44e3862e0bbc02982030a7614fc0fc853d0a82106449c8185068e1c745748ae715be2bbc36e874f0e02229c44e885b2166138c8af89f905622a6a48ac2dd19fd1066177847700a50bbe1778194861b05f46cc42ef85de11bc1864381922a141427f8b22861b0bbc239830d05de35c46bc82531a690c3620c893b0b224d64403879905de1b542ca845b040614ec29f874709b2448498c8159060e0c346a880f507020b94166493b88320b4c17786d50b2a080c3a3859126b220043b5893f05ba0b646ac86650ce61bdc38d8d8b127624f46a3493f85a60bbc36a859504061d1c68482d51a0a199433986f70e3634ac49d8d01127b0ca41658d79060d24ee1448586927324e468482db1a1524e616e82df1ad510660fc873d06f50c36684825319fd0bbe102820303f207fc17982ef1b0235d4186818508320f148b28cb8883314fc29d81ff040a080c0fc82ef1b020c340c290e70d221a2468484fd0a7a10649d381d105b224f46ac430d85e60bbc6ba81ff040a080c0fc8d81127234bc3a38307061a119c8178d7d1ab211fc49492e125790c3617982ef1aea07fc102820303f236041de84791ae10bbe3a3820312720c1c49d893f12860c34a4d869105dd0c361798939127624fc18689450d12526a4a2c53b0a7a10640978ad515ae13fc56e494392720bcc4a1430d8e8e080c183853b0a7e056487386890d220c34177894384a634e2186c53b0a7e14f49d3830d184212b460f493f9276080c0fc8185127e058c0b29165195d24fe49d84fd03fe07e429d853f0406061487386890a7a29d40e8869116920b7416a8d05127b4cc48d9493b9272094c6a042ef88ce11e4817853f077a34d46ae8da505de0b5423f8bd4927316c42ca9040926b24d466583c11b5124de16e8d1e926b0f141de8cbc87f70fec1f849338b922c72498c263010924b667c853f0a8236a46ce83cf265a32f2495cc2918bd24a623f908a883314ec29e88bd0832140427f8b3e924f2da45b584ff16e1249625a84ab18b1248e35c949a9243284450584ff14191f8629d85410fc1247e30e8755231a42a4321491d817218748e3447d8d3a1d4423e491b82722aca2d4c20303f21b540c24553803201da247c6a1091d14be29785a9060a1cdc2a946558ec6154c3c9464b8caa192a48cc03f23e9245e06280c9024d245659285031815244e14e872b23d12436050925a92171e3406b4909861e473a483c217234604bc46d49058eaa1912481c067030d22ee05b88ba9203111c24f48ff8f4e516a478c3bd1d9d23be0318b4a91db140ca1948eb89d20742473c73503a1239611c90ff0b62013a200c21b0eba0dac20048e3819200aa46ec51711a3067c17a48cd888e494c28a938a9193016c43448bf8322083c27348bb842a4522451c001001204723f2c4c921591f769bd8ecd26991f66108806b22d647f2343c5b10bad16ce2d99448802f005c3434107802e041a3dac0172929114600b845087db005c1f646eb802e1baa3bac0172905068e00b81a28e6b005c5df46e3802e50b2352c0170d4919de00b91ca8c57005c9f3409b802e026a2ecc0170c55160e00b92ac858f005c163412b802e04aa093c017024d04a600b81288b03005c84c457d802e40622b7c0171be913a600b920889af005c88f4389802e1b8a15bc0172071069600b90368287005c81d402b802e00aa096c0170b0501e62e292aa80e719dc2748454803b005c82e85f52929005603c88a3003a08a400a85d9025a22fc0d289490286238c039831111750696451812d117e0694011823105320d744958369129a1b7c05b82b90bb201e434f874b200a10ac4994143914604b445f81a5004608c414c836711fa08341ae892b031e0da44a680b706ea0ae42ec8373118624dc29b81430eea1ed442987d928b224cc21788c8825b06942ec80791146008c11883730b0215bc2be857709ae24ac3f28311062623944a4821f025a0e2415b88fd129a251436f861f0e9a230c49b85370d42) (ReplayFast.packedGroup 6 0x8ec55e4ced9ed60a1c759444b829e112a673cf3704ae3f1a66bcf5f050e3a9a665c6292801331e14982891ee9330614482931e4d30a66148e30997b3d741448fba99730a2414a8e98995f0a241498e2699330b9433247f79d860a443fb495d92ba3af24f2c9e50c5530a61428e56983f4f947c24c159eda0a147dd4c0f834a00ac080818497b317d413f4bbf95be097c3834b6f8bea06525a5c25f1ce1256e4ad8ffc969337f414a8e4c966f0a4475a4b1985260a547524ae7852a3f2256fd411052a0a247464ad591a63f7a559d3f705264e9254dc14b0d6d28464c78295136926c64d4912a935b26c44d64a0d812a4782505c5f9025927a629f85d693cf0254141444b8896127a4f2c045030d1b1e3a886c693c71d4c3a58c9893c3180c82f4111822241f24efc5af28cd1bb60ca82050dd927767e48e4d07823f4a4cbc9970fc1276e44e92ec93b3260c84d49d78e3616644eac8730c2d272e2fa89ca8de71bcc95d49d1807e487447545a78b4e169479c49cf8b324b9c30b49cda0fa29f24e5c33104fd27260508b26938f013c1dc49c5927e09224e1c3d7146927064d48194937f1cfc1968304936b26d470183cd27a1267e4cf8f0a9377102451349b9894e4e8a4dbc8e5049d26d67628ec9078e38022f4c5e90ddb1bb409646b1a3fe1ac409648f191e23b141e18ec891e30f24478499d850615c44ce49b1a1c637dc0b18e04935f14ac20849ada1c637f21dbc5b3076d26ae4d58f191c2e0f0478e49ab93560f341df8e12935738441e38f1493531acc357812c934f0a641188279065e069405149a5850615e416845f38be606524d1d25d10a5268689f87ac933f0b647cb499d8af21ada4cdc7510ea6318a4ccc5ed0259265e19780a2932b1c3c38b8194932710ac766449b80c6126a4c8c9911fda0f0c7f34991877a0f247f9498fa03a402c73083bf1cd11c16714898f0e0a38aa4c7c3bf078238ba4c6c4d30309261e1df8fd282eb05d40bd80a28f671ecc4c38fe691b3023446c827c93171ad40aa873d058d26261278735056e028a4c3cff3079a39424c2c7110d9d260e0bb817f014525fe082802a92f31d4c25a869d266d25be0c886dd2435053688582cb029a25ba4bbd4dd087125d60d28f9292e7532c0f049718dd613ca4b7c661060e16b42e9496d806a4c5a4b3c3bb03c1024e04b80930ac113a627482cc89e313c44b3496b92d63b441438f8092d70a2414a8e9292d319349c749678be60fc24afc40322ca03c432d895f0871259604181af0066029c991811a92c71bac27c49618dce069a4a8c95116c5257e21994dd0bb525662e88194877725641dd495d8526256e1488ed692b312d42578c0281bf037c051495781e221a24aacb9b171a2e142558b8892a7141427f8b3692a32dac2548b668193165ca42804307e610b421380c900ed126e24d91ea929f052405140c1818a030421c494d8ea6085403694c08a5f0b141ae852e9297111c9c94949888e144c95344cd8446052c266494786ba431a4a2c59126b10b0e16182ae92870a842fb493f80c20174051493d80aa0bca05dc591017524ee0df80a29273025405149378b8e0c7436249358dbe0d4ca4c492d817218745f14919843606741af81ce922b166438d8653032650c49c382070fd123be1b08bde809f013c47748f5809e47d2475c04f123116ce02785b2918f013c475464b809e192a450c04f118d2246027946290e7013ca5c486f809e534a306c04f0c191f860278d828f73013c93c47b7809e524a071c04f01c51d2602787b88e8f013c47a4743809e511a39ec04f273d1b3e027945c8be3013ca2545a9809e45da2c0c04f28d5158602790668a83013c58c453f809e358229dc04f211113a602791fa89c7013c82944c1809e499a23fc04f0b01042e027810a8833013c2744393809e1eda156c04f05590bce027886e85df013c4484277809e2282103c04f20b9081602790928407013c83441f9809e1b3a080c04f020103a602780e8832b013c3a440a3809e081a00ec04f0be2007204fc04f04521c24388861121fe04b2042c589072d013e2718195009e08141c785410a7e027c9968dbd19f2021432d87e080a719cc96d404f832a013c051809f122a14ec29f84d902fa0bbc029845702b207e4102827719da24b466b41f983f2526c43941f9840a09dc2c893fd22720a543a18de4814707e410180a3022606142b040a3922a33c4a4d80a284b705648b2404f8ac20564102809f04ee0bbc029873d0e8e117c17980850db2013c2c4817d10e644e412d8d7c85e70bbc02984770b5106560ca82ef00a6081426083bd072611fc22f82f30832346a179c11329361a442d482f28983130404282571a991306102809f05de014c2a09123122a339c2048dc706fe09dc8eb43938a7e14ec260839321cd24c602c91b0824308ec0904393840a0ef41c982770a7e2fa2260c205077a09dc29f856109822fa22b0d165013d130610181f91bc1110e2b9856b0bad0bce13b82f287772fb42558be88727129c10181f92569081610283bb05de014c10181f9094e11dc0c24205877614ec29f90e70d22129c26082ef00a6117c6d2809f04ee1cf429d853f0e8e150468b81e10db2448c6ce847f1556300c25b8204813f0bbc0298931013e11d465e409f807a24c404f84e31996158413b82ef00a6)) (q (ReplayFast.packedGroup 6 0x4b8a088d49b003b04444398205003a21cc5c4892f0222165446984370b9e529c724867f0d12135c5c7820709fe1bac5c348d38d96165400e8873171204442eb85b10b5e3cfc696926d0d122e1c5c784ff1c9209547a0487390e6044468b8873003a08bc7548be890e7044418ac65b0da216542eb85b11d9e14fc439829505120a4c12a826f1e4a0c5479a48738bf638f407d8295062a37f200ec11111a60074102cd171d5234b200ec8d302221b443658abb0c6e10dc2e78015294e391c7248d2d1a821ed40a785df040a21cc00e85ef221639347128e431c66163c16c86071c1a21b4233904909ba391255dc59511a604442eb85b10b5e3cfc696949708c6062e0c589df87960ef472048d382221b8ca5a90df13be10dc3af858111a608bc71094692066392c1e18e4091a7391c7ee83cd0cae3f0c7ef840711a5277e08886e313be391c7ee83cd1f86101c7578291052a0a1c7da8fdf1b623d9a4efc1110dc61a3434489df079e0f2c7e3840719da3acc07e93dc93bf392c1e48e3f080e37f414a8959880a3932371c8cf0d961b442ca8969040e1b8c7ef86531c351b8e14a828905263abc7b383151f6904460888ed3061225643718a87062e2d8a4acc75f1c42437ca5982b312a51b8e08883091da63ae400a85950b9e08bc5538a2d17a601a468f8e6d0dd61b8c9d343099da63ae418494a704c2112632d8e6e86133b4c3af83091c4252d486f88e50b0240cc1258e630542195c20391968613196c76941119d1e0c240888d41062e2a1a184d4b315762f4a088ce8f002a1654365822f17a62fa4088815520fa418c3e8844913be442c18489590bad05362ca938f0886175c7678ad9040e16c430188cb15ba1ba40a64e8f802a02f42ca86d10d96233c6968d411d6a3a3a05ecabb0ec652cc36c86a901792aee3b194b315761b62467c22f0cb6233a76bc4a9096e2aaa467c8cf1d9d3ae621b8ed30ec63b142ca86cb271e3b5c0ca8eb91a813b5e1588e710ec610dc2ca86cb271e24540ca89cb1dab03ac5df4ed39a26097c1308e6f1da316543434ecf8b2a1b44365938f0bae06542d88e1b1c45233e4678c130c061a2460b48cf896e1a244674ec59c42437c3b194b30562254a68fc595040e347c0a84ec38c06190275dc3570c0623dc86086409d73165421b85d70b62110c7478e7111960cb40a64eb58cfe053c3e8907d269a090c2be910b0dda175a754c6a90ec61b62750c07f1a2e448479f4e9f845e25ca74dd28300de17247254e998bb63a0a74ac61f279d3a4e2408a9106322a025eac597285502f65ea80bd15552f56258831117a92aee354831706162ae455d84a915793a3e18b830b15053a166f285930c2e175c2d689949c7b38f41498e4c97a72f4c1888aa69d07097c7374e7f9f6e0a4c7f14e7d8eca1de273dce13059d39de75282951f7539c6112876306f536f624083191b7939a671e82911bf939961488edc9cc33b5414a90249cbb3ddc801427784ee0aba2b5c5790ad5393e11f901092bb393c1dc495b92b60a544ae4e518e9e2d123fbd41d0fed23a62b8910111d1393e86585b2823f0b7c08f4e318396070c0514e2d8ace44da551caa303c138ae18e831116f130ce1888c329c531cfc67a4aa3863a2a8a713ce012759380e7018e2726a62a42713c4af09762a2a70fcb8d0b8e2e2a70ecf0905b23e5270dc59910e61c2430b4be997da2a9c2568be89c334eac709c10d0212028a708c1e10b96171c5f74dbd86162b026a3cdbd257d17ce3ae8d468bdf17bc2f9416d822a05b2702c581136d2a8e1898aa29c072e1454384b3171938067008fc7077a3f42700c3c307923ef26e3c03d1b8d37de0fb84269beb3b4c0d68f2089db13b420846b38d6646d26f2c5710ad2175a6e3c035007239ea6ded085075136a630f91de8ad715ac30b4da5a04640341df90169b3b17242e58b549b17432c4724d4da4de2eb24edc17d13b525663af8958813f185404f48bf8a0222fa071c08901c501e63a8807893c719e46a6494b8ea2278a45ac20f11691bbe377894a819303244af461382924e520a7c14f0c25360e2dc81949b031d4494640e38032038a6bec75122e135d61c19144858f49141634a0b802a282a2a9c0110aa50ade1829245056d35c62b88019214d35ae26c93cb250119de922867688a70f147de42cb896e01bc7234125824a0612164c2c908a60b2a6b0c69309ad050e0a184a09417135c5054d5d978e08ec61246fd8e9e1bf26acc6b5243d1d5e354875681df0efc7f040df81de037a358c6b10329354e3ac871e8f6726ac16f87b29aa318a4a0c4d4d865a0b2a6a5c93f214d3506a668b6a9a6b14145d84d2d9a5a34d46a08a8c9a930e6c8e44d478dce06526a0cd3509622e5a69cc7410e3d34d669684a9096e2a2a697cd2f1a63098412f8e549a5f3ee41318e3c9a17342c13082531e9134b65438b89095a2e12695c4a7215a2552691c94f2526447268fc67309ad062e0c58e3e9a374ae4a624d17a0d63f723e0c7c1279a4a1a689c25f04a6387a4a9c8e5049507fe5b581ff16cd1ade2b885790d6e081245ec8bd12a62cfc2808c609a173cd412b8fb89a1337fc1438e269a0b0a441428e9686cb4fdc9fc93ef05160d92680cea5050e3d7267fcf73050e3afa67cd40d05220a1474a4ca99c92098c7f045cd8b1232a42e64cf1953a) (q (ReplayFast.packedGroup 6 0x4e3a2e7c64d0b9e1a243da836d0de217e2444c01d044206240c38133026a080420793990cb60ae44d386bd8d120db2207c0152936007486a8221212e06240a386bd10e61a0c81989c525c60ac415485b9081e50dc4ca90f8881f103c6958bbf13ca023c82a843890e7526c71047e98fd237f2128d45f04a109ee13d82ae8fd3098c75947b7813226bc1b647af86320c2c5bc46bd85660924710462f8c6641540659440803b18bc00e840e80cb02dc8a3401d8c5e196c00e85970bae16c4128401d8c5e019432d85db003a09442d886bc80cb019400e82d3294e08fc72d46bd84a20ac473890f30d560b949c6462f80ca007434887c08bd738ac54883131505174629f812c80cb0074348806487674d341d98ca10b6e0c1a09dd25f19f1019609d8065081d04ee09d85da889718cc22544e186220c74612440f9a2e0984741413b803a103c10280650cae1ebc09d8b4a88bf307c14982891ee1112e06582ae881f0194128cd131e7d081615086830a5e09fc6b8827c80cb174487380650cae08141288e21081e1f441508bbe881f094403282051c421a0c32b8bbe84db0acc124425184a209b403289931b0d09b6128801d00ca10dc32e942f0566481c12442519c42081632d806584da007434a869111da22a400a8251081e3884439844b1a5e0bac16284e10bd6361c102806508be075c10d80ad131517ae3db801c89c3444435e84ab09c20814908845f14ea097c73944e194e60d6c577444b84da00743488be884db22a4710903304a2007434886850d2a23b4454801510e61a0c87382050896111c22f84e11a5e0bac168862f14ea5364a1b85eb0496415413644e186ba0d9c27047b78d22439a341c2a11ef9175655c831315b513861bb837509c216b600c81a7127d138612790cb136d0c0e4d4830284b309641e283cb1e990c56129825f052a37e217fc4e105223422128c2ff062a094453b8d2e84a3103418a82ff003a388412888ce86f300c401d8e0c862b0c542ca82ff11121a0c00e82eb1c7a2bec2e887e92232175471185ad01d60ae458c808d05060cdc19a87b70eba0de42058afb1cfe074c53a83f90c8d0c5600e83150bb5224656c85c715b50bfe4548683003a388417f8c2f080e103444880fb27c20f2c56c86030d2a2b72617ce2105fe2b7c676840519ae0f2456c85c70d222b6a5e9c5950ba92cde3018afe957b1d8c702488991522af4697888914ef0a4c4484889957a22a4710801d04a2103446742518bda4c7453b8889054200642b3852f04a12c6612a8cc095f72c6459b8e7695972b643018adc862b1a2c18a4683803a22a471088ed0d062f4c4484abd85d2007217fc2a106ba0aae1bb837513964b7c9bf82ab032a0bfc4cb4a77854203f4a0482b8919f33b41318e688b37384c168426f852a09ba207c01d0ba222a42078afb0b362bdc57c85c706262af42978acb14ee233c12f8e7494ef0da453b459b863a05941888c97185e14bc620859b1936180c1308e7495f7103c454801d11222bec467829306d234ba5e9c293052a0a2469789ad21c20234150835d04f92bee00e86951152103c44885d11d364a0c55dc60318cd103e45485d1003a103c55d887315f20c4c55e852f15962f4c57d83511a5e2fa6a4790e697a71c6c53bce6b1a5e0d3c53b487382ca058c4394abb95762be41898abd0a5e2b2c1748d2f069e04e453b4abb863a0c44617852f1882166c64d83511a5e0b8c83e90e68b370da4735941b1a5d103e454868315ee174457c85c71c422aec6978e4b003a0da42078fc707962b5a207c59b081e03f46764abb850a0a447b58d271d6524be034821103751a0e454801d0b3223b434180fd21c20a1c20689ac8d073884341809e91db22a471085d108ce081487348cf95ee180c57d48a98ba2176a448cfe504c63932439c2611c2d1746348801c81d3180c3a688ec81bb0374074444986c24b22184c2a527350b2e9e994508277097c09d4171950201a4509414d9dc209547064111912208ec15e8f2c817b140c52c401d817a21cc05e801d1a822a045b58b6306120b2a00ec0bd003a044421b94a71c8e0c5c1848a86822300740a6830900fe044468b414d803a02f454383171c8e01fca538ec502231a1c79f401d817a34b4354801d0cb64ca200ec0bd1a5a0074346845f040a525ca158e20817b02f4117897303c23a8446985cb022210dca3484488223078446985cb12e63a6205ec14d022205c405e830882e3053408888cf061105360888171029a52ca0b8cbd306160c5c55c414d82e2044400e84fd1da6053400a8aa717a62fb468f82130db61c2c2e88bf317b61b8e1a8923a82e3044400e8171029b044400e8eb9029905c65e9817117d1053600a84fd06160c5c55c8ad713ea053410a8d1f0db61c2c56e83570e9e444a088c1110dc601fc7238f3f1a2e08bc2d888a928d11b8e088807f1c8e3cfc68b822f0b622a9c2eb8069086e28b218acde50325044618a801d0dc63884117892f155e044476b492f896e12c40888c02862b007418a8e21045e2fa4088c45f0409007600e811110e71f047498ea082230074088892f10e63a7c7108ed30eca0acc95c8e630b3a193c32b84070d9e465c4ad86990e1a0dd41b0819525be0bfc3f0492f803a21cc469c48115b60c645534873803a3a7c7504205a0c640cc24e849f0b72) (ReplayFast.packedGroup 6 0x1a7443d904d0472223c39291b7160a0c3c58189471b2e2c1c36f8b169dc72c2c3138b130c3208549ed8b08910f221c5804edf940a2c2c58484b700d62d143a9874f162a3b663448b169daf2c4c3aa861916121eb42e493389dab2c043198b0a9da72c0405b8ecf81b201b458447018dba1d3c10f9399140a0d1c10a870122964a7209dc13b12b52b9e5738ea69a0b493468240a5806e02948df4ec5896245ea69cc73b1a711136226864706d93af681e80d49d7301ec00e4eb58b5e50f224bca4b01422cf20abc49702ad01de009801b00ed3aa602a80cc9ccf0f2c1de8e669d43312405f8bc281bb087c06e4e8f8ea63a3a74fc82f08813a6e236847108213a662fa82809d0340b487687e09beb3a647408df49d333c4475e81af1ff13a3e3aa8bac9d0b1cbc96745e9a86e03f42f4415780c6055a4b1cc7518fe2f3a0a2c44d286e258a092c14502491ace39486c086030c04359912a93cf279c1574e838b660ee2363d11b0d8d317e62f85c718b939fe130825f1cbd39de04183de9b3b367459e85c7167537e62e286c4934f2b7c46ac26119710cee46a833b134d2dee5bd8313176117a601185e8995337e46544e6f8e0e19ac1e68cb8934b025470983351349348e235897c8ceb44748db87390cea348c1bd4d279a4e0782736c4c902960612597ce6d16e62cfc1a88b2e9cdb29dc5c74e698bb6342a10fc0f1043d39167228c64843f0074734821f01c205d210fc21f0039387e1298f4e8b87387c2e585c29cd303c4886847321a9396e3828e1b850e26d2277c2df047d043e53e82af089649ea04bc10f012d0fee39f87371c35025e04b84ef07f53216642941e9cb31a0c710421f89aa087c828910d086e176c15889c51c4139162e585c718c532e665c93ea8a1b06bc2864c8ba846233a642c2531ea92d469428b50968f22f44678c8b095e32145a38c7a9c83318c64084af192d38f61f984f29927324c5aa49158416245271cc74f0a9d38de1448f6e96ff2c445d5835316fd38ae01c85ce89af135c15c4b5781422d5a70bce1703c131c629985370a7231c26c1c24b2832432c6c14e17946a12ac5184df984be0984739491d8e9a24726decc15246d36063aa91629a5702a493048e386be47da13dc54311c5030e061827a89e3025c278497f845a25fa4ccc22b13312626114898896a734ac3e0447d8a6e11f24d0c4b7134125be281896e8f4312cc3d04b5197562e7c2818b10919f233c5a98b5709fe2d426b8cd01036606c473c4d4b81422c92684cb71160614145b54d058612065264acd672711233e46785050a023252680cefb1f6e06bc7524cff8522340264fd0550571264631980cb1a111abe6828cfe8ae715cc357938c918300dc64f45e98bd20d0a27dc05910d107264c888c11fd507060e481c10725121e10a84868347068c27d4cbd89b24d4465e4d41877e38da08dc79902351dd63ba923c9a4f12ac60247438e121c443a14d1f8e5645ba4e1ca31138627ba467c8cf1935345e107854e9a271d443214d09867223540514cf9a56233e49d78b3e99f30d641a58c3a99db31b41ac8b3c83b340bc0ec847a91c7252c3a78755193918d631a8194818b0314471463591ca18d219cc0a3067239ea660c1ad1db132f69bb84f4995f362c8534ca18296128460ac739182931062e38640985f067c27a401f87ee007a614c5c71b01307e8b69426982b1cfc3a286b097d3112c819905496f304bc87e47738ee6181a4b0c24b11ca1ba41258249138a239400c801b12c12dce1a7835b18751ee60e0910c8dd70d749cc43ab8bea0cdc1d587b889f71bac27d490d842a24325afc7530d7d1cf600a873c9353482c3044939812224e23d7c7af03c20c4c5af4769815a02a40d2473d825e15bc0c0456d8e7a4852082c1050e8d0e2e3b4838b0ad9114e2298e4713523f0a5b7c98f05121c125a5c0170a752c6638688a095df11ac0eb4017802a188c3128016839f074c20581ce954701ac10a91470f5929de584835316f9277e6578c288a9708542a549af8bc6173a4d4c3c11f99269e5b7883c8ed33f1c3b48e3e932b00dc87d498ba82e3f923b9c773072d254616c8f8c922b08344fe48ed9b7a2a8a467c503191d22a69f08fc8911330541498cbc8f6f129c00e46f19f8e098c71f464d8d021a4c09645cf8b1e421c11b445393be114c71f45ad803616b22e1c5c917590076985801c8a8323946a54443a7ba3aca1d9cecd0765103e70982cc87df0f3c72c431584421d941bd42598936109a128c4790b8504860a58d8728ce093a047c3771396065200ec40f003a435411090970ec6023c86f85411c41023e00e818708f200740c3812f003a08848578189028e425ca2f840f273224541288347011e0c5421b82b10886193407586f10241062e2d789c68243051c0a28015030e044c09a8133024e2544166809b07aa527c0c58b5b16e6173c09083ef1705062e0c5825905aa38e2378c9cb040d0c56207801d273224540c39097044206240a3945f0402005432d82b90c9a0abc03e83148b9f2e2c5848b89170e1d544534315828e08049cc8221026a04cc09389a70f6d09be9f98e84811f00740478ed5044206240a3909728be061c711820108fe0c54137408f803a08840c48147212e517c0c38201081e4e6400a8135024e22245df808f0b9e0ae4157864d8b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204601f80e70b511f261b587c88fb3371c83847c98a521c0420681d68e4710a493b470188e64caa063c0c705711a9e96392010b0d1a86509806d16c5096610082588923124432b8567003a01ec1fb89bb0872088415c905525ae50d40a5869b80820612324c20d0142455a314d41f04c2321230cc35d034d183e1438f6a8ba3187430f8bca892303c400e444f8c3e22646898c9a851b07f40ce89e684ef1d642ca87090c1e19244c285d083bb039447541119cf60b3c0108ea8804b00945338629051a2c54344802514ce087c502821503ba0a3458a869127321d8c2488b170e9e0db40888b1305662c0405b80d90f1621642a684fd250a4a9c8468647089e1aac2fb84e90de504460128a67051a2c549cc81dd0c321a441b6801d0ec6087c31b82b90d36187458580cb02221584195832f066644b413b4111804a299c1108e6d02222c3234dc69b162e0094533828d162a4e6410f874f140a0854248933b0c8a13f494288810f1a416c585919b0d220db234dc5c916110a360128a6716120a34314d31316211896033801c82232c2425481108c33009453384a709a60444588449196120094533821f00da2812146c4b502230094533821f140a08540888b171c7221643c5828d16260acc7694111851a2c4c0128a67043e281410a81dd0eb20444110837b05662c0405b8491162a52a442c878b1d9d12463ac870d0b0104460128a671b2e2c141468b13004a299c10f8a0502222c542bd8b08822300945338221160a2c0c185875903ba4e641598361160225840888b06851b0094533821f140a0a3458a83718b8e513a146c02514ce087c502821526be214c3f788590f160a3458288570fce07749cc834706e2365c1b08b03160e490c58785f30d522c34185922c86e30094533821f140a08549af88530fde21643c5828d160a0dc442b883b162e186434d86a70d522c3424791c108760e6c3128b070dbe1242312c02514ce087c4118a050c4a1b7458791c307aa0f8c8c68b0a8c4b1d5429988fd10c6187c30e8b01161641541f287b48c332c5c0128a670ec6087c502821526be214c3f788590f160a345828857107607740ca86db0922423458792850e0112460128a67162e4e641108371108a1d542998b0706da230c58686a12382218c1cd861f0c3a2c04585905507aa0f8c587928529a10a360128a67043e281410a81dd029244b415d868904424e643b183470b021b6c4df8b0706da0c9417181e7244500960128b08847b187c9ef402589222c4c0128b11047a18fc146423d940a01ac0128b11047a2c5c3a7849116261eb442c887d0f16215c40984b70b923064320909d07a60dfc05988c089230094588823d162e1d3c58487ad10b21e2c21b8a0500d6084c159849089970cb41b6423d804a2c441098b0900de08f421b8a050d122c543a9831d247e4834218c85903d6462a11ecb13047a1a2458a423d804a2c44109823d26be2c2442b888f063a37e211ec0251dd62c420f6d269216a07ac0f281ed02b900960128431140900960ac80cf004a0c7458a84d11d71009658484cb160202dc108823d161a0504258802488632c242658b01086e2c4c30f823d161a12c403785c90862189458544cb899610a458544cb85662c4c26582b11409132e11e8b0d042201a405c80d90f0a208c8c18b08847b2c2411e8435140908f611e8b15086608442148b1309962c2c11394a1162e1d34496423d961208f430c862916260acc5808621085e2c2a314ca0500d61ae40ac86370b8a01ec2ed8627863a392a30cc4371626187c146c2b1160108f611e8a05086e2c4c8fe887b0f8e223c21b8b130ea217147bc8b0500de0c742308860847b01ac108828d160a37ec11e8b130f3e0acc3c58491a06a2c02146c28d08c308e49a6428d80d61ae414680b716020acc58985c323fa0c743e48266851b084403587d901b22c4c3c282b32166221a0eecb09051a2c5430c8b13086e189c3148a0516162c040ee8a671dae01ac108905b0f121e143ce883b104608f49b191c9160a2c341cd93ba83bb0a3458a8b0903ba12d42578b1108c22c320eec619162618a45808627161610dc502828d162a2c243918b1108c22c3434e839d108e209c416883b0f1e12440ee806d20b5118630c846116251c8e30c8b130c4e2c2c21b8a05051a2c54584875300da2d1230cc28d162a2c2430c874523fa220442d882b0e4628144088a67128e511452a8b0d073648f490184a728a22c42408c723140a0a3458a8619161247f4440878d00d608443ec905b016e3b52391c28d162a186458491fd10f6223c2e28751043e299c7bc8b050f8e01bc18e88610e4a08e49a68b0c8c4b0504762881110261c8c43d86448c4702e482d88390f0916ae11390ce851b0a3458884d1051a4c2c588428d91fa0a3458986230c4a1ed2146c6890a863b5c533828d09aa186410f8a05042a4a1458488fd296a16fc2d593df0f6a12a43778b0c851b150c76b8a67043e28145848619051a2c4c2e4933a851b3b642a18ed714ce087c5028627161602e43148b01042a2c2430c874f1a1e0a341cd88b916193b5e5888edf1dad3bae25b8b089dbf2c4421b86271dbd3b8e3aa917d1af9251e5858633160202dc53389471dc62c42773c4ab2951251e3198b0106e6189c58987510c321d149d98b09161a47f42e292cb0a6e) (ReplayFast.packedGroup 6 0x238c6d48ac9156e0b249b644618562087c5348a7f1b5208bc54a444f896a17142278b5d153201bc91f831d1c120a54614444f896a18fc6c0861f1512220443b93db10b642cc0ef820f26ba0a7453884fd04d6238c56342c184760a6c2e2949b085a03c410f82c106ca2b82160c23b05361714a4d80f10562087c1608a9d06cb01bc31342c19afa21eca2280bf259608e41608cf1269a2ba2160c88f097624da14dc23b293610b407580f10562087c2e4829b179e2be463a8ba900de382414a94271cea2204202882b1cbe47241de806f18ea2f3c8c2839b175221ec43b881321660f4c4b1838f1c350a6e2e485d10eaa2414440887710b620ac85987ad15222a8457280bf239231fc6ea9183073609ac5608aed13722b3c3f18d1711c629ea11dc42d0562087c160844f04762f1c6268c6515b6174405f87550426190c5f88e9511022244612423b886e266c22782c1056210b410f8c4110f6220443b87e7111e216c41590b3053648fc11d8a9705c22b4214dc5c718922b5c5e1831d28a6227c8e48c5318420e6c11ecd8708b64a0211dc2c1089e3104440885b0b8e10dc4cd82b1047a08eca4d842d01d603c4112821f053648fc9ea8d1709fa29bc1b58e8106c9113e158823d0476526c21680eb01e2087c21b8ad91896318c5e28c69247e214c859915f18fe08e4134826b186e0d841b242c1856208f4a4d842d01d603c410f843705822b646258c63178a31a491f885321662ae211ec21f0f8208f2160c42d293603ac07882b1043e113c2308bc7189a2b6c2e880bf04260b0414f87db10b61edc9af42c195b6084c5e382391aba0b0463f87db10b620ac362935e88c3171c2308bc115a2187c10984b927bd11866be888110ee216c859923f15722a5a227c42d0562087c21b8c491c8a319456b8bc31afa0c744cd887b10ee1f9c44790b3113e514c8af8c2108c2314a11dc4370476113c5c48abb18c5113e21b823b132e2614a4d842d01d603c4158923f0972214c42c823d216621f42278c4b178a2ae68af8c7f04720b0614782c0889f180c6be8c4e847710b407582b1043e10dc11d8c69178e319456d8c6d171a17446f88213187245bc27e850511c62cf211dc42d0562087c21b899b04761f0414d8c4918c62f0c750844f17e22204610889190561b166a489b8853710dc4cd821f09722a5c5688ad9112202fc8558bf1073626e455c423b885a087c21b823b189e31ac63390f715b908ee1588d71085a03ac10f84370d8a0a6c6fc8ad918962f1491f88532166457c63f823b04d6308c2978c369bf33104440885b116a48fc5378da986ce4efa14dc21f11a636a4620887b110221e4447885b10ea0a6c91f8aa69b53087c21b8ad91b5248fa362c2b11ae210dc10f8e4515ae318c5e1844f063a21ec44786c49b53215c42a8c29111e21d46358bef05370d5c14d423d843e10dc5c48a8717162d6c2e18213047935c610f843717122a1c5c58da916b5355e30f829e91e71d4447946b38e421aca689c0431609343e4a18cb89a030b9488548c383fa230a19dc0cb067519d6110867487571cdc1d54caf9d32429258bc05d244109663a2825894170d848514915841e2452061c62d018524ee21b8b1690bf071c49d47738b1a1dca119c31704650ce633c833887571d041d5448d833e145c00a91e31b860f8c214842b18d61d0461781a118c61d3c216843b088e03145248c55084e08541cd885f042e123456c485f802a04dc27180a908ce355a062c1f7026e0312412c34923591ec609683e914150dce42990b310be0dcc3d8829f027a2092298c4d10a61328e1d98d869937088c2879160990b10c49344c3380d248bc9344b0f961e2d8a5e5c7510e9a31b25a0cd711a023ac40d68f06962f36c42cc80fd0e2206e258ac06703111ac6135834f0bb90e2630a83890d612c4e21b876313ae39c230cc3670c312c4606c90b712092c3e51680a116392c360f0831317ad2c2e0198397100e1e640528b09801604620fcc38903f12c1e20f90e48b17162c824886d0b9241d2582c05920ed032607880c8960703c426a807a96030fd482a4aff875e525a565c1d70049043e53e844b287e043a561c9df04be222205ec5050179299e82a9166940b28146198afe940b0c741898ac293cf00dc651474380764c1a13bc59904ee1d0a4cbcc6d18d2180c5c64985843e10dc5658a86928f085c0c280150ed2130a47ec0150ed118ae00a84190c5523ae1308ce691cf32e44b583bf0cd5232610f912d294a19cc03b82ce918707ec4cb48c184ae230414a82931d0d23067a582911d15222e14882d727f913ae01a828725c90cc623c82ea845308a4735835f11ce13ac65741518d56222c198832902a1221e3b391d490c31d74a1748398ea612d40368b408d37437ca5a8e0485870abc16181f704021a6a416c95526b6380a413cc1509391f360fb82010309060e097856f03051f26078943481bb037464a477d843e1d6e18a82b88247087c0918d668e6b16c4329c65327e1032646480c886a702043e6877d0ed64c3405383530b0d1c7e01f921d0aa603b42d447018d623a0a164c8ad25020b22294c6df06a652f226fd34d25724dea063c433018d0cee0879054818f0dac26f87012656155c29481d30046075c05687350f9225f469c875b06761c7c37280c70c99137e380852909bd)) (q (ReplayFast.packedGroup 6 0x203e231850b035e376c6e8904328e91bee29a9309106620741f994791a29142e29c8533166610a459c41b38a6a14cc0d986fb0a150b9e40782e6933714e429b8a6d074e2e7465d480f8b2a11e46b782530cb629a2328c25f1add0b9e23c89e4836f266c66a81b708f2338a0dbc99b19aa14d44078ce5150633ac53f8cf30ca226e41738cdd036e4afa4dcc80f19ca29fc6798651150633ac53d84a7071e266c66a85390a6a14dc95f87fd209220bc984843f088233742b1800b088a07641f092a720c633a420f8c6e901f26e440487fd101e1dbc53d83bd1336335429a853708ce33ac21f84410abe00141cb49b99372266c66a8051009a336488b8caa937329ec29c85370a66056454a8ce5077a26e425f855b291220fa54aca7b14fe33cc0ac85370a661944545c4bf1086200c95f465194f60f241e58cf7195600f43284a839336119c66a4a7f933611dc66a40ff8cd203fc9804a7b99de266c2398cd4933714e429a899b19c600ec5458cfb07ee33a453d8cef08b633aca3a88330ede207440183d90aba41c253dc99b19c614dc2998a7b0ff6200c4218a83097d29ee4cd8ce3007629ec53f8cf29517266c671803b14f633cc29b853307321ff4401882f108651d4675845b19de2a2c25f8a7f879229fc67b4a8b9336338c01d83990ffa20bca3a8ceb08b633bc541c16319bd29fe4cd8ce300760f2c1de8cab0ca23392042c3c90109266e2318ceb28ea20cc40e83f319d251f42028cfa8ca316542d08ce90746251467d8651133501c61df899d00e129ee20483f519f60e8c6744a798a6e14cc0b083c528f629b629c853728e1217e02b805510bd00c6018803b195926e629c85370a660ef425f883f1086202440189b887470e8ca3e49b7991a2f8c52c449389925392028c5390a6e01421dac0830a7214d4a3989b6812f111c623404f8926107c1da8c71012e155c0274a698d0e34ca4f2cdaf139709846b749b99ac60e9a4dbc5350a6651da4cdc7fd1006412442794811336336c37b80fc933b421496c499b8a6a14cc2834997877e4b624c6c58d072d013629c8537009a0f041d3498585ba08fa4bcc329223908a613f82290fc215c42bc8149153525be64185af20a9074e0ce835f03a5045e01c8117046d258e4ce8d0487df398c1f783c91ccd0fbe1f783c50786397a1f7c3ef2011254e106896e82df01ac108885710b21e743c5816f03d61ee249bc03f13c924be2fa88a0921f24fc4db49058c0645ba475cafb16820092464c11508c12176448885c9167339c4758e1e913f094c1308f569123094c1308e888fff144c0d347f187c641522f8c227294211bc8638767044e10d421994a1085216ac3f8836909a613142f891650ffd17c638685f10e360da411782b922ca22445b782a11c4122460f08be7154e28b44978bee90d70b5416e8ef71de20efc779484785aa0b7477b482583c22d8c5b68b65288a2d9a3ffd4a70b863a4c72547f18b5610cc2ed47eb945a2fbc58e8bdb12822ed23f1cb8b01422cea3dcc21123cd1af69cc87e30fe21fac3dc86bc8fd744b433c87ea8f7308843b193c90b02239415491b50f7215023f8c2210ec605249e4912d065626fc05188e5162d1fae89687ff11911f8e0a487db844237823ebd3db0b8a3a123eac4c70d52494a3dbd2a721d51c4e02187c88447088c4c6470b843e05fc2d445d187c6109a2cfc1af16150b5e16b859e88c3174423046c58b1a4bcc43545d18ba2383c31fc65b089d18f682487fd06fd18d601f94348c430a2498245d184be3bea260cc891685118678982611df5113e8b293990bb5107615089cb06ea0ddc461854086e702fc15c4365863a18f217fc31b24e90bde263949685931c2c38988e4858322cc770429d853a4fa20a1cc15028506c616081b1035e3b02160ccc11ffd0ac6a308a08853b0a4c71b429b8a56282a0a8d23f10ae223c25c87530fd61a7c86c9272817f054434880be84534dfc0474225817e03c436a801c82a302fc078801d0daa02fc160890f0ec61aac078801d08de2c4c21684d101d611ac20885ef0f6a0a6c73880490562054407082250e920a7421b8bbf1c4232a431a8247045200ac1f58b5085830a7405f8e710ec603c415882251c420a7e12589532992271214ec689017d0a6e078823d88e6007205fc435017d08ee3b3908e817f526c07882b1043e10dc11d823d017e2a7c14d8bd0817f08f411d842d043e10dc05f8c7915fa325c25b8213053a31fc3eb87db0f3a216c4158ca50f5a15248e48847186209ec1cd8c871b0e4dc47358c92853b526c216823b047a02fc21b8c79192e087c57e84b7053a01bc5d680eb01e209a41358c4305fe0d7c1ae83611b3a12040f0816b19390a7621b821f15fa01bc5d680eb01e238248c28295073639d449d84051cb502fe11d949b01e202fc14dc5cb06c902fe11e823b085a0384112821f086e2bdc57182f70a6612d43a98621017e2afc4bc8aeb0d6a0554051818d053629e410783731a2d0a6e07082250146087c216823d086e2b8c54780eb0982067c5668af304d631fc3ea87f1104a36a4558423d847610b4a4d80eb01e20ac410f829b058212d4227861d288a35f4771888110ee077c109820f10b620ac859841d26ba0e6c23082f7053e0a7411c823d15064d34545423d89fa087c13582c914da08f453942c9843e) (ReplayFast.packedGroup 6 0x162429b853302b24cfc1cb40038792098c66292bf0ffa20bc07f807119690006004825d001a00046d380e71036202c02881e91a66343453c81b6800300341fc814300120004406881d00060ef46f5947d1b99000e40487fd000e203440e85390a6a000c2ae83d8800f0e446eb4001801a0fe400485390a6a14dc0268051009e0ef41d383a5000e00042ad83970ffa41241ed8cc31b2a34ea0f1c0eb0019002622d81e304ba00240068da3077e377c0a18d791bc634f4028880d103a51f41fc8dc883c7002412e845b1b46078c6e481ef001a10346f141efa8fa41cc95f41e387f200320d9c6d52935039e006840d07f236cca3e8d9e8113022404589d88013003420380e70012369c0d984731a1906ce07380091b4e51d441b88310f32202c0288d330a7214dc6bc8daf036616940ac83ad11460b746b741b380a234cc00685391b5e4c446cc8cba81cf002400685370a6606cc418880b108201440f7825d1a1a34cc53c81e3197612fc01f80e700b2363212ec407001907be418880b001211e40f4c0511a66266c0f1c00d078a06de6ca8cba83670024a3a80ff036611e423b83b51ab506ce0068145880e3432038d02f0cbe1112004c5390a6a14dc03883bd028a110421f80050011051629c853710621dbc4058803074a0e9c2ad8d6280e301c43fe8809105e01340289475028901c629a853700e2110421f80050abe41c2038c831101601340288071028b013c4cb8051028a06cc6bc847319f906ce0068d25061a350a0a2c04d08e632b2038c831101601440268071009e05146678d791961051601d8831101601440068d9502860e646a24143881a0032027c00d1992365469f40098012157c97a83a6801b05141fa8143144e05140db81b30a6a14cc1cf81e3001a06bc284884b109e20bc401947506fe0fdc0a28dc5009e378a006c143028a0034688841f293a0fb467e8cad04ba3494262948c83c706dc0d98145001a07a40f18d2507ee34a41bf81ef0ff9078e0db81b30a6a14cc0f143ed8286051420f84c526590e7e0068d21028a06cc0db845b1bb651d43b7880306fe0fdc6f741ef901201446bc8cfc83d306cc2c481b7006e0efc4ce8396828b06dc0a2947920921ff44a281b2828b051400681b3036e14d42998dd11a2a078e0d78509109e200c4a241458a3e050e29a8533028a050c5a7853918e606dc2168a5901422e7a0a2c513028a10dc0a181b70a7214cc21584c0828b06cc1c781e303de466c1f1842d082200542cc83fb028a48a427981fd073e19c42ec842705ee111c39681e90a6e14cc61f947f14a6320419d921717990bde2cc87110c2216cc09641ef83c6050c0db85390a662d0c05080bf149d078e0f185390a6610b45c841e383660e3c29b853308720f8c2088b9707f6469a0a1c00d028610ac0f1840903ae07bc6e78d5483df078c006840903ae1c6c1a385fb028610ac398872d0a6a1c9c2998c8d19221bfc452887d15ea2e7a0f1c52d028610b421581b3071e1cc429a81e303de1c9c299841107c626dc62d4143828614d4299853918e6067c00683f507d9050e29a85330a7231cc0cf8c710a36522a006c2f70286003423b846708e613cc27a873f03f6494c638842b07f6094217bc143001a06dc29c85350a6e14cc4e9846718f631cc216842b04a232342cc82f7295a04d4a5f84930d921a643a283b10a2d0bde2cc85350a662964233853718f611cc8318c2d18b614e46398af100d637ec647867f05ee2bfc1d88999173e44541438cb2828711dc2398a26801b11dc089853503c61c9c299846708e6050c8318a27001a107c17b8493093a127c39f81fb09ee30b46478af10d8612ec62d400d88ee11cc0068a2707d702fc21c4143944e14d429b853318e20f8c63d400d801a1dec21983e318e10036219801508e6119c23b85390a6a14cc2158c730dde00342ca84510b5e209a006c5330a7210ac23384770a6a31cc9538c3d07d61bbc23990631856312421b8a4f002a18dc1fb850b036606dc37d858d06fe20043b5906f001a32840a18ae1008201ac8758cb2801b14e429986970d1a1a4c5fc8c75001a31da3bdc5390a6a14dc2998c7b085e31ba37dc1b7036600dc6f18d691bd637cc07f91530109197e29a853708ee119c23992a720c63142285c477076b111481785390a6a14dc299846708e64a9c8318c7b085231ba0d9c1b70366197c23c847507e6101423186fb0a160ed237dc5350a66374468a884d1b910ed66948dd7076a37ba32fc9cb1b5e196c2ca86871a66094c6b745178b321c4430887090e01142e29c930f209221b441087830e62078c0f787270b1e0a544b68be320e9141e2148c4483670b9c0d98d0d036e141c28b8dab035e142a28bc51f0a6a14cc2898c5a8a0f14d429985070a46145c62d450785ce14e429a8507043a07440cf8429188d141e17385350a66316c0cf83ed843607420d9c2e70a7214d429b85330b3a06cc28384fd07e6197c62d8c4918a626cc670819f07da17640e883af1bed197e0d98c57043a07440cf85350a6e3144231846f2962423a283c2e708ea06cc0d481b71a4200cc20283f31bde374414a94790ef64b4a0d9c1b707e6100c407840307e610146908d291a2a51e440f876f1086213c0d984610b3a14d429b853308c611bc2838d191a3a1bdc37d843f097a340c32f86b91b1d))) (q (q (ReplayFast.packedGroup 6 0xe74496820d098a29ca123ca89014229c2122c4a70b8e17ec320887b10260f441cd84050812103403d88e3048e0d9c122838b288a0c6455442478aae15541bd42458d720d9c1c588ed26f60c64555422d8fde2a1c5688add014206ec53781db11c62b1436f8351233108662fd80cf081a080c25381e90ea2529c0368ad70aa210a456880b90c3a42ec53780c715ba238c562836f0dbe11f42628ad28407033c03d85c700d2189a0f4cc4122da514209fc85310b21fbc3c591f1064d041e58084388207087c00a814b215a436c0c2805b0aa6041a02ecb6317e6180c5f740459d7a52a2006c00d003710dc03d871f062900363b0865b0c9e195c32e8045080e102c21583f9086600341368059003a11cc348801b09d2017402c80610d1218dc450845b040615c41228103043204fc71881e8843310dc6c18c2f240d080e159824a801b1a343488689002a1aac99484d508e63664006800f0032006c12382b70dda442a006c581086e18dc06d82b3214e00346b381e90caa41941018b6f1356263c38287b30bc638aa0f4d4c906da11341968203135600e40f44203917a32a20f4cb6f0716263c38285e310d6173a022c42b1d9a10dc3b09123008a4cb426781e883e3193c0ca41e9a65252ec3b041e59c160a4c6ff41e380aa109a0bfd09b012e24f488a40bd924202f452d850114c103b684d803f276e4874076839282bb177c4ca4111971200945be9175171d01965098b6b16b2085425a8065295100860a287470042066c709410995f62224079c08d24a9038610a875300d212e418e93df24d242d439981eb03ca057206fc62f0571004e172844901c2033417e80130ce60b9494980f303e2037c00e40f380260b9438e83612761038638a867305ca1c3407083610e8a0b3c00d8109036e0c1a070c22d0b05004e009817f0ce60b9494980f301c2028c0aa821f086a1a2426c40138e3619cc088801326d1068e17d82ac82eb05d44c1804882ff19cc17282cd00261c6c08882cd01e6038470941118d261c543868673045a080c08885810afa135a088c67305ca1c740f181f1082208b438687150406068c0f48361022217c421c4111859e006c1d984330ec235ac0bf82b50221080e172844883e311bc33982e506c20b3c084844520f219cc1728361059e004c949837511ea00720f7c46f0039078e1b081e283d31c54386822d11ca0bec2f7864c83c719cc1728e6b1ace0b3a0eac59513d106de47290a6834717641f289c083370a8c13e413ba07a514204fc09f0e221c6c10c837a813f1c2404f864b05721c24388809f032a1c6c0118582813f0fdc38c871b081a40ac011866d0e120bdc3a28427018e320c38c871b081a40ac0eb81a30cda1d1401185990e1217ec34480c7043e086449d81d50336184417b809f182a0abc13b847909b204ec07883ef1ae1068e20686890e36008c2cc8611182a1c6406381d7025e439a0a2c2a526fd00060009256828700043bb40ff800207c207ac00110cd039e0008862819b1c543868194812f015c88a4071855a1502031c93f049d017e26c8eb880a31bbc60a404f88563122026c42b189d00c62158b32801b005405680a9043600ac06687488013098c70640078cde192a001c5950d9e04b2000c001000e16bc2ca85d70cb6001a000c001000636ec0188001000636ec00684071b3625143fe882f28ea0132003c0070012097c6c2400984c6001e00380030002003429a80091afe32dc6b9805b07f24bbc6bb8d07081a116c6c48d7b23f251d2026c4731a21002613080088063116c6dc4009800200346e08771199d001e003846f13c9001e001800d080e369a001c003006200246678595196e196c34382531961000e0188003000e05840b18cb6800f000c003803b0a6e14cc1e4933f010900c60188771001900c60008d73001232fc0068d9504a634da004c003000e0f2c0b0804c800f00040068007080e366a003c25d001a001c3b88cba800f0974328400584424aa2001c00d0006051417380038006119c00680eb000a32b41e580090a6a14dc2998c53000e316a004c005195a0f2c29c85370a0e001465683cb000614e429a8429012d001e2238002800b000468886350019000e000800d0a6a14dc29980031a3234440f18007008a05640188d250792002425f80051d3e20fa018c0011a2216bc2d093831a2a52b401e83a3225234a2003c0031a3214dc2998031195a013c1e58d25000e248c25e404f800632b40188d19079200240b28d06808b016c9db4003801a03ac00a80030b2a013c02881650796003402280010a6a14dc29992bf0ffa200c824882f108612f435c80631b7216bc02f85d31d6a43d40d1842f18b5018e000800d0a7214d429b8441087e002c2b183e11ae635dc02f8eb4800701441e580031bbe11dc95f87fd105e03fc1da8d6480a3000c0f1804f02b200f4000800d00a2333c65f805f1d6a018a02fc01900bd0146000911500b601446dc404f809a0f2c0278051007a00341fc8063881a330c1d18cd280bf018c02f82f280a3005400680450406000400685390a6a14dc1fc89450ffa41244178441001603d41ed802b00b636d2027c00d008a00046dc8cc501e2016c1018015024e01d2026c5370a662a2a004c5370a6612fc003c5350a6e20fc421882f100610fc2af83968007000c01e91650792) (ReplayFast.packedGroup 6 0x1ce41d683a500820ea41ee4125a7320c542ed8221024a04d40c387cb1a16244434292b3054210fc168410987da504c1109399062a0fb48638109043e2e3450c8b891716170c217944e8213087c2a99399062a176c1f688fb165e495421f8205082e1a5c2f4810910ba0a5c44f443f84420dec39b8343082f04d412e43eda73223ec20b83ec885f255409a8e6c882f08841bd8739062a431c9cc88fb085e087c1f08416885f2fcc58e835b16c5105e20b83591672282459a8d9d167612aca27441798ce0c64492807e87db33b40f043e18296040c25143ad862a4e641f0804107590f86110837b0e7244ac18a93990bb623ec10f818704ba154c10183e119f2342c716910087c3061c01184c3007e25d21eec21f205e4eac03b818687b7245c3e643d987ee327a1dec0bf19050ed6150837287430ef41d09153257d0eb683b80591cd10ea684b8b05236d0e9e0a490f0821b0b7c089939911f60b4c110837b0e6e431c18a815905ba3e2c01c8665270a16747dd8fb1074a11ac22d8fb7021a3eca1d2c2210f961f3470c410d873203e44038799023206a464584f7254e043488542fd85860b7c16e8fb88587000c090c2db08c101fe3128e47058601644ab86251c8e0b0c02c884905fa01fc3128e47058603c409082b905423d9c14c8fdf0d0e3f747e18591007a3abc6c887cf208e201443683970b92188217ec2c30c4a391c0908fc301e20fdc17e840d05723f5c7b38eaf053236dc3e7880523a1048632b84370c4a391c16180590cb6197434d83a5007e2b5475c843308563b34713812117122e3450c848717090e961618625160a391a161c07f0c4a391c078906d002a196c8b2949b12d2113c6f280770aa60ae43b186a51a0a0b0a1d1c47900050e7e3f88438873b459400e43538d721204105806f11350d0610984af0ea6153c42b883b26c21e7434e91ab078e4b3a112c3410cb608941f98bd514cd0d0632d83728647315c87e430d8c1a4bfa179c195065a1d1a173c03905260b7c96e42cd851226ba13dc27b0a9d0b261719194858327140cf8d82856f085458840a586464c12004c407001203c427d80c910b9002600180f109f603240048475014a09560d78628814b11bc23a80f100f6027448380a4829b3f6412b8f3a814b0a540124073a7560862004c40501e213ec7a280c90fbd000e004800308063bf2001c00900061024785400380120adc0018f0904c60bcc004825500063c240a68347001213f40398eff014a0b0498740a5806e41242c587fd131901ce04180370b1a0efc4c680a50ffa201c824878307be4c3c98b8191082e31f2001c65b00060b34706400380061654a15400380e6000c782407381e218f41734003852a176c8b288b91dfe03c403b8009077a41843fe88090ec6000c0ea8ee100e60d020a6c14d1c1a18fc16442e78012450c20983f5261e3c02164cefb052e002478482c9077e3bfc1fa8f01010617842c583dd0583104c76682c0859305347068efb052e00dc2c68009257e4ff4445880105820b4c77783530ce63ba415091b52566159c164846b29661a620a6c009029a09561fa8f00829b3bec14b858d010617840a693fd014a0d6440c414d80120f2c2358f0481d70cdc141400981d6053412a8eff00120b9c706830d0b421042173c2cd00133c2400482551dfe0b9c18680eb029a1042173d49d058109560a68efd0b2203ac73c82f304aa10dc32d8f09077e098c12b92bf1c1a0e8c7704255829a3bf412a83bf077a3c240d98f0484ab03ac73c82f3029a3bf412a8e0d01e2164495f87fd1002411c3b582e7073e0b02173c14d0739095613182551e123b44770414d85ce196c0a642e79e120b9c004414d8b2e1a1c064814c85e70a541798f0a87471ff440090470ed60e7e1868f0b01d639e41c88ee9083a2d045654391a0de16146c840eb81d606cc78480091b2a0b02075c3911e1203ac78284071dfa0e741e583bd1c1a18d477f439d9dfa25143fe88090b2a196c2ed86870bae3b842d782551dfe38341d49165082625da1c8c2571dc2098c6ca8e0c800700f400a805906fe16c44988d5f05323ba43628f0117a61b44001434192523c0a186c30d0582032477e81f906823ba2186c37f0cae0c321bfc2a928010c3639a82fd1dd20dfc1868f09050e170a1bfc3fb00b22af21a0c59107ee103432b83731e0239e414c80830bca0a1c13993550f9d0c362068e7885fb24ec98e841d05421d6c84d42f3850e07e477442e781e213ec16042cd8cb6019c00e86d50bb5074e10d81d2856f102c73c42b5819a38b2156c9e3273a243a13ec5af0a7e174486540038d9617bc001426b831e09ac489427782820844035862281a71e6c3cf87a70f16034a136c4ab28a109760f988da845700546de85af0ee9086679682571f2907e649d8605218e086432b82b9054a0a84115825d11f6459471086570b2607e41fb896e84bb195c2f685990c2d093e8b28e20848f260c8b2422d86de063c00042198cae17b424886170e3624ec32b85ed0922185c47d8eb884071cdc1bb834083d31ae431b85db03d2033c75c41e98bf6171c31b80cf094e07a4101864110f6204c10c82b9045a091c2148ad6848f0f441cd824587ee4152116c0cf0b8e08642048637081a01ec70485fb0c8221ec40988770406129c3a884390be208b41e88245048e)) (q (ReplayFast.packedGroup 6 0xc64133430f861e49d2185c4d5174e05bc5cc8b8b09520c2a0e4c34703922db46cb8baf174e05bc5cc9399175a12ac747821f143e2e2c94b834d16522e04297857b16ed0d3610f8a1f174e05bc5cc834727322eb425581c916da09c4012834d2782442404e806700890d36296802483930d1c110827121f22ebc1ac834d03920092138c12f026a00945b6827106b20d2c5d7855917010c2e185807e84e32e9c1388e8f0e9e0b163448bae84e32e9c09780250226229c5d08513043e287c5d3816f17322e2c254929710ae223c089812f004a229c5d0813516da09c45d78689070e2eb2138cba71bda2e048cd843882df09c45d3816f26262a3a138c16f151e13241108271175a040e3548103117109c60b78a8f0992088413886b50206361a138c16f151e087c50f8b77047715ec5c541c9970206f629681d282df02fc50f816f175a06f45d38213247e21643c5831d186505be0de8ba702de2e2ca2a8b6d039239ac5d741bd847605be0b784c5261505be0b78baf174e00942588691175a09c442987ef10ae223c3f3879d02b235343a782c5037a2dda162c2c520f912c65d3816f175e2db4257c1c9171505be0b7869516d905be05f8a1f062e4be45d386891d1e05bc5c542c585760b146e98b80893f2db449a835d17010c2e18c830b062e2eb45bb86bd151d127657e8b371521121e35286d888ff4acc1dc8300846316b40db40cd853208c42c180cc83cf079c94f447d90d60e2a23bcaaf14d6141455a4289915e112a078c0f10bb509f613e8289052a3a5a0ccc199236d114620f841087bb0a9c49f89888397072c09183dd0039113e10a883885fb0a4c7bb402380460bf2095c34b025503862e380e084ef12c413b444d8b1e188216bc29105ad1126385916485570a84155444581ca42820eac57703a9066e048819a8883004c64c443f83e6230a1dec1fd077910b600a87b0871318441c44417871e1f621f6c28f0d4d0f9e44f88b68603052418043e1a72e39021eec0e513a10f6e072871e877b07cc4d243a9875245921dcc4e905f60bca1d6c00304c2094c77243a98cae134c10f82b908720fdc0fc84c90675001e3368006870b258414f4333921a49240f388ff10a90c96050918d060745a494c42fd8d023582161d46928d907961c992cc811b0d6c10785050c06241439594bc808f023402341bf83ca0a541488e5682430b7409041aba7320782091c0a912ea085c0df81230c5501f601f80f30356217c03e42bd91e23b1a13ecedb050e3e1a115c9cd119507562b3857104860c0a082c73f137e0c14171810481e31d8c078807b2692196c07884391606379403d80770192005434681d50f6a1a249c7942b04560f6c213827d07ea0f8c9a1856106664e620b9c65b1bc9025e0b9809684df00e4001426ba1661fbc1354251a18e0ef2103c6cd0da627520ecc74d12a50476355867681ef047467f8adf0cae094408e80f7080a335c1438f691aaa119c1fb85df1eca3d8c8e8907325f503de56f840515be094408e8cd700060a1c7b481af0cae0fec2cc8d550e36179c0ec8f5901ee0b643a1858904de183a0ecc2e51932081c45094b303b109462048ade823b2b7c08e8e8c839f03c44ed411d8b320fdc75586570812101475883fb1d4e0a142c8803d1d4a1c6c9c381cf20e21ff482484dd1d5a119c001811d1d3a0b9464c81d9040e52ca08ec03d0b2241c4403879905b203dc08e815922ca26b20e7c8a11932116c74e83851d59072618b84b702d600940e480bf05a60564a53874f02de073c9a682390402287c3d685c9241e215a100c7650566196426f41cf82b2529c3a785211435072605f83170e9e05bc50a831702b2529c9ba416f896e05bc9a341c79c524de2075c5f501d5062e36f82bd069a0c92095c18f24810496501806f14990436021810d12be41dc02c8d0a821b010c08683f302550436216873b290e01ea03ec02300fa02340df81c712fe00ac46c82a302010426a5a85bc813703c4008807a803f118416e8f8a8023087c110837b0e6e00440c387cd04ba1f2c0e7809b05d61a142cd834301e60c5447d809b218e4e6400887cd0442097441a81cf003e1a5c1bd87370f960bac342859b068603f408485db024a04342e585c9272e325a086d399218e04344aa41899cba04361498e648137004412e8221218e0c540e7801f0f9a20d49cc85db12ce0b0c08682fc80230c54863821f087208841bd873b0136062402080110257078c83b401180220fd448382210136062418a90c7043e10e4211804100460f9c60780592732176c20f837b0e7248f41f183f511f6007c5a386288137431c18a821f0872008c09981a507ce051c0a58201062a431c10f843904420dec39d84270772159c00888fb0046026c07e82508023431c18a821f087208841bd873b0e6e4e6447d80230816101c20683f9002204ac0fd8201028e052c0b9876909f2072423f8109003e2d1c0c58b5329b2394a095c2210022087c0c480e303c604ac6b3802a83c7016c0f1412b815204aa008c011126d072610f82d1181d007e9cc8315003a176c084822106f61cec86388fb043e0ae42a992550872032c1d48107073e109c00f83f303923b1c6d28b5119160a5c81243a9862a4e6403f822106f61ce41f085db14fa3d4a168c43907ce109a084c109024a0074084822106f6) (q (ReplayFast.packedGroup 6 0x33c2148c4b01724ef462a850f018e221c10e819f1b7e31ac56c8c6904221d2c25990c712360d7c5f78c3705fe0c6c1b790b90f422254068890a819f156c06784390a26046c6358c63091a466c59d94eb186d046e3ae86e70d26056c0fe81fb03e6100428a855b019e005421c811b067e0f8c56c85d9263e109c22383870302117486a415b8a2a1b5c2238c550876156c20087e318c61a2463483e108ce116c1eb804512062b6208dcb8b18c62cec3f1811b04661704635878b10b248fc3448c68823707ac1198c6b0d2a059c5f741199676082c3b382270aae31749de8c55017e050452487e30aaa035c3c4883b0a6208b461b40d18226056c06840f985260a4476540e589c21752044c0e501124952079c647195e2f64913403b9f7203cc01d82711fda09bc23082fd130903ce137846105ba00ec1388fed017e08fc0798d30807709c47f6826f08c200ec7fd8163200610242068ec1036203e408d880723a103e613781208077400c32b826f08c209c47f6803b017e10241fb840d1fea3b040d890c70872104c1d48e5502be0b3c3cc811901f2116c7fb42cf8106201c41094c71bcd09c60868d3084df09bc69840f381e6331a137c4c104dd025e072809684df445c68540f381e600248278d0a8013158c10b812f086e00240ce8919007e16a2004c43700ee00241b1910a801314b42b18009062a0f6c1384009865200242b183630f5e0acc18040098a5a15fc1db843700ee154c1948563042e04bc1b1800910220f6c0ce857c801310ac2b1812f0012000c10b815906c606a400a86570c6e231c9e3841104de0674278842107e2177c2b885690af20c341679403133e181c43884550f2e43eca1481188aff0edc25383290ac60d8c2198067086e284c5b5831506d610ac5b88e5116c915f6885801e876f158c00a83b7007e048a1dbc52d120d0ca600d865b05020edc194457b9d460a547d743298cae224414a83e682ff05fc23788e680430ca401043b780b2212421b83b700b20a842a9931a876f0a0432d865711a90a0600d80f70cb60edc32b8443050210fc5739425077e0a547e942818cae0a04573843f88f20022140c3b70cb6195c2218afb083a169c31b885d050200dc35c85cc8503195c57d8563086e154c215865d056608841148ea9087e0a0441a894f0d6d15de2b194bb08564ca4267932c876f10dc2a9865715be2bec926805b085619741db4563886e01ea0bfccb9232e0f0c4b540e38cd60f2465c409782fe04bc04b80e324a915863af92c08abf04bc0e0455d833e1f5491581f5026d155e2ab855b817e29222abc16b0a0606440d4820d28b61f8c3d5878b01ae155605c8429189514c69de850f1936315429892a715b24a44634453f979614fc3a5843318d114fe2198c6a81a3027406881d1031a03fa29cc42b076514de21585da864704bc19145358afe406c1e690068a67065424a8386850f37f41438e248a5328dc4e4816a8a2f41f44d884d88a1728ec51a84ff1465007e00f82db05be000a096c015025914261ac88a682f7087c0bc817b0039087e23c821f09aa06140c3805710d1141e20586468223044450c44fb9a3e1bf20b7d0e702dd09e613c8d0489f314a492488550f4e14149b2828f17f913de289864689d312c436c443181ee0cbc875406b80d610c203ec0e500f9114e71380f108a503be0778fce89bb0b7416a8ef889af07243f4409382f201040be80150126108c60742b9808205e410f9435025e05f4a5084d706c2130c1cf82b889af05e487c44c380ee16a42a981a6898305f40084007a4a2001c4e744bf87ca109a207d39907390b2616487cd081d12f60eb88ea896f1b9c35644b183ce12be0d9801c893f1d4c360911b0a99121e4be82ee88ab132422a443587aa247a218c2150f5a10c44d0441b8e421cac32243c196b62e245438a19171e02dc10991471c710e1e02d8e82869b2abc1888bd686830d644644063854e253c031406583c21a840328b6286674b5c86a89c6861f1d8c24341178b220a5484081170f86002c3c091be861703940794305860a350471d430587820f347d342b78172187415b42c587f2109a06ec0dd08c109c626a890684cf18b431887b484671414199400f801e0064120867681a701a41aa8233022a034a026c04d047702fc526404d98ce01340708c6a809b319c25c80690ea62d1402642398c3a1d5420d41e386024aca0e0c041259a070444e407580ea078c21c41e78cb603c20e4c26104be38220dcd48f206505be26c807e82d705ac0e48a8f063a05ac0e48a8f03ce2e9c0b78b9906822e2a0b5cbad058a2eb411c802502de2e640e48a8f03ce2e9c256893502de2e640e48a8f095a22d442b879d0ec605045c0816b16da0d7429781b916ee287c188806924f905ae0b78b9903922a3c256831702d508e6a2a8b6d03ce2e9c7358baf039212bc54741e797160724547816f173210d42148a1f04ee2e4a0e4d31304722db40e486911759072611c8b6d1b2e2ebc11081c904e2087c50f8ba7042a05bc5cc84ab1dce214c42c87ef0f16099c1bd873904762ddc0a494a50a5e0c140338b810576079c06c423b843e287c11d8ba684cf2db41b3849f004908e65d3816f17320c2c5d684ab1d1e0b4c138821f143e085494b885710b21f1c447878b061e2ddca52806701b202c433a82390b86) (ReplayFast.packedGroup 6 0x2fc50c42b1817e290a13fc0bf14ad09c605f8a5c84df02fc5174231817e28da116c0bf149508a605f8a06844f02fc4fe421d817e27e2100c0bf13e107b605f8a00839302fc53241b1817e27aa0c1c0bf141d05b605f8a3c82cf02fc5314165817e29820b1c0bf1465057e05f89fa82b734d45d44143a7fa3d7a095c4b11c4104964608188823713744cf41198cae0fec1fb84f28017201c0058488822b005435294bb097d0446217807e8207195c1b940ed896234ba06bc1d3258501ee869824880471a2434a807b003a035c47d82b3011e195c23980231a4611ac177853b097a09fc3fb8e9280f710dc06b88fb00f5035e159801301ae03b4180916481db0acc00980d70ae60d8438683751cd61d6432b8761083a08c447286930859035e1ba82b31cd61d644b087610d12195c0098369056610cc04786f7086e18dc06b916508de05f419480651b8e1ebc4cf80031352254206bc4371d721a2432b84b105660dd41b08369011e08a44d387af00fe035c736846702661f2424940d78d1220b2047c52b011d034e222801c811f10dc04785531cd637a2047c6951cd60acc32b8437011e354c24386e9001a10cc3b08015240e359c00e8249214e442c2b38516811f1c3421b8e6b05661d643b09207036d013e1828fa11f3a0f1c71a4031a8ca14dc1f84017886602fc027801701ae1af40188b8d06322d8c6cb852f022100c600b8221062a0acc08a80d70292195c05f8329294a15b45df4017817e3ae4253807b0cae005c73580ed0566023c0068bbf294e0f0200bc04f002e00c40128b89150e0c5ca758b630a5e2df2018c017017e3ae425380d316722824158874f168a00c2069c017009e02fc0698a4713ea13e418b8a3f0a5e28b2069c017009e08cc56b831721222fb43c2852f05661fbc61a91ed1785005e05f804f00f6005c4fa8a6f150e2b74050869511a6003432d81c8802f013c18b80170a5e234c5f986ab1695005e0278317063a005c5ed8c3b0d1630e200bc0bf009e0c5c00b831d0d2a1a4463640179d7201ec4698b6317e62c741618b0f001a0d3c6ff80171631013e02780d701a6013c05f80ed8eca50bc100805e81a7013c3b2942f017e39ac35e80ed04020acca538d2d0781013e02786bd009e02fc0768a1901a60092076c00d01ee023e3558765011d034e02786ab001a1d9405f80d3294e03dc047c2b30c9e16040478bd9066e1952069c04f017e3ae4253807b001a37f415980a10d120f02027c0d3017e03b456b8c65148e01a459c820d009e1e243ce920518a61ad403d876517120284159864f032a195c6fe88d701f503b611083150566040c5c440d3817e034c59e80ed04420c5415980250207045408c40ed817e282410a82b114de321491f40d3817e03b432b810301a6046c1178a2c823702fc03d810313ea292c25c8753247e215c3ce811b0a5e28fc27c86950249046e05f816d0a4228b4522934d1c9a08149f140d381da02fc06984a71d71034e07681030142083c069806915b652a442c878b12f60acc54b40d3846602840228c6d15b6034c34a81e0820702fc50c87c1150e2e34a53875303d903b610780bf04420c54159865b01da01fc081885310b242cc3c58115023228645ad80b701b2019c2158b8305c2388208cc22102920ca407b856d294904560a4841d12f21f82081c2b301da345c3a98b8d065211cca5240ed894e00743e8832912a9013e82d804e81af052406b40dd8856328a06bc00916f1034629691a30e3e060a026cc6d009a2b72067c221099e040a063c1190d2a035c0768119105229243f188fb15b22e2c06780c728422cec0688bef06aa045406e8ebe82332e2c07680cf018e035ca108b3b01a231ac1ad811b094e02fc08c801114922fbc56c87e30682325475f411b9716035c59d8c6b06b6031c631874f019e31748c887e30ab5046607684a70232004456c4119818e1a4494140ed81ae02fc52487e302d604645f780c718c602fc52480cf18ba035c59d83470df21eac3c5929918961e9442287ef01da0884a10811b18d6139461b86e10bba1ac40959095237209a45e28c2305760f5483e833a8237033c62e80d716760d1c0638c630df21e9c42a820f2539046605f8a49068e033c62e80d71676031c631836918d61d3c4a940ed868e033c62e80d71676031c6318ad90232027493f8c690d22046405f80ed019e317406b8b3b068e031c631809d0df21e9c42a8ad9041e50840688bef227a045470a800302ca152208cd16515b202fc5248347019e317406b8b3b0322031ca1080d118c61f8c2458eb102ca381a06bc0d71cd631aa06bc0c718c6005405f8a49042a2e2c10d80d101ae04bc2b781d3186e0d440638c63019e317427f86dd030a129c91d40d7818e318c56c8213019e317427f86dd0436034406b8bef0272515413a92830dc630da06bc0c718c62b640678c5d09fe2924068807b00d20c5c72440d1817e031c6318a49042a033c62e852b18d613f494e852d10aa2cec3d3819128b605aa063c5ab18d2033c62e876701a2221c291908f25362b6405f8c55094e29240a082110852312c05c80c70f12035c04e88e3186e0dbc0cb8142818f031c635874b110e2b6444782ff17de0d9c86340d1819e317459d85570be231aa067c0d1019e046463540cf8be2033a08cc0cf28de046456c40d18ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xde47e48fbf0bc20e0c7c682930fda3f1c6b68035010602ac7af82d70f7a1f0c3df90490f021dac9878e77014e4c5c83a860b01721b7410680d90c7618e48d4878501ce169433187ba85af1fb416b82ec815708f47c6807b06f23f2414987ed1f8e0e4484088b305b2016400180ab0082119c0f183991f820a643348d7487231ef43df90470ed60e421d1c3f51f890e662d287c91f790de61498fc7081a07e47af8ea700920de4012839905a60b240e78551000606bc7e243999d4e0de4012876d0f7a4124024840907ee3f147df81af0bca4bec0018fc108ba289a1bcc049110e4592149c293081a124a149cfc911520a4c176cfb1083a22ca173c3a90591095612a885c847b10fc03dc23d1c7e256411e8e3f074608f471f83af095e01ec14380ed047a38fc17383f31c8501ee11e8e3f05da37f42fd83991c4a020403d829907b2411203dce25047a38fc1d184af1c9617ec1cc812b047a38fc1768dfd07da4c3418f807b0eda0de43e143ed85da37f411e8e3f07b31f3c1bcc78106f20ebe23a8e4880f708f471f859d095e0b7c16c80ed1c661104339807b08de52ca1ccc23d1c7e101c5a44379847a38fc01983a285db08f42038e3e850f10747104033835e00cc3c8423d895e392c2c482ed1c9208f472685990a560ffc72183791bfa379c3fe9049169a389414391ef047e104c169848a85db0bb41bcc23d081a3932176c23d1c9a16642578e4b0b1237f46f388070f06200c42782ed0922000a176cdfd047a393402485430a1a06bc37b8b4d1c4a0a1c176423d847a0e3c2fd8379052603ec076841d02550de671f8379000616340958399047e200416982df05b21dac0768e33083a3894982863706e60a9c10383751c250e2614a8d9109d60bb405b8d57041a353a126c7cb073901c683e81550d6a01c419686790fba264426f4071a0fa055435a819500e20934195937a86a71d2c2e383530e5e1cac44686c086a71d2c322887b10f2223c43a852886670ccc2d785b70db10c0e666935f0e5e1b1a0f5c5c50ea212ec0f58883112e515c8fe41eb8f1e1e8c3dc81eb249d0bde1818a5485a3141486b885510ea1d3c8a0427b8716005a01bc85910fa1e2c42b881300da1724a1380d507a6106c2c6803707da04fa135c3eb07e641520ccc149033109662638522848b03242b041f18082145a091c0ad024503f639b80fc834b04bc4a3409f813e34e20d1c09f11c1060632b9436814b0a3c05241198b960d4a082c2f90345040e1a7826a81fb1d0408240c583fa0312060c65d03e1026e06082d08093060412c809b01fa012420681f901ee040c26384c9023229d418e88ce8233102422381188207195c0fc840d0812060412c80490d5e040c24a837713ad040e32b83eb048a040a0c0c2590092131c04d80250276195c0b58259094e03f402485fb0992060413d885910fa170c32041818cae05ac5d481e9078d04ee107820d078d026e2068da9013503f634a809b8092195c24580070eba0f641d78425071101260d2800704b2069432b85990d2211cc23780fd01361364206804903020faa098c13b0b8101260988048834b1c6c0d282f704b223ec26c42518a0246220d2c48b06d209420c0c221221a06048d081a489e729f49508495132241f2003c2c90cae001a1dcc10f06e50bce1bb82f2840f0ddc1dc40078b32081c00343b985520ee2245c5550592195c24590c6892707e407b448b8e36122c29e449188e60b264dd8259803a026e249809b07520964097825d0029096604d825909e6195c2b583a9286e194c1b68dad06ea195ca598db11aaa0b24a5181fd11d20dca12cc65709e6026c1d483eb07ee12441ba837713aa0964a48849289e7195c1f5810301361c3c38b86110c2a0914319805b09e5155632b83ea89270ea41ce409b8752026a084c1090925154e2e293d4871b0e34a2842b9857245922a4c4ff22f113e604a84f885ef195c33e870905ee0f6224bc497171914ee03592b68a6f04d4a5240f38bee03ca298c76309d114a635990e8885b1004939842c833738c426040f180d208ea068c19b134d02fe4dd93b9003a03c42214015802a02fc068450b817e142a291c0150ab9148605f8528898702fc2614171817e05c2133c01504cd0b0e05f82c280cb02fc03243c1817e0f02187c015061d145e05f9102839700540e54075817e01d2091c0150245011e05f804685a302fc1684391817e0e421ecc0bf07b1041e05f8106873f02fc1cf40bd817e02f206fc0bf01bd017e05f805e80a3005402842f7802a0bda287c0bf0fd50e2600a8388818b005406244f9817e2762279c0150e0101de05f807689e302fc7544497817e125a272c0bf1229138e05f8e1689c302fc4e144dd817e359a267c0150c99130605f9206897f00544d844bd802a25c2259c0bf294d124e00a87b4891b02fc2d4448b817e459a244c01509c5049e00a8126825300540944487802a15ba20cc0150831069600a81a488ab02fc4ff4445817e28aa21cc0bf147510de05f8a2c885b02fc5144421817e28c2200c0bf14690fee05f89ee8057005401543e1817e288a1ebc0bf14250f1e05f8a1c876f02fc4f64341817e288219fc0bf14290cee05f8a40866f02fc50b431b817e27ca186c0bf14490c1605f8a5085ff02fc4fb42fd817e280a177c0bf14bd0b8605f89f4859f) (ReplayFast.packedGroup 6 0x6e03383290856029c1fa80aa8033003432b80192042409c76e89651e45006631b82cd0b9e17847c14009856600c4004803d05f20bec00c801b014a10cc95c804f09b24dec4df80c0809f00641ce403d80620064052843320fa017a018c009003602946a882b3049616e415a40198012006c052800d0cae00f403280870eca008c11082b306da0a7c20e899320a2052407e81b70a8211c474d8019254a0cac018804f002d021e296809280cb002400d807719961d94159847e807b002400d876500460884159801d160a0a7c020824c804f019c03e838f001a195c21584110156002a004c01b014a10cc32b86370cb61d84033944300120ca403283e711f225549a687af00fa00f404390fb1352177c37b836d1292009a032c65b0ec20ca40048025039e003442e83ad035e11ac314401b8036196c18a824e8037006c327865d0d9e10ac76680ef002e196c052806502121674011869882131ecc23983ee80cb0c548b2401b88563b3408480ef002e196c0528433062a0acc8b2801b00c904260528433001a195c689831505660b0c0df806481df196c18a80a522ca23b472c80ee814b196c15981090ebe0574052811f04420c5435e89c5070a0ba4886411f821200742378109001a135c05282b302ba05d401184330cae047c00d8bbf002e1a0a08fc01d08e6129c01284b3078226ac0d7846b195102963af82b302ba042400e84a702ea008c219800d0cae06a432c821b1cfa107416086bd08de2efc052811e82bb1d84084c17522ca196c19482b30d7a4acc0bc88b309aa003442e865707ce18dc0ae810882f3196c219916506520acc35e92b3062a0024011824508060fcc39f862916a21a44997417582ea196c2bb417593261d82052c00d0cae18dca01802f131e26d40528704809f003432b8637005e263c1c5804f0e0a0b5416640938012024a0a6c47315dd047e25983c0820b0034017807b0de2195c31b877304c63f9200dc00d0cae2842006c01b0019011e023845e811f01bc03681ec801b003404740ef8cae01ec44484b2811f10cc3b0865d01de023c159942f1cfa196410d8993039a0b049bd905100bd02f645e806d017903be21982b309820074239808f0cae101c20583f90cb610ac3b08ecd214e092406d85b9294a005c65e853516de2d42073cfc913ba4ff206fcab500d210e206bc1bf079e256a05dd3bd0439024e5bc88fd0645020e1fc85068073019c01c401380822c12005c07b07ea0fdc1fc83f322ca510c005828101ee2bec875837301060a9499082a3249a10c41af8361040608840ca848d02ea028c24d91cd073e22f4314400b80f645940ac807d07e60fdca0183f507f2002c06380d7082610a420f83e301be004c42e859f000604bc15c88bc8027108c03d916502b201dc03e803d072e201c3e280590126000c2cf93fd0176047c1698e9d1d4a442c009888510de22f206fd40300fa00f41cb88070f061ff48238fe31d6218a47e78d470712250c7b440d7801601ec8b283f507d6537406b85c31fc1035e1fa807b22ca002c1f5815900fa0fcc1fb940307f2035c02c90770082000c2cf93fd01760b4c74e84d3044611ec33d83a681af0fd403d916500160fac0ac807d07e60fdca0183f910ba167c0018ba5144d002e03d916502b201f41f983f728060fd41fc842b001618a442e859f000601040bc807d085601ec01e83f307ee500c83b839300b2510c8b280d7068e0c5206bc39710021dac31b93fd07ce342c16987730c12177c37b92a507e102ae01c807d071e01ec0558041174a1f2471340ab80720204005807d071e195ca018003082e201c12a800300f645940ac944300fa020401e803901562c1c99685710b6e4de41f840ab8f061e642ba8b09237d002e03e838f0cae500c03d916502b200f402c8ecd20ee010400180ab01de15d40d784170016279a055c0ab00f5029e215807b007201f406b8ecd014e02ae00b82b32565029e32b8637007a029c8ce80aa81af01f401e8039010e01f2055c9871fc9029e7ec83bf1f95021e32b863707ce46740a6408180f6006c03d9165010201ec01f87c9010e048c2248d9507d6067406f408780f6510c6f4408180f64c4c8b2407d806600e60f3807a806b0f6c31f4033847a01ec0198ea71b2a22ca019c033047a01ec1bc8fc905261fb404e80350102020c7af807d053200e443f407d81063d7c02c83791f920dcc03e86370012197401181f7059a06dc1bd82d30995020e02c82a1083a4c6c3be9264810308f4459407d86f23f247af85e31d4e00d414987ed06e618dc32e88b3014a11341668059256621b416981b705f2411c19c900f06ea0d2c7d840398bc6020414c8273208e21b43e7878105a6029c2c381a90dee0d647d8836d06ee0dd4196832b020a0ab2019c23d00f600e404183f91d4e0de47e48f8d00fa010400182d921021f0c3c080330745020e7af8943116501f658288b2807308f47c6807b05261fb47df80831d4e01f47af808701ce00e406b4087810e08f4753807b06f23f2414987ed0f7a1efc82480ab0ed6102c0128fc525ee0f7a073c23705b2035e04b8002815708f47e3807b06f23f24149800902d618e431d8ea7007e0e642f083830fda35b482387bb21920c843338663057e3ec4073878506ce03541eb407d80fa0c2c20580d7054222ca041c23d00f6)) (q (ReplayFast.packedGroup 6 0x26e1a8929e801f2dac018805b182e180c3a6834706ee003c0f0809b0cb22f7c36f8c4110f221d437f409b801e2dac1ba803100b6305c301874d007210045928123041a03a48cf891d18162eec5fc92a50196028c586848102922aba007cb6b0062016c60b80390802003c5ef835f024605840c3400f96d600c402d8c170c06026c007878d1102509c5f6409b96d600c402d8c171be22eec18f836d0072026c1a686ab0a61026e200803100722dac02d8c1702c2061c04e8126801f2c0c5b58401006200e402d8c171be22eec0b08187013a0c7c1b6837706ea051c557834d04223064355905b0162003c5fc87490c660bcc3c9822b03f6026c0944147819e2de41918107028e146c4ae418781aa05ae3c6888104c23b0a02dc68902d623bc5b58347080200e47358b25041a048c01881e1161a1204557818700b603520c3c5c70ea2063c3c487870f1a223c3d38881036a23cc089872f0f96129c35f416b807223ec3448481155d05865f6806d080100e6200803900f6016e0368bec8073019c03e838f00b600e40b581f10382147201cc05b160600e202dc1e100b62fb4018840103d62aba02dc1e100622fb402d84a70b8a019c02484c918061c9444a88930ff221f41e8917b27b20e6c5fc8bbb20aa032c3198983058a2dac2188afa80b7078403f83bb12e6016c1108e6c80b72fb4020907700fe019c03e838f00b6526c70040398062012403f816100ce01f45f683c900721a247f28c170c0608fa01cc03902c301fc001807b030e0584557416b97da04bc3b180cf0442073c199816a839f2fb420081cf00da01ea0fbc4451be20f5a0e6c067010101960f383e68047008c188806482db07b4188816c8037006c050802e836f3d0c16e8ee482f7009c21c8c17118a2ffa0a8c2fd0c0602aa099c0b50c06031a091cd4b080103c60368438816b00146338767016a4d2456e40b5816a05641ce831d18da00142688c66816b03c412d807a800b00143488bf3045e2e3a016c00509aa001411d80c70a8600b403380b519a222ec04e8bc90246049e10b80cf0ec60ccc0838906824708ec0168067018e02d46688b3f01422e3a05ac02d000a150c02484fd016a22f4091804d02f6032412e90df2669048e110802d007e048c04b8184824707ec0fa848c816b13f40918906805b00b427e854323ca43540c388bd0182119c8d7404d80161042016c23b042a031c85e88590f1621543d391e5030e2cfc08988ab171d002e1f180c0800b150c6368005016a129c492804d20c6111c630802d167e04bc3e5400598da309c1898c2718da08ec063821502a2171c3e9949b15ba0c0c5e484a7124a001403381bb189e18cc06581270016109a093c23b018e08541818925094e309c34f854300921dc43e487130266049c630802d035e2cfa093c44708f613f424f4005829608ec0638ca7167e00b46308901073640cc002913b189d001622583b1029608840028939024d02d611d80c706e231b2016c0c70eaa08ec4de85012956215c42a885910761e9c3c58b8f014246244558cd10a4a2dcc1aa811300ce00b405980b517e614bc61380f115ba1bac6ee8c6d0296249462c848f087a463a0d7c52d08a1002600483b8817f002405f41958012143a0bcc00904d5031e00480c682eb0024290416f80120ae20b5c00908a5059e004849c80eb002403a415d801205aa04dc0090135041e004810682b700241cf405d801201720a1c0091049047e0048c5e821300246ce41058012349a07ec0090b8503be0048e1081cf00244a540dd80120ed2060c00907d502ae0048454814f002459340a580122f82049c0091779021e0048bfa80cb002457e4061801209c2027c009046100f60048ab08067002460240318012304a017c00902cd009e0048c1a80470024618401b80122d5200cc0091819005e0048372801b2ec45ab81c88013196c00681ef00120d8c1948019004900360048363002e003432b801b06521d843418bbe8037005c00480a5004a00643b082b30492018400d85eb026a377200dc02500321d8400b86832066002416986570716050c07385e30209006600b8009001a459409a801905664acc314885d035e0eb200cc07728864594215801700120294219851305660c541108619256613c4217898311f1005e00d801700324d34264916500f6002400686570966081456f4019802e00640118329004d008e00b8433014a05bc29b80088033005c00d846900321d8453e827a8033005c00482d30031006e00b800905a6029421980dd02de504c00cc0670652006c9fe8032802f008c00483630012005c00c9165288601dc29782b3062a10ac18084f105c609343ff89828033005c00c80a50866007402f846d2949006600b81550d6a14e425184572501005e00b802f05660062017c0090a5e003432b8017014a0ca42198955005e1044215916500ee510c00481350062069c1f8934316a215c41238b170c5100c632b80090d2e003420883e9097e340418a402f865245942198d13236e18a447c873f16a2116471e4019a2ca052468d8d58802f002400b842b07660b4c00686570c6e388400c802f131e0b341028704803310cc0528009195200c400b83f31c4210ac1d9800905a60294219800d0cae081400e8bbf26e200940ad8159026a172c81480188063233c18e853714e9) (ReplayFast.packedGroup 6 0x4d7c01bc8590f1603c406a4031896a12a40f087f3181100660078dd901421d545ff817b0172301c94c90ef00b900060078347000206a400c808d006210e41b6918909fa1404608919b0c8e2ffc1ea83248063003c00c8001041e00c401b806907c61a2428c8071263e07849af8857111e10dc03c8447084101c61f186890a324c7c22384e280d3003c00c868903c201a425380ef289d01a601b8001068e00c400e80671b960634324811304ba459201bc03106c2003c00c87550002083c1ba8347006e02848c4850117ba063c4a08bb9019601a43c3878b0f4e21640da94510226129c34481e1097212ac5568c0104ba20d2034c0a101aa01b45f5403786ee0dd41a3844502c6063c37094ab117e214c1ea87ef23d246b4186826920aa112c5f4807114f900c600c8001068e003c01880370c3a024c0b1850100d24d12049c0a10f5201a6344837c806f09bc1288bf6806300640078001041e00c4050826f0d1218740f093db086d00c6018826f002e003c00080190d1207841078ee3006e138a018c00f00321d54000820f0d120784018885923e61e2c94c8bb7006e2fd425583708063003c00080190d1207841b0820f0352514425a819528a2129c0f0826d003a00c45fa8037819a1a4c028403180ce06ec0f04019801e00040d48347009e05d400c8087046600dc94c802701261e1c3c587a710b200c403480cc806f013c05b81a902ea083c119897b004e1e141b081030149006600081a902ea013c00780170c6600dc00e8067003208cc06a80270f1617cc42c8069801e083c344869300a20784082936e803300dc00e8067000206a40ba804f001e083c1a38019032214048ac4037800206a40ba8347001e129c0348019032236843ca803680d3005c027800f07c64154063839b0466253401bc09b004d00061ba8001006e029c1af8017019601a40cf851b07c646bc0519055093222b4085848703aa055c1ce4069802e00dc027800f014e39ac013834706be0294000801909fe065c03484a70a96214c3f78845253e46b429382bb04d20f542258be9139a4152034c00f006e029c7358027003213fc027835f014a1b7c3a78069000200742af8067032e005c1a3854d09ce04fc1ea824d04d22fa202dcdc30e82146c0cf91af07c604dc0d080c4806f016c01b82291cd610e2079c0f503a100de007834700d2016c0798e6b06be2f9405a8037094e12a425a839d1812033c0f040f380d20d1c02d8b2b06c22c6c0078b2b163a00dc25384a9096a007459081e103ce1d5a01bc03726bd016e0348001068e003c37b860320be016c8bc84fd01e62c8c8cd836c81e7003c1a3805b22f201a430186f700020dd4079812f002e03fc2438185094e4d7c60f93a681ff032c27e819f278e23f405140f386be003c1a3805b22f213f4034860320be00041ba80ff024637c45dc8dc307c6067c079874109ea068409b8d2b018b0314244842682471d545528bb3016e2a8c5ed40ff86be003c1a3805b00d2180c82f800106ea032c07f8bdd154a370c919819f01c2056c83280a3073a0784115815681ff01a402d86df068e003c02482c322ca0e74253935f10b204fc3c5826901aa0274383405b80d2003c1a3860320be1bdc0008375009208a40b1835f033e07dc222830d0dbe032c8a684fd00b646bc09b81e5073a056c46f8e2280d300040078213042a0fec02782291cd60d7c21c81f7088a180c18680cb00b60d14452887d284e10da02dc4fd0a164f1c01cc8fd1c6100061a38001009e09bc114861d1cd60d7c21c844515ea1b7c43c887511ed00060078215000200e40538b1f0c3a016c27e8519120a2caa02dc00f014e085402d868916560db430184350c8d016e053861d001e07849ed8b1c8073003c10a8375068e0124735835f0072016c5ff91790c0613f4034809d183a2f9a034c19f026e468c0e88aa903ca03d403490eb0e0d016e01c805b013a02e40078755033e39ac1ba80490a36468c0e880f507aa247c301800f156a2a8c05a40f589ea1194208405b807239ac007821525321ea448e817b0f0a1e342df84a7104622048c683d525d2437c6be81e08073067c735800f042a0dd4043802701721d3c09b8039013a4a643c588590a9e129c0e54039801e39ac013851b033e1d3c8d1803d1546031a000c00f042a0d1c01c805b1cd6000405280870032009c36f819701721d3c94e84ff20be214c292828f24310006007800117fe15245fb40018c3a03d4440800115ea304207ac00f0eaa085442d878d1056153c2a6905b14aa0f149d34001817218740078755042a1fd44408af5251619144c08be50c0217f41b781970dc246b484a80f5051e198c2d1817b05ee00042b286bb090a0bc4351405b801e085401c837506da029c58f8b231636065c1b7805b110235f404dc68903c1016e05c80a70eaa085442d878d01fe153c60c905b027a129c58a8a6a80730d1c1af8361014e2c8c4f08b2a806305d405386f90031003e5b580390062100402d8c17001e048c5dd809b273214745578b2502d64242091c00f00b6305c5b580310802187c05b88991be2476443b8bdf164a42cc3bc819d21861cdc85f409b83c2003c5b5803100b6305c301803908022c342408c41155e21dc11081490fde0dec39c91b722560a9c15082bb0146063404d8bdf10de4c0c59280e91815))) (q (q (ReplayFast.packedGroup 6 0xd6c00a815f0a06491c452887d0b5631040f640158156005421482ff0b5607b417094450175005600a82fd0156003c0d884e5044e1a240f6801905fe18749ed82e08033005417e85150d120f8c98f9351073900561db800f0362089c04680aa801f003c73582fc801f00b400a82e1044e003c00080ab10f6223c01381ed096a17145af87290031009e440882b10b6009c0ef821b002a0b8405582270eaa0124015854709fa13fc0af819f04b208748c182ff00b60f8c05480f28057009c0ed801505c2089c2538545095208740a786a910ee1fbc44088170436003c000852d04b2057c8a8843b20c6128410081fb02a6062c09b831b005602a44714027802a0b841138031096a12a40f6821d005a220442d929d004d00c600a82271c72216443e802d8dee0b8405583b702a2509a013c25902bd005600780010be20bf42d581ed002a02ac17085c500333aec1db40158be20bf436d86dd02be370c17f80ab19ea36fc10e81ed288a0b82007c861076e054417e83670436431c0248227027214b448d8275033e0c6c947815e800300540008767001e10a49a4851f010e031c01e8a27098a09dc01940158002147c51384c50ece4d2421485f1000e00542d581e10b8e526c8b282c31cea180c0a14015800217c401385ab03c21d9c0078015110e423c55a877f1811005600780010be22cac10685ab03c2009c3a8842917fe24b405a400f800216ac0f080010be210e402785c72936003c114888707f60f5c2408603000e3f92007c001001e13f451381e1009e17c421c874d09a613141fd843702321082007c1e1009e171c00a80010be210e43a683d7001e180c76183fb10f2120443a80bf0e06129c394872b06c900560008347218d003e00085f10872013c1eb86030ece1d3421b85c51d8621e443a92471936058a002c4b121bd00060028001001e0f5c0188a81003200040188a81001e0f5c002801521ae21643c58755006e009401c817101aa06b401640398d1200045b88037004a003c1eb8005002a00e45b4804505a22d82022c0010a2600c454083d7000a003c4a4919b0c8e2d9c5b283d5095a08e201cd0d710aa21d436e90dc806f0004018800f07ae001400a90d710b21e2c10a81a90d122dc40b880d509f600041eb803115020014007801521ae21643c58c1901662dc442b88130bfe279c5b194cd0b920f4a018c00107ae003c01884d50ec6001400a90d710b21e2c10a8017003a099c03380d920b602c45b284e90d1a0452018c00107ae001400781e116c6171425a944e802b000401880151cd6249a00ac015006e00c400083d7000a003c46e833d038e02740ff8131016200e200ac03700620004344939909aa249c9528014806f00c410d84fd001e00041eb8215000a2a0401b8689124e067c12c8b67095a0504a28885710b21e743c5817101aa05a404e917e806f0004540800f07ae006400240318002003c0128d090a022da400080370d1207841eb8005001e00c4a27403780021a4c34484a703fe014446640318b8e0012016c06b16c500160ae8001802e0014007804f000200b404380b9006e00c4027403783c2113c063402d800a013c000800f005a0784018c689004e08cc28e80a6805b1ae4002804f0002003c02480c701de526c25a806d129a00ec022839b013a05d414b828b20aa05e4083934b04360f94935401981c20782002c00500320b0a002c019000a1a244b98019000a1a240f0800f005a0fec109842d006200dc6c3839b102a10da01bc02d00620004002868903c2003c00c83fb247e215c3ce8213009210842708141087605a47358113045214ac6fa804708f500c600280190d1207841fd842d001e084c21b84d9102a055435a845b094900b600c8001000a1a240f0802d001e01a40224019800223ec002c02d0032003c3aa80010872001402e803100f2085c0498071087200dca2840938872027414b828f03ae44cc27e851b17ca435c4d18c1080f3017421c8755156a4274034c29722ca03b2018c439022604bc0358ab4805b00b427e8001001e0124018868912fa12c403480ef086e07840078049289e129c1dd89730972436c231844708ce40545f58f230ff61404a5740698d1207842e284b50c82220442d935f041243e2018c019001e10e405a803103c2171425a82ca8063006405a8001009203c42e493990962459473a402d8032003c0168e9100621a242e480b48063003c01680ef1d2100b600c800f08721a240f08437096a154a00cc00f011a1bdc0008019045210dc01683fb006201a4038c4b5035501a601683fb0c064f542e281aa806313f4468850a805b180c3aa8c1f0f590066002852d0032180c002800f0eaa000401681d7022604bc0188069052245e2034c00f0a764e9a018c00f00923b6c9d3909d256d00b600c80c10826180c00782150092027420383f9005a30749d3402d8c061d5410a89051d22407c2928cd12026186c05993f5072900660608005000201241f180190152086c02d40198a36067c07a81d6800b03040078005165600b400c84fd0002466c58d8351163a172401d863f01d900665958603003100b60028b2b0c06003c1c0801992663a42002c00f014237640028c110a02334406f80f10059001600c800f1bb20f8c00284f717c900160078dd901421d5410a834f2312001484e84770062) (ReplayFast.packedGroup 6 0x6c9738e2d262645941ce846f0002001435c949b005e00742628027004228344e3847c804f00bc018810f16dd006e006802306ea0ddc1ae801b000a1ae402c401b800a00bc2e586b9293600c48b2944307b6133465c8963003245ca006c009009e003400d839c801b003400dc0050d72526c00d400d804600741ed8005005e172c01886b92936110c73084b50012009c006889e804f001435c805c801b0dd4004800d10ba0c6418980a100020ba41b391731659008e00286b92936431c011801b004d00be00286b92936002401781330be20174127402f800a1ae4a4d80c7006200242e3889f1fc9009e008839c803700640048e2080332e94151824703f607cc00c8009006e0ef4183873906f5006601782a3000a1ae400c801b050645944c181c500a20d9c973401b86be0066017924d054a0a8c8b2807706ee260c299832f034e51bc0ad400d82ca180c0304005804e006c0148045000a00c42588e6f01c605fc20a9196800b009c00d802900320dd40068763008a12c41748001004211cc00286d9003a00cc3548386806700c471382bd05aa0a542bd8fad07863ea2013c4790037009c0f7801a804f00641ba800d0036087c8b2401b804e000400d84b1003200343b180450062005c8b2944300ee0f6c35e80cf275600cc682810f02fd00ce36694bb10d6389a013c6910019006e006868900321d8c2d58009002e007436680231a0a09e415280950132030c45086cf08b61bd423584f480330034018801900361fdc013802f061200fc0208032807f00dc07588a080670064018801b0fee009c0178009001a0474019803988e600da019c0310fee0c2401c402f812213e2013c40f0019006e00c863f001a00fc1fc801b0b564e64a5a807480370064006851d011100660068045004e006c203803109620064019883d028a24ba00dc027001a00c43fb801b005e0024032401b808a00c40df800d004e1fdc2588189079a002400d80658ec60dec23c81f5002e00dc33082a500730eac450402f806206fc02280f9079a00ba013c045006203b401c8027037e256c1e580f8804f03b4006868900ca009c3488000804f0d5c1a48355004e2cc2032c51d001900e620380450062035c017c4b10311008e004804e803700c475b82951fdd00360188009002e003410d801b004604bc0de873d018218bc3898771035d008e022801b011e008a00dc00d1cd6526c0228767110e50bc0479165000201ec01c831702cd0036a4d8009003617c4006401b802e526c0228009005e01b4011805d001b3884a4d80310012510c1f38de910ba006c301800c80bb0884a4d803100121d746cb88fb06c238840b783db288601dc4d380d1249a066406082a512c620d4317853304b9011e736816f0fc9008ea4d800922ca017c03d8039269a23b401186030d2a2812017d49b008a0024177802f03061724023808f22ca017c725934d02d9011e017808d0392083c00b80450b92002411088fb068e0d8419d818f008e4d7c9ef88530e5618743f782890609011e25384a9003a09fc0b78e6c808b01142d585f1008d01160228689006200240998065026600c40048e2280b704540604045808a01660048872809f112c0604045808e011427e804f00a3002400b836b22ca068c17a809f0dca0a32027d49b008e01140048497125612dc6f4885c808f00c4004813329360f9a022cc65293608b406380091cd6125ca028cd0807300c400493a4806301242d580490be20604894800905ce3882004c03900620b242698031080a00e42f880310012060402282e7218e10a424583671d9a16ac8948e5b01ee031c26b8497063a07a4007404583f200c606e8030807b0a9c00b403981ba0124018c00915be098412f8cb903ce1c1a016c5670ae216c42da85b9061e0ad2004c0170072102c1bb8375081a0064155803d005a0aa422d80090062070c73580a9015a30bc6c583dc806300641b6870d11ca17e426740098d2e00e400c82ab080e12c41bb840d007a0d9c044800916de0da40228133016a16ac29f802d20aa0aa422d86cf08160d1c2698047048603940184047818e04b425e85f90db623dc452887d0c86190430e8109023e03a41584045801200b402240098072006415581b90011011682a80c0807b365400e40398032364c6ca90c700922b0a01bc2eb003e0002019c9df053a0f34663803b050a3e22018c0fb04c6262a016c3f707f2250c56f802d0e0e09942588d0e805b250c56f81e711a900ae00e80590d3500a62398097003900660138473002e006420581d2803300a42588019004e1304044802b0106102c2068429005a2d44654402d805a036c559402d93be02f4800402b804e00ac2608ecd21ea0224710402b805600a486380c0805718cc06582c480530d741b08007004e0d7c04481b3000213741a38407013a388406e801706ea0ddc10382a902361bcc367802908fa16ec81984f31d9900a60998b8f170e0b3c06381d90049009e013819d011637a400e4027803a009c014821b034a0772014c027003a034c185822100520d0a013c3db003900662f88049053500560ae8bb101c22eaa007c3b7001e06c400a815f032202ac00c8049044e13943aa850129560234429885505fa1fbc3d3852b14160c6c370834f230e0c9c04e826904f900662f882fd02a202ac3a6800f0362)) (q (ReplayFast.packedGroup 6 0x81400980110479004e002826104be38bc43f8e748023001426b82631fca21fc7b540038962004400180310012001455940038022001400e801308e60014000812100060b7c6974013801e0b4c348800c80230b943399293000a04ac1ba8377055a0be401e80a2801f0014017400b908e3872002c077001608bc11a82d3004a459400285bf04ae0984007800305b2004c039916500160b4c1178005002601dc00883fd2201004e35e80fc80230dfc8b2801102ee009400582d3046a001412b8261001e08bc110801f03c60a9c07e86bd01461a2445094c922010046005800504c2459401282d3046a095c007800305b216fc03b8221002209741bb801306fe11fc016806280270e9410c400f80ce01f42df8159022601040be8013004241dc3e48e271e72021402580c70ffa171c404848310a2150c20980c0800b01dca21800b05a645941108005008205f420c80130f9200440fe8675273a079c00c8253001d0066089806700fa00847ca8fd10742119c7ed400580160b4c002801900060b7c16c801b09623e5200dc06700fa01dc17381e700763acc7f2910b00a60c7c83f8f6a803301dc00582d322ca094c16d82d505ba118425883771dca3bdc1bf820708fd003e16a84b11e65002e0f380190016000400783770012459400d800d02ee1f6a00dc0090056003600693fc8033003c00b8299001610741738025000a019c03e826103ce0062007c00b22ca003c0004019a02a0064764400fa7320034863800904422e34167842f001e2e22005d16505ce0094002800b273200340f380231165002e00082e7000a002c0f383e710ba0ddc00b829505324ff443f800d0036510c2d5868f054a0a8c02d8d048017002c012d165000a019c1c78015080a010c0128221004e00041b3835d00fa09841298d1307ce217400b908105321ef443f9049003643ac7a88e7709b6130a013c0671a2600541c7807d04c2094c23c81b6804b344c202801522ca00140929399001a005c013802511f62e3a013c04320ee015411082af0e760dea012d399001a0094097847503ad00960218221091a043453b8025066a0d641988000804704949fe400b83ce22ca002c1cd006a098442480551b2a015c0cd803b05b645940029399218e101c00593fd1165008603f84730005006e432826104a63ca200ac0c9003a0894a4d400f86e2031a006c015262600142598005002a00340ae85f106822a445d882110e9a24b42148b94801b005486380150036008418e800f000a0d9c0ae80250ea20034214892d151100868b2807a8037459400d803700f5006e0028e92802b0084013800b002a00140ae802502763a4c3eb803f03d62a3200ad49b0042172c00591650036009c0028e4b0d2a039c3e08025002a017c2f5852f20fa0aec18e813b151a2a14458854e803700dc005c0230042172ca4d8005008a019c005803b00fa00440be84ef0005002e02294430046009c01085cb293600141a383771bd2057400b802502761f5c06086330036000400580328037019c03e838f293601dc169801b0ab205bc3a38e1c803700140ae8bab06a6006c5a840458046009c01085cb29360014725806d007f0574012813b0fae0f1a019c2210221008e0108319000204d401083190002365c01994a500420c4c01385cb2936001400b8025067e2dd45bd806d129a14140118e7280670084019817d00260884a4d800506323d4c21780008067088401085cb000a0c64000803f0f9610bc019403fa93600842e5802706260c64000803f1b2e0014253800b0076005c0228b7e8017129c0008d9700ee510c03385cb009200141bb8de902ba005c012813b008a0f1c0dd8b91019618cc4c186190ba2002c299871309d90116012813b02ba039c0338d1724e2215c1cd881326e60e3c0ad8107250a393a019c313006500fe002835d0a5e0044253803382ba0cfca278b74804f00840138033293600fc03d812f0b96012403b8045000206f48858e1c808b04bc0ac81a9008900fe0028027025e526c0108033007e0c64189800116ea50bc1b3861302921ce41838d95264d00fe002815d0b96012425a803f06320c4c0008047289e0cfa023c367002250bc39c8613236e36540a6403f825e06f400b800502b206a42e5807b00ee00fc022c2d31fca000c03e8081022e3aca01fc15d0fae085419b800112120cfc0cc8e1d040e15f2019c12f00ce121c6ee40278066009a01bc06d00de003a019c005002e3a4c2f5805f269a0d9c9df86b5048202a405682c6804f459400284b300f5008600b8021094e00143e0815d01fa2e6c5d483410442052c3aa806d056e2e54065883514720094008842f030a011c00092a502262ec42848ba28043005c002815d000a00cc2e4800517520d043aa93df26be009c036892d0e56215c429885907360e345ca8813108a1e2c43e905502b602cc1e98021284e0f545d1858d015e279a019cba9042a0d02017ce7f0de10056549801507c1009e036927080470e6c083402180da035200dc0490a26013200cc87f1ef50036106820b001d001600b8005005e172c35c949b0062008c1bb8375001a006c0148cb90546040401091652886106400c8887065e069c28891cc8043001401785cb0d72526c00d8029003a00c465c800d08da117474d87b70e45006e00685f100460dd41bb80050d72) (q (ReplayFast.packedGroup 2 0xc002801d007200140098001005212c400c812b001e002c004823e8003001400e80170532006400082d30962001414380108027001400e8407002a0064000c00108e6002a008c00509ae004c008807a80330014130826300f5002e00184b10015000e001800503dd005600b829905a600540028e2109ae) (ReplayFast.packedGroup 1 0x80490be2001400181730325001600080490be20b4c0034003800210140078001009200c42d5800c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31439 : (runProg 6 (evenMask 217) (s31439,get4 s31439 0) p31439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h92 h96 h100 h102 h104 h106 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7728,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4749,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1960 102),Z5572,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2766,Z6721,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R Z4938 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2192,Z5857,Z2192,Z2192⟩,⟨(R u122 (R u106 Z2997 106) 122),Z6896,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5073 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2352,Z6112,Z2352,Z2352⟩,⟨(R Z3200 u58 58),(R Z7110 u92 92),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z612 u92 92),Z4419,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6476 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7459,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7815,(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4797 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2006 104),(R Z5613 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6776,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3875,Z261,Z261⟩,⟨(R u88 Z1156 88),Z4964,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2238,(R Z5906 u92 92),Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6965,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4186,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1452,Z5109,Z1452,Z1452⟩,⟨(R u106 Z2386 106),Z6155,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3232 63),Z7163,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4498,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R Z5409 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6540,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,Z7594,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,Z4847,Z960,Z960⟩,⟨(R Z2105 u42 42),Z5703,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6820 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3988 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1247,Z4989,Z1247,Z1247⟩,⟨(R Z2266 u42 42),Z5996,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3093 u58 58),Z6989,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4299 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),Z5167,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6276,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7339 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,Z4636,Z703,Z703⟩,⟨Z1822,(R Z5465 u100 100),Z1822,Z1822⟩,⟨(R u20 Z2654 20),Z6591,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3493,(R Z7646 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4900,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u106 Z2169 106),(R Z5782 u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2926 49),Z6846,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4052,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1311 u58 58),Z5032,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2313,(R Z6056 u92 92),Z2313,Z2313⟩,⟨(R u63 Z3140 63),(R Z7056 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,Z4354,Z580,Z580⟩,⟨(R u96 Z1530 96),(R Z5328 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2515 49),Z6428,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z7425 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4716,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1897,Z5529,Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6664,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3564,(R Z7682 u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7738,(R u1 Z9 1)⟩,⟨Z758,(R Z4758 u100 100),Z758,Z758⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5576,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2777 u38 38),Z6728,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1083 18),(R Z4944 u86 86),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2203,Z5861,Z2203,Z2203⟩,⟨(R u122 (R u106 Z3003 106) 122),Z6929,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1393 u95 95),(R (R Z5078 u86 86) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6124 u92 92),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u122 Z3208 122),(R Z7115 u92 92),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z616 u92 92),Z4448,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5378 u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6487 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,Z7486,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4813,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5627,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2841 127),Z6783,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3879,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1162 88),Z4971,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2247,Z5942,Z2247,Z2247⟩,⟨(R u127 Z3050 127),(R Z6973 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4262 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,Z5113,Z1478,Z1478⟩,⟨Z2390,Z6163,Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z7304,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨Z1788,(R Z5413 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6552,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z7603,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3739,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z964 u84 84),(R Z4865 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2112 106),(R Z5764 u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2886,(R Z6825 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z4002,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,Z4996,Z1282,Z1282⟩,⟨(R u106 Z2272 106),Z6011,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3097 u58 58),Z6998,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4306 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1505,Z5180,Z1505,Z1505⟩,⟨(R Z2476 u40 40),Z6312,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7350,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z709,Z4676,Z709,Z709⟩,⟨Z1832,(R Z5472 u100 100),Z1832,Z1832⟩,⟨(R u20 Z2666 20),Z6607,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3515,(R Z7650 u92 92),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3774,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1023,Z4906,Z1023,Z1023⟩,⟨(R u106 Z2173 106),(R Z5786 u100 100),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u49 Z2932 49),Z6854,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4068,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u122 Z1333 122),Z5043,(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2327,Z6071,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z7070 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z587,Z4364,Z587,Z587⟩,⟨(R u96 Z1539 96),(R Z5335 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2526 113),Z6443,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7430 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),Z4728,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),(R Z5545 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),Z6680,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3577,Z7691,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,Z7763,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4767,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1975 102),Z5580,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2787 102),Z6738,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1093 18),(R Z4950 u86 86),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2214,Z5865,Z2214,Z2214⟩,⟨(R u122 (R u106 Z3007 106) 122),Z6936,(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),(R Z5084 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u102 Z2376 102),Z6135,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u122 Z3214 122),Z7123,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4460,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5393 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6504,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3412,(R Z7572 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 (R u18 Z876 18) 20),Z4820,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R u104 Z2065 104),Z5650,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2850 127),Z6791,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4976,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2251,Z5967,Z2251,Z2251⟩,⟨(R u127 Z3061 127),(R Z6978 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z499,(R (R Z4276 u86 86) u100 100),Z499,Z499⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨(R u63 Z3244 63),Z7326,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z690,(R Z4572 u100 100),Z690,Z690⟩,⟨Z1809,(R Z5417 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6560,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R Z7633 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4881,Z969,Z969⟩,⟨Z2121,(R Z5774 u100 100),Z2121,Z2121⟩,⟨(R u104 Z2897 104),Z6830,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z354,Z4020,Z354,Z354⟩,⟨Z1287,(R Z5013 u100 100),Z1287,Z1287⟩,⟨(R u106 Z2280 106),Z6020,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u122 Z3108 122),Z7007,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4314,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,Z5185,Z1509,Z1509⟩,⟨(R u104 Z2491 104),Z6332,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3269 63),Z7374,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z4692,Z719,Z719⟩,⟨(R Z1843 u40 40),Z5506,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2684,Z6615,Z2684,Z2684⟩,⟨Z3525,(R Z7657 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,⟨Z1038,Z4913,Z1038,Z1038⟩,⟨(R u106 Z2177 106),Z5824,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6876,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4092,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1357,Z5047,Z1357,Z1357⟩,⟨Z2341,Z6084,Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z7097,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z591,Z4400,Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6456 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7439,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4738,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z5549 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7700,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7788,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4789 u86 86) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1998 u40 40),Z5584,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,Z6764,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z4958,Z1129,Z1129⟩,⟨Z2230,Z5870,Z2230,Z2230⟩,⟨(R u122 Z3013 122),Z6943,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R Z481 u42 42),Z4176,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u20 Z1409 20),Z5096,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u102 Z2382 102),Z6147,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u122 Z3220 122),Z7134,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4474 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5405 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6524,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3420,Z7585,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3716,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z917,Z4824,Z917,Z917⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5670 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2860,Z6813,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3974,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4981 u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2261,(R Z5984 u92 92),Z2261,Z2261⟩,⟨Z3071,Z6983,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z504 106),(R Z4292 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1492,(R Z5153 u100 100),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6260,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7334 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4584 u100 100),Z694,Z694⟩,⟨(R Z1815 u100 100),Z5426,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6579,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7640 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z978 20),Z4894,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u106 Z2164 106),(R Z5778 u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2903 88),Z6839,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4040,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1296 18),(R Z5018 u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2293 u100 100),Z6039,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3122 u92 92),Z7031,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z565,Z4340,Z565,Z565⟩,⟨Z1519,(R Z5313 u86 86),Z1519,Z1519⟩,⟨Z2503,(R Z6404 u92 92),Z2503,Z2503⟩,⟨(R u127 Z3292 127),(R Z7411 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z723,Z4704,Z723,Z723⟩,⟨(R Z1892 u38 38),Z5519,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6656,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3540,(R Z7664 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3827,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1063,Z4918,Z1063,Z1063⟩,⟨(R u122 (R u106 Z2182 106) 122),Z5835,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u113 Z2956 113),(R Z6889 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4112,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z5052,Z1381,Z1381⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨Z3191,Z7105,Z3191,Z3191⟩⟩,⟨⟨Z602,Z4412,Z602,Z602⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5350 u86 86),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2534 113),(R Z6464 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,Z7444,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z4745,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5562,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2750,Z6715,Z2750,Z2750⟩,⟨Z3613,Z7723,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,Z7730,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4750,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5573,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2768,Z6722,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R Z4939 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2193,Z5858,Z2193,Z2193⟩,⟨(R u122 Z2998 122),Z6917,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5074 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2358,Z6119,Z2358,Z2358⟩,⟨Z3201,(R Z7112 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z613,Z4420,Z613,Z613⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5374 u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6480 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,Z7465,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7843,(R u65 Z29 65)⟩,⟨(R u79 Z791 79),(R Z4798 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2007 104),(R Z5614 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6777,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3876,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),Z4966,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2240,Z5910,Z2240,Z2240⟩,⟨Z3042,Z6968,Z3042,Z3042⟩⟩,⟨⟨Z486,Z4188,Z486,Z486⟩,⟨Z1469,Z5110,Z1469,Z1469⟩,⟨(R u106 Z2387 106),Z6156,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3233 63),Z7170,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4500,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,(R Z5410 u86 86),Z1785,Z1785⟩,⟨(R u49 Z2596 49),Z6547,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3439,Z7595,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R Z4860 u100 100),Z961,Z961⟩,⟨(R Z2107 u42 42),Z5705,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6821 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1248,Z4990,Z1248,Z1248⟩,⟨(R Z2268 u42 42),Z5999,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3094 u58 58),Z6990,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4300 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),Z5168,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2454,Z6283,Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R Z7340 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨Z1826,(R Z5469 u100 100),Z1826,Z1826⟩,⟨(R u20 Z2660 20),Z6592,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3495,(R Z7647 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4901,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z5783 u100 100),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u49 Z2927 49),Z6851,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z390,(R Z4058 u86 86),Z390,Z390⟩,⟨Z1320,Z5033,Z1320,Z1320⟩,⟨Z2317,Z6063,Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z7057,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,Z4356,Z581,Z581⟩,⟨Z1532,(R (R Z5330 u86 86) u100 100),Z1532,Z1532⟩,⟨(R u49 Z2518 49),Z6436,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7426 u92 92),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4718,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),Z5530,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z7683 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7739,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4763,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5577,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2778 u38 38),Z6729,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1084,(R Z4946 u86 86),Z1084,Z1084⟩,⟨Z2204,Z5862,Z2204,Z2204⟩,⟨(R u122 Z3004 122),Z6930,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1396 20),(R Z5080 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2372 u38 38),Z6128,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u122 Z3209 122),(R Z7116 u92 92),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z617 u92 92),Z4450,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5379 u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6488 u92 92),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3395,(R Z7567 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4814,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5628,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2846 127),Z6784,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3880,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z2248,Z5955,Z2248,Z2248⟩,⟨(R u127 Z3051 127),(R Z6974 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z496,(R Z4266 u86 86),Z496,Z496⟩,⟨Z1479,Z5114,Z1479,Z1479⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6164,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3238 63),Z7305,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z682,Z4512,Z682,Z682⟩,⟨Z1789,(R Z5414 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6555,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z7621,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨(R Z965 u84 84),(R Z4866 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),(R Z5765 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u88 Z2889 88),(R Z6826 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z346 79),Z4004,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,Z4998,Z1283,Z1283⟩,⟨Z2274,Z6012,Z2274,Z2274⟩,⟨(R u122 Z3099 122),Z6999,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4308 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1506,Z5181,Z1506,Z1506⟩,⟨Z2477,Z6316,Z2477,Z2477⟩,⟨(R u63 Z3265 63),Z7351,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z711,Z4680,Z711,Z711⟩,⟨Z1833,Z5486,Z1833,Z1833⟩,⟨(R u20 Z2667 20),Z6608,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3517,(R Z7652 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z159,Z159⟩,⟨Z1025,Z4907,Z1025,Z1025⟩,⟨(R u122 (R u106 Z2174 106) 122),(R Z5787 u100 100),(R u122 (R u106 Z2174 106) 122),(R u122 (R u106 Z2174 106) 122)⟩,⟨(R Z2935 u58 58),Z6870,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4074,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5044,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z7073,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z588,Z4366,Z588,Z588⟩,⟨(R u96 Z1542 96),(R Z5336 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2527 113),(R Z6452 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z7431 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4733,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z5546 u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),Z6683,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z7692,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7764,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4785 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,Z5581,Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6739,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1094 18),(R Z4951 u86 86),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨(R u122 (R u106 Z3008 106) 122),Z6937,(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R u20 Z1403 20),(R Z5085 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6136,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u122 Z3215 122),Z7125,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4464,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5394 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2568 113),Z6512,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3415,(R Z7573 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z877 18) 20),Z4821,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5652,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6806 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4977,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2252,Z5971,Z2252,Z2252⟩,⟨(R u127 Z3062 127),(R Z6979 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4282 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1483,(R Z5149 u100 100),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6255,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3245 63),Z7329,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z691,(R Z4574 u100 100),Z691,Z691⟩,⟨(R Z1812 u100 100),Z5419,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6563,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R Z7637 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z113,Z3758,Z113,Z113⟩,⟨(R u20 (R u18 Z972 18) 20),Z4890,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2125,(R Z5775 u100 100),Z2125,Z2125⟩,⟨(R u88 Z2898 88),Z6834,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z374 u24 24),Z4028,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1288,(R Z5015 u100 100),Z1288,Z1288⟩,⟨(R u106 Z2281 106),Z6023,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u122 Z3109 122),Z7027,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4318,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z5188,Z1510,Z1510⟩,⟨(R u104 Z2495 104),Z6336,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3270 63),Z7389,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z4694,Z720,Z720⟩,⟨(R Z1844 u40 40),(R Z5511 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2694 u100 100),Z6616,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,(R Z7658 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3817,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1046 u17 17),Z4915,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u122 (R u106 Z2178 106) 122),Z5828,(R u122 (R u106 Z2178 106) 122),(R u122 (R u106 Z2178 106) 122)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6878,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4098,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1363,Z5048,Z1363,Z1363⟩,⟨Z2342,Z6087,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z7098,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z593,Z4404,Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5342 u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6459 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7440,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z4739,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5550 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2743 113),Z6703,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7702,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,Z7791,(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4793 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2001 u40 40),Z5585,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R Z6767 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1142,Z4960,Z1142,Z1142⟩,⟨Z2235,Z5871,Z2235,Z2235⟩,⟨Z3018,Z6944,Z3018,Z3018⟩⟩,⟨⟨(R Z482 u42 42),Z4178,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R u102 Z2383 102),Z6148,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u122 Z3221 122),Z7137,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4484,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z5406 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6535,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,Z7586,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z922 20),Z4825,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2083,(R Z5671 u100 100),Z2083,Z2083⟩,⟨Z2870,Z6815,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z315 15),Z3978,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,Z4985,Z1235,Z1235⟩,⟨Z2262,Z5991,Z2262,Z2262⟩,⟨Z3079,Z6986,Z3079,Z3079⟩⟩,⟨⟨Z506,(R Z4294 u86 86),Z506,Z506⟩,⟨Z1493,(R Z5154 u100 100),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6263,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7335 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4586 u100 100),Z695,Z695⟩,⟨Z1817,Z5427,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6583,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7641 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z979 20),Z4897,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u122 (R u106 Z2165 106) 122),(R Z5779 u100 100),(R u122 (R u106 Z2165 106) 122),(R u122 (R u106 Z2165 106) 122)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6843,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4044,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1299 18),(R Z5019 u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨Z3124,Z7032,Z3124,Z3124⟩⟩,⟨⟨Z567,Z4346,Z567,Z567⟩,⟨Z1520,(R (R Z5317 u86 86) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6411,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7417,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z5522 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6659,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3542,(R Z7675 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3828,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1065,Z4919,Z1065,Z1065⟩,⟨(R u106 Z2184 106),Z5853,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2958 113),Z6891,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1382,Z5053,Z1382,Z1382⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨Z3197,(R Z7107 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z604,Z4414,Z604,Z604⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z5351 u86 86),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2535 113),(R Z6471 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,Z7450,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),Z4746,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1955 102),Z5563,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2753,Z6716,Z2753,Z2753⟩,⟨Z3620,Z7724,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z7736,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4752 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5574,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2774 u38 38),Z6726,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3841,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1081 18),(R Z4940 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2197,Z5859,Z2197,Z2197⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z6920 u92 92),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5075 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2364,Z6120,Z2364,Z2364⟩,⟨(R Z3202 u58 58),(R Z7113 u92 92),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z614 u92 92),Z4422,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5376 u86 86) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R Z6483 u92 92),Z2541,Z2541⟩,⟨Z3392,Z7481,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,Z7846,(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4799,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2009 104),(R Z5615 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),(R Z6781 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3877,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1159 88),Z4967,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z5930,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6971 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z488,(R Z4254 u86 86),Z488,Z488⟩,⟨Z1470,Z5111,Z1470,Z1470⟩,⟨(R u102 Z2388 102),Z6159,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3234 63),(R Z7295 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4502,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R Z5411 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7599,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R Z4862 u100 100),Z962,Z962⟩,⟨(R Z2108 u42 42),(R Z5762 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6823 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3996,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1262,(R Z4992 u100 100),Z1262,Z1262⟩,⟨(R u106 Z2269 106),Z6007,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3095 u58 58),Z6992,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4302 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1499 u95 95),Z5178,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2467,Z6287,Z2467,Z2467⟩,⟨(R u127 Z3257 127),(R Z7341 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,Z4646,Z707,Z707⟩,⟨Z1827,(R Z5470 u100 100),Z1827,Z1827⟩,⟨Z2664,Z6595,Z2664,Z2664⟩,⟨Z3496,(R Z7648 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z990 20),Z4903,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u106 Z2171 106),(R Z5784 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2929 49),Z6852,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4060 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u122 Z1321 122),Z5034,(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2318,Z6067,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7065,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,Z4358,Z585,Z585⟩,⟨Z1533,(R Z5332 u86 86),Z1533,Z1533⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6439,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7428 u92 92),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4720,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z5531,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7685 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3645,Z7759,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),Z4764,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5578,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2779 u38 38),(R Z6736 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1085,(R Z4948 u86 86),Z1085,Z1085⟩,⟨Z2211,Z5863,Z2211,Z2211⟩,⟨(R u122 (R u106 Z3005 106) 122),(R Z6934 u92 92),(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R Z5082 u86 86),Z1397,Z1397⟩,⟨(R (R Z2374 u38 38) u42 42),Z6131,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u122 Z3210 122),Z7119,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5380 u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6496,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z7568 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4816 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5643,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2847 127),Z6788,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3881,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1174,Z4974,Z1174,Z1174⟩,⟨Z2249,Z5959,Z2249,Z2249⟩,⟨(R u127 Z3056 127),(R Z6976 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z497,(R Z4268 u86 86),Z497,Z497⟩,⟨Z1480,Z5123,Z1480,Z1480⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6236,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3239 63),(R Z7320 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,(R Z4560 u100 100),Z688,Z688⟩,⟨Z1791,(R Z5415 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6556,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7625,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R Z4867 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2115 106),(R Z5766 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u88 Z2892 88),(R Z6827 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z349,(R Z4010 u100 100),Z349,Z349⟩,⟨Z1285,Z4999,Z1285,Z1285⟩,⟨Z2275,Z6016,Z2275,Z2275⟩,⟨(R u122 Z3100 122),Z7004,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4310 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,Z5182,Z1507,Z1507⟩,⟨(R Z2478 u40 40),Z6320,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z7353,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z714,Z4684,Z714,Z714⟩,⟨Z1834,Z5495,Z1834,Z1834⟩,⟨Z2668,Z6611,Z2668,Z2668⟩,⟨Z3521,(R Z7655 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3810,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1031,Z4908,Z1031,Z1031⟩,⟨(R u106 Z2175 106),(R Z5788 u100 100),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6874,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4082 u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1341,Z5045,Z1341,Z1341⟩,⟨Z2331,Z6080,Z2331,Z2331⟩,⟨(R u127 Z3163 127),Z7076,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z589,Z4374,Z589,Z589⟩,⟨(R Z1551 u86 86),(R Z5337 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2528 113),(R Z6453 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7432 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z736 15),(R Z4735 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1911,(R Z5547 u100 100),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6692,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,Z7694,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7766,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4786 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,Z5582,Z1989,Z1989⟩,⟨(R u102 Z2796 102),Z6744,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1095 18),Z4952,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2223,Z5868,Z2223,Z2223⟩,⟨(R u122 (R u106 Z3010 106) 122),Z6941,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩⟩,⟨⟨Z471,Z4172,Z471,Z471⟩,⟨Z1404,(R Z5086 u86 86),Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z6139,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u122 Z3216 122),Z7128,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z632 15),Z4466,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1735 u38 38),(R Z5395 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6516,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3417,(R Z7575 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3703,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4822,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5668 u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2855,Z6808,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1218 88),Z4978,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2259,Z5979,Z2259,Z2259⟩,⟨(R u127 Z3063 127),(R Z6980 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4284 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1490,(R Z5151 u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6256,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7332 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4576 u100 100),Z692,Z692⟩,⟨(R Z1813 u100 100),(R Z5421 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6571,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7638 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4891,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2135,(R Z5776 u100 100),Z2135,Z2135⟩,⟨(R u88 Z2900 88),Z6836,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4032,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1290 18),(R Z5016 u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2284 106),Z6031,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u122 Z3111 122),Z7028,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1517,Z5190,Z1517,Z1517⟩,⟨(R u104 Z2497 104),Z6340,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3272 63),Z7392,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z721,Z4696,Z721,Z721⟩,⟨Z1871,Z5515,Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6620,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3538,(R Z7661 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1048 u17 17),Z4916,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u122 (R u106 Z2179 106) 122),Z5833,(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨(R u113 Z2953 113),Z6881,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨Z1364,Z5050,Z1364,Z1364⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨Z3175,Z7101,Z3175,Z3175⟩⟩,⟨⟨Z595,Z4406,Z595,Z595⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5348 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2532 113),(R Z6460 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z7441,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z4741 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5560,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2744 113),Z6704,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,Z7709,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,Z7794,(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R Z4795 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),Z5586,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z6768,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R Z1153 u24 24),Z4962,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z5872,Z2236,Z2236⟩,⟨(R u63 Z3024 63),(R Z6959 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4180,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u20 Z1414 20),(R Z5105 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2384,Z6151,Z2384,Z2384⟩,⟨(R u122 Z3222 122),Z7142,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z5407 u86 86),Z1770,Z1770⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6536,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3724,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u20 Z925 20),Z4836,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2096,Z5683,Z2096,Z2096⟩,⟨(R Z2880 u40 40),(R Z6818 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1236,Z4987,Z1236,Z1236⟩,⟨(R Z2263 u42 42),Z5992,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3091,Z6987,Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4296 u86 86),Z512,Z512⟩,⟨(R Z1494 u95 95),(R Z5155 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6271,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7337 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,(R Z4587 u100 100),Z697,Z697⟩,⟨Z1820,Z5428,Z1820,Z1820⟩,⟨Z2645,Z6584,Z2645,Z2645⟩,⟨Z3488,(R Z7643 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z980 20),Z4898,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u106 Z2166 106),(R Z5780 u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6844,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4046,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u18 Z1302 18),(R Z5020 u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2300,Z6051,Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z7034,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z569,Z4348,Z569,Z569⟩,⟨(R u96 Z1527 96),(R Z5319 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2510 49),Z6412,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7423 u92 92),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4710,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z5527,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6660,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3543,(R Z7679 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3829,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1070 u86 86),Z4920,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u122 Z2992 122),Z6892,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4126 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1383,Z5054,Z1383,Z1383⟩,⟨Z2348,Z6107,Z2348,Z2348⟩,⟨(R Z3198 u58 58),(R Z7108 u92 92),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z606,Z4416,Z606,Z606⟩,⟨Z1659,(R (R Z5353 u86 86) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2536 113),(R Z6472 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7451,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),Z4747,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),Z5564,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2757,(R Z6719 u92 92),Z2757,Z2757⟩,⟨Z3632,Z7725,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7737,(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4754,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5575,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2776 u38 38),Z6727,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1082 18),(R (R Z4942 u86 86) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨(R u122 Z3002 122),Z6921,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5076 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6123 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3203 u58 58),(R Z7114 u92 92),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4432 u100 100),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5377 u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6484 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,Z7484,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,Z7849,(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4807,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2029,(R Z5616 u100 100),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6782,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3878,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1161 88),(R Z4969 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2242,Z5934,Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R Z6972 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4258 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1471,Z5112,Z1471,Z1471⟩,⟨(R u102 Z2389 102),Z6160,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),Z7296,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,Z4504,Z669,Z669⟩,⟨Z1787,(R Z5412 u86 86),Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6551,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7602,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z963,(R Z4864 u100 100),Z963,Z963⟩,⟨(R u106 Z2110 106),(R Z5763 u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6824 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z4000,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1264,Z4994,Z1264,Z1264⟩,⟨(R u106 Z2271 106),Z6008,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3096,Z6996,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z543 79),(R Z4304 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1500,Z5179,Z1500,Z1500⟩,⟨(R Z2475 u40 40),(R Z6304 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),Z7349,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,Z4648,Z708,Z708⟩,⟨Z1828,(R Z5471 u100 100),Z1828,Z1828⟩,⟨(R u20 Z2665 20),Z6596,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3510,(R Z7649 u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4905 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R Z5785 u100 100),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u49 Z2930 49),Z6853,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4062,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u122 Z1324 122),Z5042,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2319,Z6068,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7069,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4362,Z586,Z586⟩,⟨(R u96 Z1538 96),(R Z5334 u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2525 113),Z6440,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7429 u92 92),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4726,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),(R Z5543 u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),Z6676,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7760,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4766,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1969 102),Z5579,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2781,Z6737,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1086,(R Z4949 u86 86),Z1086,Z1086⟩,⟨Z2212,Z5864,Z2212,Z2212⟩,⟨(R u122 Z3006 122),Z6935,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4152 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R Z5083 u86 86),Z1398,Z1398⟩,⟨(R u106 Z2375 106),Z6132,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3212,Z7122,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z621 15),Z4458,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R (R Z5381 u86 86) u100 100),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6500,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3399,(R Z7569 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3697,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 (R u18 Z875 18) 20),Z4818,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 Z2064 104),Z5648,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2849 127),Z6790,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3882,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1181 u95 95),Z4975,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2250,Z5960,Z2250,Z2250⟩,⟨(R u127 Z3057 127),(R Z6977 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4274 u86 86) u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1481,(R Z5128 u100 100),Z1481,Z1481⟩,⟨(R u102 Z2394 102),(R Z6248 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),Z7321,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,(R Z4568 u100 100),Z689,Z689⟩,⟨Z1808,(R Z5416 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6559,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7630,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z967 u84 84),Z4879,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2116 106),(R Z5767 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6829,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z353,(R Z4012 u100 100),Z353,Z353⟩,⟨Z1286,Z5000,Z1286,Z1286⟩,⟨Z2278,Z6019,Z2278,Z2278⟩,⟨Z3105,Z7006,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z551 79),(R Z4312 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨(R Z2479 u40 40),Z6328,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),Z7359,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z718,Z4688,Z718,Z718⟩,⟨Z1838,Z5504,Z1838,Z1838⟩,⟨Z2678,Z6612,Z2678,Z2678⟩,⟨Z3524,(R Z7656 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3813,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1032,(R Z4911 u100 100),Z1032,Z1032⟩,⟨(R u122 (R u106 Z2176 106) 122),Z5823,(R u122 (R u106 Z2176 106) 122),(R u122 (R u106 Z2176 106) 122)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6875,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4084 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1343,Z5046,Z1343,Z1343⟩,⟨Z2339,Z6083,Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z7095 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z590,(R Z4384 u100 100),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5338 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6455 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z7434,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4737,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,(R Z5548 u100 100),Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7695,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,Z7787,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R Z4787 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1990,Z5583,Z1990,Z1990⟩,⟨(R Z2801 u86 86),Z6745,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1096,(R Z4956 u100 100),Z1096,Z1096⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R u122 (R u106 Z3011 106) 122),Z6942,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩⟩,⟨⟨Z480,Z4174,Z480,Z480⟩,⟨(R u20 Z1408 20),(R Z5087 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u106 Z2381 106),Z6140,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3218,Z7131,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z634 15),Z4468,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u42 42),(R Z5404 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2570 113),Z6520,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z7576 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4823,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5669 u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2859,Z6809,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3915,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4979,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2260,(R Z5983 u92 92),Z2260,Z2260⟩,⟨Z3068,Z6982,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z503 106),(R Z4290 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1491,(R Z5152 u100 100),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6259,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7333 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,(R Z4580 u100 100),Z693,Z693⟩,⟨(R Z1814 u100 100),Z5423,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z7639 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4892,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u106 Z2163 106),(R Z5777 u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6837,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4036,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1293 18),(R Z5017 u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2287,Z6032,Z2287,Z2287⟩,⟨Z3114,Z7029,Z3114,Z3114⟩⟩,⟨⟨Z562,(R Z4330 u100 100),Z562,Z562⟩,⟨Z1518,Z5192,Z1518,Z1518⟩,⟨(R u104 Z2498 104),Z6344,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3291 127),Z7395,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z722,Z4700,Z722,Z722⟩,⟨Z1886,Z5517,Z1886,Z1886⟩,⟨(R (R Z2696 u84 84) u100 100),Z6623,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3539,(R Z7662 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3826,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u17 17),Z4917,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u122 (R u106 Z2181 106) 122),Z5834,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨(R u113 Z2955 113),Z6888,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5051,Z1366,Z1366⟩,⟨Z2344,Z6091,Z2344,Z2344⟩,⟨Z3177,Z7104,Z3177,Z3177⟩⟩,⟨⟨Z600,Z4408,Z600,Z600⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5349 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2533 113),(R Z6463 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3345,Z7442,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z744 79),Z4743,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5561,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2745 113),Z6713,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,Z7720,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,Z7813,(R u65 Z27 65)⟩,⟨(R u79 Z789 79),(R Z4796 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2004 104),(R Z5611 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z6774,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨(R Z1154 u24 24),Z4963,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z5882,Z2237,Z2237⟩,⟨(R u63 Z3025 63),Z6961,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4184,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1447,Z5107,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6152,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3227,Z7146,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z648 79),Z4494,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1774,(R Z5408 u86 86),Z1774,Z1774⟩,⟨Z2594,Z6539,Z2594,Z2594⟩,⟨Z3436,Z7591,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z926 20),(R Z4839 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2104 u42 42),Z5694,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2881 u24 24),(R Z6819 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3986 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1242,Z4988,Z1242,Z1242⟩,⟨(R Z2264 u42 42),Z5995,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3092 u58 58),Z6988,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4298 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R Z5156 u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6275,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7338 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4588 u100 100),Z702,Z702⟩,⟨Z1821,Z5429,Z1821,Z1821⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3491,(R Z7644 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4899,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R Z5781 u100 100),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨Z2912,Z6845,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),Z4048,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1305 18),Z5030,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2304,(R Z6055 u92 92),Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z7055,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4350,Z579,Z579⟩,⟨(R u96 Z1529 96),(R Z5327 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2511 49),Z6420,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),(R Z7424 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4712,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z5528,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,Z6663,Z2700,Z2700⟩,⟨Z3563,(R Z7680 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R Z1071 u86 86),(R Z4937 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2191,Z5856,Z2191,Z2191⟩,⟨(R u122 (R u106 Z2994 106) 122),Z6895,(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4128 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,Z5056,Z1387,Z1387⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨(R Z3199 u58 58),(R Z7109 u92 92),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z609,Z4418,Z609,Z609⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6475 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,Z7458,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z750 79),Z4748,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),Z5565,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2764,Z6720,Z2764,Z2764⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31439 ok31439)
