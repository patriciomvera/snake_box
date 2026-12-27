import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 7231952432688632627242) (lf 90117)) (node (lf 1368103) (lf 963875879145439256) (lf 1368103) (lf 1368103)) (node (lf 14832771269) (lf 1135023662652325972) (lf 14832771269) (lf 14832771269)) (node (lf 16040943823) (lf 666607512983797768) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 864780748316999696) (lf 134156257230956) (lf 5033517067)) (node (lf 129754989961386) (lf 9298140883638609985564) (lf 129754989961386) (lf 129754989961386)) (node (lf 1744981) (lf 122609103093772) (lf 1744981) (lf 1744981)) (node (lf 17248985273) (lf 7748542312855034740744) (lf 17248985273) (lf 17248985273))) (node (node (lf 15944596496389) (lf 1335408) (lf 972891882009526342) (lf 15944596496389)) (node (lf 12953526441) (lf 819749697698054188) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139035) (lf 122610311200804) (lf 138003542139035) (lf 138003542139035)) (node (lf 974959) (lf 118761349333004) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 9664462864) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 119860592590926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 1098983324787834936) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 1769508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3514795) (lf 111063023042616) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1135024762163740696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 747672311309844488) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679219) (lf 7305577260705321746440) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 10940022812) (lf 972886383511781432) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 1004396185324437524) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 14495809548) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 105564055928896) (lf 1098999269853921372) (lf 1677910023)) (node (lf 138001260109979) (lf 94565516967980) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 122610043404330) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 107762072190996) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 1134986279256981520) (lf 778267) (lf 778267)) (node (lf 6778691653) (lf 16912449632) (lf 6778691653) (lf 6778691653)) (node (lf 16443547845) (lf 1099000917779185732) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 1098986069003108388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 108864805060676) (lf 13221666949)) (node (lf 58827026571307) (lf 783712103512260636) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965263) (lf 1004413776705437704) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955417684) (lf 8707610875103090622472) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 44531361882121) (lf 864785697394393132) (lf 990910677626093624) (lf 44531361882121)) (node (lf 1499191) (lf 7600923341861002149928) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 945837291984273428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658419772) (lf 13153894412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330320810210796666888) (lf 119857707090010) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311901) (lf 864786792409727022) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 1769663) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 7674692292762348781588) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 783720896249823256) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 102262098362426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 118760813355082) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 1062964968028782628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 129755928952906) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 7600923335263932383260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 81370235961356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023655) (lf 129751499767816) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 12885426211) (lf 8117504244514963456060) (lf 5570207763)) (node (lf 135801968418983) (lf 95669054717996) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 122607894986788) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527037) (lf 990893079265738764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 756683908678221840) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429847708) (lf 113262180548666) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876645) (lf 936846585403932722) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 936839987327189028) (lf 3293461) (lf 3293461))) (node (node (lf 12953329821) (lf 12885426200) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 1135012667536048192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 118761349439570) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 129753513033766) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 972891880130478122) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1135012667535654936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472298791108) (lf 1135024762163822678) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040714415) (lf 801715503818178568) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 89619862257680) (lf 7305757431078695960632) (lf 13624500363)) (node (lf 1433647) (lf 6420241649148895789096) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 115455096930316) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105561) (lf 8117513223126915891208) (lf 2105561) (lf 2105561))) (node (node (lf 10182981046450943836164) (lf 16913031292) (lf 972891882277961802) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 7600923344060025405484) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 12819152934) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 120960775323660) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 837748703044780048) (lf 121508719763613) (lf 121508719763613)) (node (lf 9445602264933595545760) (lf 117661971955796) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 990895278490615868) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 909824986230177828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3260771) (lf 120958627840056) (lf 872488965)) (node (lf 22542605918217) (lf 138546787385368) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858267791) (lf 860285394489851912) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 972858892499451912) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 927831143905607708) (lf 7674755362948341383224) (lf 5301723143)) (node (lf 11289920815357227327522) (lf 116559507521576) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 117112149942421) (lf 860288693830090772) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 11140382732) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 113260637323342) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 105564793733166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 12819300408) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 115458653700116) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 954848888546885656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14295801989) (lf 9298023804341949300790) (lf 14295801989) (lf 14295801989)) (node (lf 1892551) (lf 1004418178912763974) (lf 1892551) (lf 1892551)) (node (lf 3309875) (lf 936859778536783908) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3391859) (lf 14497120324) (lf 4765048839)) (node (lf 102816082665643) (lf 105563585773596) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 945860934235734024) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 7748398197666958622728) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512728584) (lf 11677319203) (lf 9003002001051137835064) (lf 10035389081661512728584)) (node (lf 65424767508519) (lf 9298023796645367906344) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 122610043224084) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 14093533196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345582600) (lf 702640708586242064) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139101174472891) (lf 963865984212058158) (lf 139101174472891) (lf 139101174472891)) (node (lf 794719) (lf 14764728412) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 8117450179329202356244) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 954857684640038936) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 927847082797678656) (lf 4765294601) (lf 4765294601)) (node (lf 15906726091) (lf 1062960569982378058) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 134154915053604) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2751668233) (lf 3359103) (lf 120960238452816) (lf 2751668233)) (node (lf 24741897609229) (lf 7822347314543632957468) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211795902611) (lf 93464864047116) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 7674647250169005228040) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 13826023502) (lf 1098997068951617596) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 783720899605282860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 108864469516324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 118759872757772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15944730714125) (lf 7822194185559232315408) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 12483035194) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 11408850980) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 14630469656) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 9298122896727891165262) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 1062972121699680338) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342667) (lf 8707691956389057855526) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 107764085456946) (lf 1597573)) (node (lf 127005338443943) (lf 113256140750872) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682628) (lf 14497079391) (lf 129757137682628) (lf 129757137682628)) (node (lf 1657386792662171728) (lf 909801896485683208) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 24740957921293) (lf 1335320) (lf 7674728341350577111096) (lf 24740957921293)) (node (lf 96218744414351) (lf 7600833269868454576168) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 120952655151116) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153056760913395896) (lf 9932275724) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 85771907383428) (lf 107214598307894) (lf 972892982192259152) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 864785693971841068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 1098999263142838284) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853224602) (lf 927820694518611984) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 138552693194836) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004413780731969604) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 936849882931986468) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 108864268189756) (lf 1409392645)) (node (lf 1333096278779019272) (lf 7822176177757792567324) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131405532684431) (lf 1004403881100640264) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 882780298319003656) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 13087604776) (lf 7748569360841078079544) (lf 11745239183)) (node (lf 133603213631667) (lf 11275206696) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510599237781) (lf 1004410478975811604) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727732019293) (lf 11408850956) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 116554675683395) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 11677728814) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853205) (lf 14966882372) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 134150351650836) (lf 2105597) (lf 2105597))) (node (node (lf 1564833) (lf 1134992876326060056) (lf 1564833) (lf 1564833)) (node (lf 6912925767) (lf 963870383332311094) (lf 6912925767) (lf 6912925767)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1062960569982205988) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 114362497499206) (lf 13355786375)) (node (lf 129205167038635) (lf 119857237147676) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 118756383383560) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443547861) (lf 103363220307976) (lf 16443547861) (lf 16443547861))) (node (node (lf 87970662170760) (lf 878301994572759086) (lf 8707746011679214305340) (lf 87970662170760)) (node (lf 93694038668630720082395158) (lf 954855487496159272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248573974) (lf 1098983322371915796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067049149) (lf 16375513100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 79171279847440) (lf 6107389979) (lf 6107389979)) (node (lf 106115557073053) (lf 105565330604086) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827035) (lf 15839518828) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 8117504222524730900500) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 1135001672419213336) (lf 6509830173) (lf 6509830173)) (node (lf 180324605132808) (lf 954868680561950784) (lf 180324605132808) (lf 180324605132808)) (node (lf 16846250187) (lf 1004418179583852624) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 93469628776486) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 120960372670546) (lf 79174032212100)) (node (lf 59926403964941) (lf 8043735265026314502172) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 1826828) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023669) (lf 8117396129536604045320) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 14362894422) (lf 972892981386952772) (lf 12013756563)) (node (lf 35737953558569) (lf 113261241024556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 122609103093796) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 990900775847247884) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237020685) (lf 783705507516235792) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 116561118134336) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1004411580903374904) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 11945787428) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 927841584031383576) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 1135020364117311566) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676909) (lf 120960775348316) (lf 15906676909) (lf 15906676909)) (node (lf 3490127) (lf 103365502009386) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 129754318340146) (lf 1597575)) (node (lf 127005875364007) (lf 116555749425176) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 666607518017028104) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 1098953083653816328) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605194) (lf 10939531288) (lf 8707746009480191049784) (lf 9887652997286160605194)) (node (lf 855780147877691534) (lf 9297933724652820332584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237843) (lf 105013292859412) (lf 121510599237843) (lf 121510599237843)) (node (lf 8255135803) (lf 294924) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 102265520914490) (lf 9003002014245277368400) (lf 954848892909928580)) (node (lf 103916399583387) (lf 954857686519414828) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 11409285162) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 93468420816916) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 981863890047156240) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 14630518874) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 118760409915460) (lf 2007269) (lf 2007269)) (node (lf 3309867) (lf 936852081955274788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 14497054780) (lf 4630683653)) (node (lf 12416524425) (lf 94568469331996) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125265038) (lf 891787499385962504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 91268592222216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 13087637548) (lf 9002947957855609290808) (lf 11745222791)) (node (lf 1089973376620322978) (lf 819747497601056808) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206597) (lf 909808494965243924) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366077) (lf 118758664650764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759301641) (lf 117660831187030) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723570860077) (lf 837765194645454894) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853149) (lf 13960208464) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 7748461254658811691028) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 927833887449874456) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876137) (lf 936859779543466058) (lf 1876137) (lf 1876137)) (node (lf 3506491) (lf 990906273405468708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 134153707094086) (lf 13355901063)) (node (lf 129205167022219) (lf 7084387479601361141788) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618231379) (lf 1062924286098661384) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798679) (lf 114358336749576) (lf 7986798679) (lf 7986798679))) (node (node (lf 936836693155233928) (lf 12214362166) (lf 9002902924058358759484) (lf 936836693155233928)) (node (lf 101717107957911) (lf 9298140890235679752232) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 778276) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 891813885987192844) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 702640714223419408) (lf 14698127515) (lf 14698127515)) (node (lf 864795044787617948) (lf 12214599734) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12986944728738600452128) (lf 1004403883919212594) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490065) (lf 990910675210174484) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 963865983540641816) (lf 4362346513) (lf 4362346513)) (node (lf 58829979607051) (lf 981890278326222912) (lf 58829979607051) (lf 58829979607051)) (node (lf 1941613) (lf 990906273606893648) (lf 1941613) (lf 1941613)) (node (lf 3375433) (lf 108862791794726) (lf 3375433) (lf 3375433)))) (node (node (node (lf 92368641532036) (lf 10939924496) (lf 15839461484) (lf 92368641532036)) (node (lf 59927477723149) (lf 963856088607408156) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043744303020015894674) (lf 107758515421196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023609) (lf 8707709954294892953608) (lf 2023609) (lf 2023609))) (node (node (lf 1220629) (lf 1335392) (lf 1062968272469459012) (lf 1220629)) (node (lf 1405158271937216536) (lf 11543511084) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 121510733439179) (lf 122609640030244) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 118761215098892) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 113259361976336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 12885819456) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 1004418177973239864) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 13288128548) (lf 3359007) (lf 3359007))) (node (node (lf 10773096719422698307588) (lf 1135007169977434136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906513099) (lf 981901274516242516) (lf 15906513099) (lf 15906513099)) (node (lf 7584211023) (lf 134154915668084) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 114360618450986) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 972878685990748202) (lf 155653)) (node (lf 30239724216359) (lf 981890277923356696) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906513093) (lf 981902372954128470) (lf 15906513093) (lf 15906513093)) (node (lf 16040943791) (lf 74769206706184) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 7231952437086679138354) (lf 11476787339)) (node (lf 15839109290) (lf 85769423945756) (lf 15839109290) (lf 15839109290)) (node (lf 51132995625029) (lf 114355585286156) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007257) (lf 8117477194329896861704) (lf 2007257) (lf 2007257))) (node (node (lf 46731190542357) (lf 917571) (lf 8117504250012521594950) (lf 46731190542357)) (node (lf 105565532897448) (lf 7084387488397454164012) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003407855819) (lf 129749620613156) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 990907372917112844) (lf 909407) (lf 909407))) (node (node (lf 121508719730843) (lf 9664593936) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557171361) (lf 13825212494) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 1099000916973879352) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 14764703780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3539297) (lf 114361557975096) (lf 1597587)) (node (lf 8486322024707295297670) (lf 119853210615832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 1004396184519131144) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 7453151213295266594824) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 10469531676) (lf 8117459206319666413624) (lf 1140973575)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 12819005460) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 120952453365772) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 1135001672419639340) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 1062972119015325738) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 108861583835156) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 774704900767711256) (lf 188431) (lf 188431)) (node (lf 5704818693) (lf 16912449648) (lf 5704818693) (lf 5704818693)) (node (lf 6912794663) (lf 909835982755938374) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 936857579513495588) (lf 3522863) (lf 3522863)))) (node (node (node (lf 107762072748165) (lf 3482023) (lf 111063828348996) (lf 107762072748165)) (node (lf 32438613270539) (lf 783712104586002460) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436465169) (lf 936853734980976648) (lf 5436465169) (lf 5436465169)) (node (lf 1675403390463279188) (lf 93467615510536) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 82209907356971112272592904) (lf 927836092177694764) (lf 1062968271664152632) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 7822284270745919422504) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1004418175557320724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672658288700) (lf 13288128524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598996) (lf 10939662432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570745373) (lf 864786793483468846) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 1769567) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 972880883537641492) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 11543085080) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 1135009369001033786) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 118760812568650) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 1098993765584617508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 134153975529546) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 864776896805077020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 122605478772748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023639) (lf 134149546344456) (lf 2023639) (lf 2023639))) (node (node (lf 5570453523) (lf 12886237248) (lf 9002947960054632546364) (lf 5570453523)) (node (lf 135801968320663) (lf 6715398563727063498796) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 107764957872164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664395965) (lf 1062950674377408524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373275) (lf 756683909751963664) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898615964) (lf 116560715481146) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942181) (lf 945860937054306354) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 118758396182564) (lf 3326229) (lf 3326229))) (node (node (lf 12953329809) (lf 13825064984) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 954876377143345230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 122610043732050) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244363) (lf 7231952430489609371686) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 8707800044979138199594) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 954876376337989656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960239354052) (lf 119854284406874) (lf 120960239354052) (lf 120960239354052)) (node (lf 1076488969238724782) (lf 828737101985054728) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 909820593553129611) (lf 1134996725959720976) (lf 972880885953560632) (lf 909820593553129611)) (node (lf 61026049810471) (lf 94569274638376) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 122609640030220) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105529) (lf 990910674404868104) (lf 2105529) (lf 2105529))) (node (node (lf 10182981046451145187332) (lf 927841589735833654) (lf 8117504252211544850506) (lf 10182981046451145187332)) (node (lf 67623924949035) (lf 7822284272944942678060) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 14966636582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 129756868476940) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 864770299735310352) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151776) (lf 119860995244116) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 1062952873400983612) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 118759201587236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 129754720993336) (lf 1409359877)) (node (lf 31338833174537) (lf 6346436651858344083484) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967695) (lf 801715506838388744) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 8117233999950018412552) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 89620667432988) (lf 972888582535069752) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 117659019165736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 1004403881905946644) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 945847186716147724) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1135020366734786638) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 113261375242286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 12819333180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657969249) (lf 14496727060) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 981870486713761816) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 927841586313281590) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892519) (lf 118760544919622) (lf 1892519) (lf 1892519)) (node (lf 3326259) (lf 945866977925742628) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 120959433146436) (lf 9597689991)) (node (lf 96218878664843) (lf 113260167282716) (lf 96218878664843) (lf 96218878664843)) (node (lf 7584096337) (lf 945830694914506760) (lf 7584096337) (lf 7584096337)) (node (lf 16443662549) (lf 8117333079141820743688) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389081661512712200) (lf 11678277678) (lf 9003074058645175894072) (lf 10035389081661512712200)) (node (lf 65424767508503) (lf 927833888658145320) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 990873288258060308) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 1769484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 774698303697911824) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 981880382721572910) (lf 103916399599773) (lf 103916399599773)) (node (lf 778331) (lf 14967079004) (lf 778331) (lf 778331)) (node (lf 3260685) (lf 9002893894868871446548) (lf 3260685) (lf 3260685))) (node (node (lf 2214830105) (lf 963864884028997656) (lf 2214830105) (lf 2214830105)) (node (lf 5436399625) (lf 927847083871420480) (lf 5436399625) (lf 5436399625)) (node (lf 15906726059) (lf 1062972121162809418) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 1062970465587003428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 129756331606096) (lf 92918464454791)) (node (lf 59926403964965) (lf 8043708243428550230044) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361361107) (lf 122606955347980) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 6936804508817045258248) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 14227767363) (lf 7453376426261984362564) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 108858027065380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 118760409694220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069845) (lf 774698307187736592) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 12483166266) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 882810542673657912) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 882798990016725028) (lf 3522841) (lf 3522841))) (node (node (lf 319523) (lf 786456) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 981897974907617358) (lf 15772377291) (lf 15772377291)) (node (lf 15906726061) (lf 1098993770618060882) (lf 15906726061) (lf 15906726061)) (node (lf 3359055) (lf 8117504232420335550502) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 114361155321906) (lf 1138823)) (node (lf 100616656707719) (lf 113257214492696) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137731780) (lf 105012487356424) (lf 129757137731780) (lf 129757137731780)) (node (lf 13577380161132323242064) (lf 936823494652559368) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 80999653353768227677749252) (lf 548888) (lf 7748515317645549535288) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 7822194198753371848744) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 129749620613132) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 828743699054886924) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 100066497790006) (lf 8117513262709334491216) (lf 954848892909928580)) (node (lf 103916399648939) (lf 927836087681400876) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 122610043371558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 9932406804) (lf 2056431) (lf 2056431))) (node (node (lf 990895282651873428) (lf 927820695592353808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 14362083414) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 936856481008582724) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 118759604289572) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 111063291478076) (lf 2483134469)) (node (lf 101716168335497) (lf 8043537106642709839900) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297862) (lf 882810539452432392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 118756382900232) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 11543085091) (lf 972891881070002232) (lf 13892722831)) (node (lf 133602945163411) (lf 138549740404776) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771141) (lf 891817739512496148) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926889558109) (lf 828755793682972684) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 963870385950048390) (lf 116561319559252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 11677859886) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 13289119814) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050817) (lf 6936804515414115024916) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826977) (lf 774711497837576216) (lf 1826977) (lf 1826977)) (node (lf 5839052807) (lf 981884780768084022) (lf 5839052807) (lf 5839052807)) (node (lf 16577781927) (lf 1062958370959122502) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1098989367538040868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 14497136710) (lf 11208351879)) (node (lf 129204227498123) (lf 10469769244) (lf 129204227498123) (lf 129204227498123)) (node (lf 14027448465) (lf 990896930509520904) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 107761266884616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936836693155233928) (lf 878304193596047406) (lf 9002893916859104002108) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 9298113868637915480104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1099000914557960212) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719085) (lf 1098976173398310924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 85771570872336) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472877) (lf 113261912113206) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827031) (lf 16376127604) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 972892978165727252) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 180325276237832) (lf 954868681635692608) (lf 180325276237832) (lf 180325276237832)) (node (lf 16846250155) (lf 118761216008272) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 97867675353126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 756683911430455428) (lf 1335363) (lf 129756465823826) (lf 756683911430455428)) (node (lf 33538124849165) (lf 954848889352650780) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 105015708942348) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896665) (lf 8707691939896383438856) (lf 16577896665) (lf 16577896665))) (node (node (lf 14161240211) (lf 14631067738) (lf 8117513256112264724548) (lf 14161240211)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 114355585286180) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 1098987168514752524) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 100065222246416) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 909832140437930040) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 12348489764) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 954863182198259736) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 963886874932985940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484269) (lf 129756869156972) (lf 16980484269) (lf 16980484269)) (node (lf 3162451) (lf 107763548586026) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 103366441533496) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1135023662652096536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 1004384089891045384) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913395) (lf 666607514057605128) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997285959254020) (lf 10939662360) (lf 9002893914660080746552) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 95668786282536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 81370236092436) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980599027) (lf 107756703219724) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558702747780) (lf 102265521045562) (lf 990910679370924114) (lf 116558702747780)) (node (lf 138001394393259) (lf 963864884700430380) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 860288695306485802) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 6789167512429386874900) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 981863891120898064) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 14630649946) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 122610043617348) (lf 1876165) (lf 1876165)) (node (lf 3457325) (lf 990895278289027108) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 120958896275516) (lf 4630814725)) (node (lf 101166412513416) (lf 774704904257503260) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 7231871349203642138632) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 819749701120606252) (lf 972892980581646392) (lf 13892706439)) (node (lf 1089971177395601554) (lf 9297978760649094119464) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 1004413777510744084) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329235005) (lf 11945787404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338296188949) (lf 117660831318102) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570860061) (lf 837765195719196718) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 13959422032) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 972878684514353172) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 954855485616750616) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 954865382027067450) (lf 118211393151111) (lf 118211393151111)) (node (lf 15436906664) (lf 1004417079669555274) (lf 15436906664) (lf 15436906664)) (node (lf 3522875) (lf 1062963868517138468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 114362765934666) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 837755299040804892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222141603906) (lf 1062972116733624328) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798647) (lf 115457848393736) (lf 7986798647) (lf 7986798647))) (node (node (lf 114359947894920) (lf 13087719478) (lf 972888582803505212) (lf 114359947894920)) (node (lf 101717107859607) (lf 92366493712424) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1826852) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653501) (lf 936849882931986444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 6346436645261274316816) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730668) (lf 12214730806) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 12987084341976450695200) (lf 882803389875388466) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 1098997066267262996) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 95663954444312) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 981890279399964736) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 1062963868517261392) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424585) (lf 114360350015526) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138699) (lf 13087408144) (lf 16376332404) (lf 1138699)) (node (lf 11068532865973856059404) (lf 9298122869240100470812) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929188018558074372242) (lf 122608700391436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577667257) (lf 9002857859474782650376) (lf 16577667257) (lf 16577667257))) (node (node (lf 15944596496403) (lf 786499) (lf 1098997069488488516) (lf 15944596496403)) (node (lf 106115288719529) (lf 11543642156) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003542139091) (lf 14497079332) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 990906273405468684) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 116557896908816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 138551351017536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 118760075100216) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 13556596772) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 927843783054671896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832722117) (lf 9298140914424935563348) (lf 14832722117) (lf 14832722117)) (node (lf 7584210991) (lf 134155385634932) (lf 7584210991) (lf 7584210991)) (node (lf 3424597) (lf 14496907306) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 9002839863767970807850) (lf 155659)) (node (lf 56628003282983) (lf 105559559241752) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906611409) (lf 9298140915524447191126) (lf 15906611409) (lf 15906611409)) (node (lf 16040911055) (lf 747672307484426248) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 990910677223440434) (lf 11476885643)) (node (lf 129754989961386) (lf 1134992876326617116) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045651) (lf 122609505796108) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007225) (lf 972891877848776712) (lf 2007225) (lf 2007225))) (node (node (lf 10182981046451145187346) (lf 1597552) (lf 990910678565617734) (lf 10182981046451145187346)) (node (lf 1531963) (lf 837764095133827116) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 129757338239012) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 1062964968028782604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638229) (lf 138548129792016) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 13825343566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 882808887433527356) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 15838576676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 115461069619256) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135026961187029016) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 12818907144) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395719213236274) (lf 7674512142180183867400) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3154255887) (lf 13087506460) (lf 8707755016679445807160) (lf 3154255887)) (node (lf 32439284424723) (lf 105564391079976) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330785941) (lf 9932890132) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 129749620129804) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 981897979403911246) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 100067235512366) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 1099000916034355242) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 111060607123476) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 10469212184) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 7822284278442500816950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958119) (lf 936857580520210502) (lf 1958119) (lf 1958119)) (node (lf 3162419) (lf 118760543928356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3506545) (lf 114362363281476) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 936823495659749384) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798484) (lf 6567806576947399835656) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389073414974177288) (lf 94568939520044) (lf 1098997068683182136) (lf 10035389073414974177288)) (node (lf 65424767508531) (lf 864783493874843688) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 118760074805268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672121417788) (lf 13556596748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428896601853558792) (lf 138549404860512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557187757) (lf 927837187193028654) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135028616763703452) (lf 1827032) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3350935) (lf 7748515297854340235284) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 864785690750451736) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 1135009369001164858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 122610043666506) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 120960775323684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1677860873) (lf 3506557) (lf 115462680232016) (lf 1677860873)) (node (lf 1417261) (lf 864776897878818844) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 6375637004) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023607) (lf 7231925392399170682888) (lf 2023607) (lf 2023607))) (node (node (lf 10134659219) (lf 12885450816) (lf 972892980850081852) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7084333445201925619756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 107758515421220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104127525053) (lf 1098979471933243404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8043618171440365453450) (lf 94567664025616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 117660227125306) (lf 532543) (lf 532543)) (node (lf 827459) (lf 118760075051058) (lf 827459) (lf 827459)) (node (lf 3408153) (lf 990883183660941348) (lf 3408153) (lf 3408153))) (node (node (lf 105563922071696) (lf 14227767320) (lf 105563922071696) (lf 105563922071696)) (node (lf 14698537163) (lf 954876378217087054) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845590572) (lf 990907373118521426) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260747) (lf 7674674288259443916838) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1062968270724628522) (lf 1204357)) (node (lf 100617059377319) (lf 963883575726948376) (lf 100617059377319) (lf 100617059377319)) (node (lf 129756332376260) (lf 1135026961187078234) (lf 129756332376260) (lf 129756332376260)) (node (lf 13577380161132323242064) (lf 882780298318807048) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559947) (lf 94568939094040) (lf 8117414170323392626744) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 6715389554328785485864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 14496030732) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248755897) (lf 1062968268442927112) (lf 17248755897) (lf 17248755897))) (node (node (lf 117108525670547) (lf 927848737836482614) (lf 972892981789605962) (lf 117108525670547)) (node (lf 94902964506261946789871642) (lf 7896071249239915102252) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8191345281055680184474) (lf 1004411579695415334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 134154915053580) (lf 2105567) (lf 2105567))) (node (node (lf 846764701413228692) (lf 864770300809052176) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231119008) (lf 14227865684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 1004411581708681284) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 846777889042399268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 134152767569976) (lf 2483101701)) (node (lf 31338833158153) (lf 92369446043676) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 9127100424) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 89620667564060) (lf 8117477220718175928376) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 119858042454056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510599237829) (lf 846758100181942292) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298289549712696230074) (lf 990883183660941324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 116554675683363) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 116559910174766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 13154902084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657969217) (lf 120956211920916) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 85768349646872) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 954863183003811894) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 118760544133190) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 118760812396580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3228021) (lf 129755526299716) (lf 10134560903)) (node (lf 129204361732267) (lf 116558702215196) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223377) (lf 1004418174752014344) (lf 6510223377) (lf 6510223377)) (node (lf 16980549861) (lf 97865662087176) (lf 16980549861) (lf 16980549861))) (node (node (lf 114908697059465) (lf 11677491246) (lf 972885284268572732) (lf 114908697059465)) (node (lf 30239992635415) (lf 927833889731887144) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1062930883168428052) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067180253) (lf 14764703756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 9663873040) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021037) (lf 95665028595758) (lf 139100906021037) (lf 139100906021037)) (node (lf 778327) (lf 15839256684) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 972886381095862292) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 94564442800152) (lf 2214830097) (lf 2214830097)) (node (lf 5436383241) (lf 9298086860234290741312) (lf 5436383241) (lf 5436383241)) (node (lf 16040943819) (lf 1099000918181838922) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 1098999263142838308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 134154378182736) (lf 92918464454789)) (node (lf 33538124898317) (lf 927827291588378652) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410819158163) (lf 1564684) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 7674674271766769500168) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 14362632278) (lf 972886384317087812) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 102266124582956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 122608834625572) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 945864778902454284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537051025421) (lf 95667175669776) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581247) (lf 138550948364346) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1004410481391730744) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 936842186350477348) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 917528) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 9298140911126400680014) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1099000918718709842) (lf 16980484325) (lf 16980484325)) (node (lf 3440975) (lf 8707854085975643488294) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 115460666966066) (lf 1204359)) (node (lf 127005875314855) (lf 1135020364117164056) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 122604673400840) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723024) (lf 945830694041518088) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9887580933094851559428) (lf 1597464) (lf 972885284000137272) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 7895981175048344272936) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 129757338238988) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 936830091722391564) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558702747794) (lf 107214598438966) (lf 990910679236706384) (lf 116558702747794)) (node (lf 103916399648923) (lf 927836088755142700) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 1099000915765919782) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 936830091722522644) (lf 2056415) (lf 2056415))) (node (node (lf 990895282853224596) (lf 954842292282884112) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 680003) (lf 14362214486) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 945863680263340100) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 990893079265738788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 114361826410556) (lf 4630618117)) (node (lf 12416524455) (lf 756690505747988508) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 1004410478170505224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1062924286098178056) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 11544059948) (lf 8117504242315940200504) (lf 11745222795)) (node (lf 133603213598867) (lf 7600878305864728363048) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311307415701) (lf 891794096455729172) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926889492573) (lf 882798990016725004) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13745439023113) (lf 981902379597906006) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 138550143057966) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 13557555274) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105537) (lf 7231952420594004721684) (lf 2105537) (lf 2105537))) (node (node (lf 1269911) (lf 11274616856) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 864793389479493690) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 1098987173548294214) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 945870276460675108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 120959567364166) (lf 13355835527)) (node (lf 102816082649227) (lf 10469900316) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027440272) (lf 990866691188293640) (lf 14027440272) (lf 14027440272)) (node (lf 1135041812513980628) (lf 108860778528776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114358941237384) (lf 12214255651) (lf 972886383780216892) (lf 114358941237384)) (node (lf 93696104730988573316399126) (lf 963862685677174824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415315) (lf 122606955348004) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224719069) (lf 846777889042399244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 7084252365015470014480) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472861) (lf 116560447045686) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 16375513183) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 8117513229723985657876) (lf 3440913) (lf 3440913))) (node (node (lf 4362346521) (lf 864786790262095896) (lf 4362346521) (lf 4362346521)) (node (lf 180325276221448) (lf 963875879816708160) (lf 180325276221448) (lf 180325276221448)) (node (lf 15772246187) (lf 118761215221840) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 101166210285606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92368171745412) (lf 734172510832263184) (lf 134154512400466) (lf 92368171745412)) (node (lf 59927477723173) (lf 954848890426392604) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361344659) (lf 122607894986764) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896633) (lf 9002839845076273135624) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161436819) (lf 14631329882) (lf 9002956971651933814852) (lf 14161436819)) (node (lf 31339772715033) (lf 117659287601196) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961242) (lf 122609505796132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 118760812396556) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 102264245534736) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1004413779926663224) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 12616957988) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 100062001020952) (lf 1466531) (lf 1466531)) (node (lf 14027415749) (lf 963886876006727764) (lf 14027415749) (lf 14027415749)) (node (lf 1135037413930598572) (lf 129756868477023) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227987) (lf 108863060230186) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 107764488110136) (lf 1335435)) (node (lf 8486322024707362447522) (lf 117654187327512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 105012487553032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 6272559592575707807752) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887652997286160605188) (lf 878296495806578716) (lf 7453376419664914595896) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 783718700582027304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 122605478903828) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980599019) (lf 114354578292748) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1098997070428012626) (lf 1237015)) (node (lf 138001394393243) (lf 963864885774172204) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605909) (lf 1004403883382341674) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 101165002326036) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 79172354179088) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 990899676537126980) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 118760409694244) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 129754989428796) (lf 10000343173)) (node (lf 1400875) (lf 774704905331245084) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 909832137216704520) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798484) (lf 7305658325498614562824) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 837764099630121004) (lf 8117513249515194957880) (lf 13892968591)) (node (lf 1089973376418857106) (lf 7822257249148155150376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 936830092729516052) (lf 134704470204565) (lf 134704470204565)) (node (lf 68726792364093) (lf 12348489740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 119857706958938) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221912093) (lf 7600923345159537033262) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353237) (lf 14966980688) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8117396136133673811988) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 92365419511832) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 963872581281824826) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 118761349333028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 14497169482) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 837755300114546716) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102157552558725185994768402) (lf 1098983321566609416) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 14496628744) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 12483584058) (lf 7748569363040101335100) (lf 1204243)) (node (lf 135802102669479) (lf 1134999473396383784) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 122607492284452) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224522429) (lf 945857082320945164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111123) (lf 92368640737296) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 138550679928886) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106390194929471084095471648) (lf 1004410480989077554) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178773) (lf 9003001981259928535060) (lf 3178773) (lf 3178773))) (node (node (lf 6510092321) (lf 12214255640) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 105560633245760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722712109) (lf 1099000918584492112) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457353) (lf 14496874534) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2885787659) (lf 878301992559493136) (lf 129757136912476) (lf 2885787659)) (node (lf 130304812884139) (lf 981870487116922908) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929206032956583854226) (lf 108858027065356) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2105589) (lf 972885280778911752) (lf 2105589) (lf 2105589))) (node (node (lf 46730922074131) (lf 1597536) (lf 9003002007648207601732) (lf 46730922074131)) (node (lf 12953526455) (lf 138550008840236) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 14496292900) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 1062963868517138444) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 117657408552976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 116562057658446) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1062954527768805432) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 13959299108) (lf 3490079) (lf 3490079))) (node (node (lf 10773348921001831055364) (lf 102261024309272) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906463941) (lf 116555749523540) (lf 15906463941) (lf 15906463941)) (node (lf 7449927727) (lf 1062970465587028060) (lf 7449927727) (lf 7449927727)) (node (lf 3359063) (lf 120957688315946) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 7674692304856976687146) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 105560632983576) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611397) (lf 117655261151318) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 9126903816) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 89619862126608) (lf 7231970454783723536440) (lf 13624369291)) (node (lf 15839232173) (lf 1134992876326748188) (lf 15839232173) (lf 15839232173)) (node (lf 51132995624981) (lf 115454224359436) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443449529) (lf 8117504215927661133832) (lf 16443449529) (lf 16443449529))) (node (node (lf 10182981044251920580612) (lf 16912769148) (lf 1062968272603676742) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 837764096207568940) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 134155384815652) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 1098993765584617484) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 837748701971038224) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151800) (lf 138552290541646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 909830485197799484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 16375513124) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3228003) (lf 14497022008) (lf 1089541)) (node (lf 31338833174565) (lf 7516979224) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 14966390792) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 7748299118475156291592) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 878304192388087836) (lf 9002902921859335503928) (lf 5301739535)) (node (lf 63225878470707) (lf 113260972589096) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319301) (lf 1004400583371014164) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 134148203511820) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 113260637192270) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 102266258800686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 12819251250) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 114359142055956) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 864776894657298456) (lf 778255) (lf 778255)) (node (lf 15369674949) (lf 864791190456238134) (lf 15369674949) (lf 15369674949)) (node (lf 2023655) (lf 945864779774967878) (lf 2023655) (lf 2023655)) (node (lf 3277107) (lf 990900775847247908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 115461874925636) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 102265050841116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 1004417075240370184) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675407238955302996) (lf 7453250292487068925960) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 10035389081661512728588) (lf 94568939651116) (lf 8707854095871248138296) (lf 10035389081661512728588)) (node (lf 31339772698647) (lf 864783494948585512) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 118757188689940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139105067245805) (lf 13959299084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 138549404860528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557187741) (lf 954858786031042606) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 14765514844) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 972885281584218132) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627507527822) (lf 927836086473162776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436399685) (lf 7822347334334842257472) (lf 5436399685) (lf 5436399685)) (node (lf 16846266603) (lf 990902975072010314) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 129756868476964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751602697) (lf 3539325) (lf 14497218640) (lf 2751602697)) (node (lf 33538124898341) (lf 9298023790048298139676) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 14965571596) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 7305712368694143107080) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 13087801408) (lf 990910677894529084) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7600842279266732589100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 122608700391460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 936852081955274764) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 7084324422609508073488) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 119859250413626) (lf 516155) (lf 516155)) (node (lf 942187) (lf 118759201955890) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 1062940778772611108) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 14362001432) (lf 1335331) (lf 1335331)) (node (lf 15772278987) (lf 963883576398102606) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 1062964968028889170) (lf 16980484331) (lf 16980484331)) (node (lf 3293515) (lf 972878685722312742) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 101167015591986) (lf 1335429)) (node (lf 96218610196615) (lf 981897974504865816) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137731786) (lf 138546787516512) (lf 129757137731786) (lf 129757137731786)) (node (lf 1657395039200723052) (lf 891787497707765768) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559941) (lf 286744) (lf 9002857885863061717048) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 7084324435803647606824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 14496292876) (lf 64327672045637) (lf 64327672045637)) (node (lf 1777849) (lf 81366276538380) (lf 1777849) (lf 1777849))) (node (node (lf 117108525670533) (lf 100066497658934) (lf 990910678834053194) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 864785692898099244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 936839988334166054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 1062970465587003404) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084564) (lf 8043708236831480463376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 565315) (lf 14227996756) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 909834883244310596) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 891813885987192868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 107764756545596) (lf 4630585349)) (node (lf 1333088032240467976) (lf 7084306414808068325404) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 113813078204559) (lf 860288693024784392) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 801715503818375176) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 11275624488) (lf 8707773031077955321912) (lf 9731956871)) (node (lf 102816619585683) (lf 11275075624) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007239381) (lf 882810540257738772) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072701) (lf 1098969576328445964) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 116559172075604) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 119858445107246) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 13154115652) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8657838145) (lf 129752305074196) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319055) (lf 85769423388696) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 954863184077553718) (lf 5839118407) (lf 5839118407)) (node (lf 16040911015) (lf 122610043633734) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 990902974870536228) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 134153572876356) (lf 11208302727)) (node (lf 102815948431499) (lf 117658213859356) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965201) (lf 118760074706952) (lf 7583965201) (lf 7583965201)) (node (lf 16980549845) (lf 101164197019656) (lf 16980549845) (lf 16980549845))) (node (node (lf 114909770817673) (lf 13087653934) (lf 8117450201319434911804) (lf 114909770817673)) (node (lf 65424633258023) (lf 954855486422417448) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 1062972117538930708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180221) (lf 15838576652) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 954842291477086224) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 102266795671606) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 15838576735) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 972891878654083092) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 94565516541976) (lf 4362346525) (lf 4362346525)) (node (lf 180325276237892) (lf 7896161332227578953792) (lf 180325276237892) (lf 180325276237892)) (node (lf 16040943787) (lf 945870277333106768) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 1099008059235991588) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 14497235026) (lf 756683911430455428)) (node (lf 59927477723179) (lf 9298086840443081441308) (lf 59927477723179) (lf 59927477723179)) (node (lf 133604958691475) (lf 778252) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577650871) (lf 972878683709046792) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 14362001475) (lf 972891881875308612) (lf 14161207443)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 14564376788) (lf 111057050353700) (lf 14564376788) (lf 14564376788)) (node (lf 9335178535360133824700) (lf 118760543928332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 783705506442493968) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 113262583201856) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 891817741928415288) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 118758664650788) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 16912449560) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 113257214640206) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127590573) (lf 120960776134748) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 101166478721066) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 120958225186866) (lf 1335431)) (node (lf 100617059360903) (lf 116554675683352) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 860268901815189512) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200706640) (lf 990866690986311688) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 9887652990688889487364) (lf 105564055535640) (lf 8117450199120411656248) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 774711501327269928) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 134155384815628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615675) (lf 118757188075532) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558232961156) (lf 927843788759089210) (lf 1098997070293794896) (lf 116558232961156)) (node (lf 138001394393267) (lf 954857685445673004) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 12819185706) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056383) (lf 118757188206612) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 963849491537641488) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 1004418178778546244) (lf 1941733) (lf 1941733)) (node (lf 3260715) (lf 1062950674377408548) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 115461338054716) (lf 2483200005)) (node (lf 11342766217) (lf 9297915703657241051164) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125297806) (lf 891817738707189768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 6272640657369000624136) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 11543273516) (lf 8707800052675719594040) (lf 13892706443)) (node (lf 837769598262853778) (lf 7822239234749645635624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771093) (lf 1004411578487455764) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329366109) (lf 936842186350477324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 117658683703382) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064438813) (lf 7600878309163263246382) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353243) (lf 13556768842) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 7674674278363839266836) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 864783491727163416) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 864793390553235514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892521) (lf 1099000917913403462) (lf 1892521) (lf 1892521)) (node (lf 3473723) (lf 118761215098916) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 129755660517446) (lf 11208417415)) (node (lf 129205167055019) (lf 138548935098396) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 1062954524547579912) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 114359947894926) (lf 12215148598) (lf 8707755018878469062716) (lf 114359947894926)) (node (lf 101717107957927) (lf 981877084186689576) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1564708) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719037) (lf 882806686598234124) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550643867) (lf 702640713149677584) (lf 12550643867) (lf 12550643867)) (node (lf 139100905906333) (lf 119858981978166) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695248) (lf 16376389748) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457297) (lf 9002956945263654748180) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 927837185984806936) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 963875880890449984) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 122610043715664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 103365233573926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92368641532038) (lf 774708755769425936) (lf 14765719644) (lf 92368641532038)) (node (lf 59926403915789) (lf 9298113862040845713436) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056162730178) (lf 103360468844556) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023641) (lf 972880882732335112) (lf 2023641) (lf 2023641))) (node (node (lf 7748434236364146507923) (lf 786467) (lf 990910678431400004) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 119858310889516) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 115455096930340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 945870276460675084) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 105562780467216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862534689) (lf 12885688384) (lf 70922862534689) (lf 70922862534689)) (node (lf 1990887) (lf 1004417078461595704) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 13153894436) (lf 3522845) (lf 3522845))) (node (node (lf 55528357437477) (lf 100063074762776) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832771275) (lf 981901273442500692) (lf 14832771275) (lf 14832771275)) (node (lf 1957999) (lf 129757339123820) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 111062083518506) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 108863999754296) (lf 1597579)) (node (lf 8486285992611741450374) (lf 117655261069336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 74773166325768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 10469269532) (lf 7674737348549831868472) (lf 1171471)) (node (lf 1071961176664227982) (lf 9297942731852075089960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 1004393986301149204) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980599003) (lf 115454224138252) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 105564055797824) (lf 9003002015344788996178) (lf 1677910035)) (node (lf 138001260109995) (lf 981879283209945132) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 882798991828877354) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 103364025614356) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 1134986279256850448) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 917600) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1062957271447494724) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 1062957271447273508) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 134153036005436) (lf 13221568645)) (node (lf 32438747504683) (lf 95667980976156) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223439) (lf 909801897895477256) (lf 6510223439) (lf 6510223439)) (node (lf 1675407238955417700) (lf 972868788104249352) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1187857) (lf 878304193461829676) (lf 9002956965054864048184) (lf 1187857)) (node (lf 8929061901273685835922) (lf 837761896110571560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 1004417076045676564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852675792889672658419804) (lf 12616957964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84626873552489231146975240) (lf 119859854442586) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311917) (lf 7822284274044454305838) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832803997) (lf 14094426194) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 1134999473395925016) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 981886980865081402) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 990907372917112868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3391869) (lf 120959835799626) (lf 1122313)) (node (lf 8633859947400709554314) (lf 9297996768450533867548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 1099000913752653832) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023667) (lf 120955406614536) (lf 2023667) (lf 2023667))) (node (node (lf 3422724115) (lf 13087752250) (lf 972891881338437692) (lf 3422724115)) (node (lf 100617327796375) (lf 1134999473396514856) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 105015708942372) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527069) (lf 118759604289548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 7822176171160722800656) (lf 12550627467) (lf 12550627467)) (node (lf 9298023808194401632412) (lf 105565599039546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976450596896) (lf 1004411580500721714) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3277077) (lf 11140382756) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 12482723864) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 1135012667535917120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 118761350226002) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539273) (lf 120957419880486) (lf 3539273) (lf 3539273)))) (node (node (node (lf 5033271307) (lf 837759150552727568) (lf 134155183489116) (lf 5033271307)) (node (lf 12617883818) (lf 981870488190664732) (lf 12617883818) (lf 12617883818)) (node (lf 8929206034056095482002) (lf 111057050353676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248985305) (lf 972886380290555912) (lf 17248985305) (lf 17248985305))) (node (node (lf 46731190509587) (lf 917539) (lf 9003074065242245660740) (lf 46731190509587)) (node (lf 12416639145) (lf 7600878308063751618604) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 120952655151140) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 1098992666072973324) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186389) (lf 119856431841296) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 117661569302606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 1062972119954849848) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 14093533220) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 927847081589604376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906611403) (lf 1135023662652194900) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 1099008066416705644) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 129753781469226) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p34366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8760f8821c844707c4111426183e6098215bc1f5056d0aee0fa82ba88ff0e7423f4479873a11e210dc1f104350f0e1cc83c289d7154c27544e98aa613a2273c55309cd0b961b882e485d30dc4174513986de44e215fc1f5057d0ae60fa82b8857b07d415e426383e6098a1e2c39907890f061cc83c0877b0e641de43bf87320efa23ec39d08f9138e2a984e289cb154c272438786da0e1a1c4c36d07110e161b683848a271544289450f8aa2143a286c5510a1914462a88510a4470e74911520583e648128ebc1e123ad45e62a99178a34707d48d1518b86e2462a8b5c1f122d5494e430885f0d85472606f82ab23920422928c143249f206c3b3c8570ecd0a7610d82210b5e0a72926c0eb02311e4e42b87928f5b215c3d6524ba48e190a924c1570319491e3e98850a48b1d8442842978e460a5c0e35243817202d401252418a921cbc2ad523f9e5a40ec0b78ecca47b48f424684891e8d48f67a9849521e111ee1ce847aa47714949155239839e0ccc91bc14d02f543ce24690f2a46b0744411817b0eef1f2c3bb522b83ba48aa919c1510d32116427a51b58d420c9a0bcd1b502f1157e2a4855e875700fc1d552318a920744292855aa23f00f403750fd9eba43f4245911ea45f1c2438886e688f718dc23d522da09e3cc4245907488f703d423d522b8a921cbc2ad91ab06fd48a61cd85d50b0d0ca61b78328a44f03ac23e5225809e0882911c5510aa611da910c5b30b5e1c8a155c1ef0555487e13c8e98a43b0e74075847aa4371a8419452198e660e2290bc39d08f5485601e8074a4270bac0968074a4230e642d483c0a41f07c42d5821ca41b0294147520b83be0d3c2a1920686570dbc195520986de1a84195520782ae0642902c5d501120982901c1df01ad0a7e1b9829ea4030db40f08384a3ff0a6c8fec6070c06161a123c1ed00fa091a3a1c2710e8547ee1f98423082547e68ac8746a3ef1c9436151f386de18a4316832ca2af0e4c2e1915723e547d601a91f0a3e707b40408246a3e316341d247438b1a17041c781ed00fa00d4123874307491f4e40a87d2a3df038401b848d22f645cc0834761902a1d828f6c38f02e246048cf87d50ec71ef43b151eb8aea15dc35651e98ada15bc356513b8b6a44ea8f3c5970b5646fa8f2c7330dd9478e228872b23c317ec8efc81d23bb210c4208614a3b717ec1b580a50519476642f88611079475e1aa91d58e660e2a8e9c5fb0bc2184a8e8c72906f9473e2a4872b08a215728e6c1e30715465e03e91968fef162c3fb51cb8b1e17040f6807d231a09148ac8780a393036c3ae50ffa37e1cc439147a58cf21a2c39140db90b21e9206ac0db035e03527d0c0b301a53e7e7cf85930b1e43fa7cfcf9f0b163e828e3c0f508fd46a61b291a8a38b0b5c89d42b3804a450415982e88f3b21ac3ce51c38a9215740bc91c190321dbe430876ea2bf457c3f551bf8d3a1a6c2c351bd83c602c406c51bb9efa3f6c1148e58a3731734305421f83e2087a89dc1f122750e361b6873505fa0e328dbc36d071946d60cf80c6a36717ec30a44378aaa02f421b51b18d4611ac28751af816203528d6c54903ba46a42ae91ab8f8e207e410881ea35307741c051a78aa20dbc3558722a34b193c37551a38c6e03d415d51a1816206560f180d08327064c0d58194a32b15a48ca85e4a33f125406f81088e73166c84a85990b2e430c39c8edea33b1e543c2519b8d3e1b9a8ccc6b70bc9465e01480c1012d465641788591049464e35b84930c89464611e8282a31b07a4019918ca31f16fc2f151878b8209c42f148318632071a3f0c7cf0f2b21544184743a30e1e5239ccf9304ee00cc86281e90b1207fc1c785890ae215bc3c087890e721d0c3f087d3074a4604240848f09123cec86090bb01d611f427884f9215601fc2df83e0a31b09dc0ff518b8cde04c417451898fc2461e42c87cca30b004c0058070a3071f8442c8780a303164401c8495074945fe31a86ab057945f624680e1021145ee2c981fea2f319bc09884e6a2ef07440d4855b0ef221ac40b5175821245ce3c3875f90721d7a8b8c09b22df1f8442c8746823719c433e8722822b06bc0d6829f0e320baa03cc11b001a045203bc079001201da8b6c6770d121c8a8b5c5ab046a0b6c02b8220a2d3458c08851678b7e17928b2c5870c1618a4391516381ce03940e344378c1210da8b0c37305391bc62aa860908751bbe37787070de144b60fa912c8f23155421b47458e8a1e428afc86b10754576425915b90b21f823ebc7390fad456642c87948fef1ae42f2473f8e7e1fda3d3c73f0f4d455e1ef87e78fce1e628aac5e522a71f8442c882ea2a31c9430a478f90b61e3a14cc37305311f9e3a187e6a29f12d48a6478d90b21e328a6c3970755452e075849f023145260659147903a1d5e4218756a28b077c0c75143825604bc0125141825a04a4012438b86da0e2a89fc69f02b2143a89ec0a5019144ee02d8220a2730d1c0f0838a86ff0d941bf513781d20aea89ac06b00da0092899ceb104ee3ffa898ce991f0a09c47b4512f84ee3b42896c0e90c5a0aea895c1ad036a0642894c1af036e06420fdc1e903f5449e0f885770562088a747c05300ae071a70dd1271c3600a40168e8e9c37449c70d80331c01449e0158031006e380a892c26f04ea3da2891c1dd06f9) (ReplayFast.packedGroup 6 0x1c2988c6a906554c3e1a0872906fd4c363ed83d28bfb0cec2fe530b8a4e4c26393855ca60f0924383870b065606dc961530584920a02981c24926034b0c97fc71306554bf634b8310a5f7172c12e52f98b42453297bc37f0d8a21243e052f587aa4bce3ee881ca5e3200426852ef80ca0322976c69f02b24a92975d2790c254ba60ed806525cf157c9278146a4bb1cac92e91cea5cb0f5c20e52df81224b7a960c72d25814b8e14c829f0c060982970c7670ea94ad603292b501954b7e052823f018e476c96ec79d0ea14b6e96a928ca5b301b406a52d7a2820baa96ac7c7103e157a969c0ab083d4b46228855ea59f1aac28952958a4e178439381d1252a1572944c1d108a202448e79289103a067c3ab80c6a59b0ebc965c65d024e13422fec697029a0d9c293872703a2152440b88190f621dbc4248311061e05ec0be86c50d86467c03e85c10c42037c2f1882f22b2036c41282450556196c2fe8828a593114494252818bf24a02963c37f2522031a962c0b1258709248b052c1a52e49f430952bf8ece050a3bbc77710cd3ade13b8eb6a57b054434c83109d733ae413b900ca4cb05f493280c6a577054427b52b984c60a0a901c0b124054ade06492b58eae20742af52b3a4ba1572958c5ab043d4abe2d484328ecb1d940a052ad82b21442955c06701914aa60db80d2a54f053c290869509ed4a961f28510a547163c13b918d254346742f2528983a24a22945d28b083949d61f4808aa2af1a5c8ab85fb047e20ec3ce87b124ea0a3294fc8450c294a761f2929b82c61aac28846f7820605ea30bc71909d1184630b86f70c214a660e8855ca52f073c94952959032207442488410d8a1bf430652938e5a0dfa948c7590f8d4a3e0589160a51b1cbc1bf528b87ae1042329c5ed0ca61b9a944d1cf250f47040be52858e5e0dfc941d1ab0ab94a06053841ca4ff17e41d7841ea4fb1f2442347658ede1d9293dc0f9031d49e6938855e8ed31da43e35277875e0f4a93ac19f062149ce22c84f4a4e3207c422526f8fd61d42936c60922c149ae11e85d9050549a6064875b0c29499e06592658eae1dca931c73f0fa1498634a84f4a3b34764362525f821e063a92ec6c524b7212440c5259a39e495e8a380c8a46712c403c521f8e82205a909c0630122032a906c1e1236d47fe025804d038d1df6003877ca29311448a491cea3f706a441551f1818e184c3adc75b108d47be41c8568a3db029c06451e79eee16447c351d38e4e149c2ad51d189123c828e5c8410c25470e3dd8822a35b03d431b82bca34b39842c68e528233002400a8118a33f1b0c2c586c4852f0dcc14b5199873647ea159c371056545de2a49176853b07c414e519786e2484a8c9c37323fd45ee0e891c2a2af1c948e9513d8b16464a891c58b233121c61b291ac90df152c919486d8102455a435c275243d21a61b5920c90c307c48f3485f86ca474242dc1e923dd21661c791f090af09dc8e54855807247b2427c271232d04560d88114908700dc8bd48218072467a40ac731234907e60f481f887030d941c0428d86d60a32122c1ed04890f8e1c983e28fe3076489e455d8a921572169c36905a5082e0f5820a841307ac104428f86d60a3a1efc39307bd0b561b482d485a30da416841fd83d207f20ffc1e903fd0ab60f782ac855307bc15447cb86ca448a1bec36506f90dee1b2837a86f30d941bc43a5871e0e9222fc39508bd0ede1c883b688b70e5422d4463872a118a22ec39508b913de2a584f6883b153c20e47798f961de23e4c7cb0f911eee3e587ba8f471f2c3d1476b8f961daa3adc7cb0eb506a641081a88eeb20843ba47bd90421fc23acc8210eb11da641087688f171ef43c5474f8f7a1d3a3d5c7bd0f55001e40a800690232054408474d902a1d323fcc8150ff1210642188408fdf210c3f747dd90861f723cdc8430f351fee42b87fa9003215c40047db90ae1f6a312c8610c492126430885e900b218440247b390c21eca414c86b10511d064358740900721ac40147fd90d61ff23f5c86b0fd51ec643587b0907320e4427480f9072203a406c85510191f8e42a87e28e9321543a447af90b61eba412c85910491cde42c87368fe721643f9470590e21c12416c86d0e0920ae4378704905321a43824625909218922b4c8290ad1209e4138568904b20942b4477f905a15a23bec82b0ad106a63be81a88ef71dec0d447798efe06a23a0c7790351001e3a080068e7b1cf4003473b8e76001a39bc737000d49561f9842108250c361b3830c861f0d9c187431186ce0c4227ac54b09e9133e2a684ce89a31534268441f8a9e107a1eec39307b90f861c983e087b70e4c1ed4461872a11822adc5490ab5155e2a485568ab315242ac524183ba49028dac36f23690eae1cb83aaa4330db490c522583e24892914c1f32451486e1b7921aa44f0e7491351c58b6a47128e7c1db239d46a639791a8a38f18dc8e35181871e46028c6c58f231945fe0fa917ea36315448d8513f8b36453a29dc53b227d0a6e1b9829a85430dcc150443b8aaa10ea12dc1f304b5097e0f9825e84bb07cc12e450b8aa2142a1f9c39b07e544de0fa9136886b155421a44338aaa10ca21cc55508710b9e1b882e685d70dc417542ed86e20bb223bc39d08ed0cb61b7832c864f0dbc193432586de0c92110c1f10441)) (q (ReplayFast.packedGroup 6 0x16ac111800918ba44fc6fc80150012524625e81169b6b0dbc1b9948898bb34b462e8d08983b00ec0178c1c98bb0dc41b985ab04460054004920f046e36d462e8117096e313a6dad47929220f246da54938902045aa48c37106e616ac1118015001251e41e48dab096e045aa47c36f06e2518415f862d1bd55236627868318b9522e1e48c1ca9130a1c13f85cb04c535be1e48d32985f0dc41b9920f046a08dc6179479079235baa3ac36f06e20dcc12e947504b5521e3e88621290b20e4321541fa83e2a82a41c009002a045aa40c07d012d51fe1b783731acb175404482629ac7188430f8d650936358aa3ec5c307bd3266016802b193151ee2a780ab035151e61b8837328ef16d402d8222a8eb15d40098222a33b163c0ff919d22cd51ce3c087890f0a456c3a6879507be025c22485e2a8e301fca32546f89a651b602883c2a8d701fc04d546989a613baa33c7d3074951963c494638e9a026a31fc787107218faa30c36f06e203d431b82bea8bf010489f545d83f2516ea238096a8b320ec30a545786de0dcc97d54558c42037ca2a82ab01b6212c321545585ea514e08392450c85514631682b8a89f0ccc5b6544da24620dc04d544b80fa026aa24c01b022d511e3a48784a68301049a054458b364532a21c62b0dbe1952a20ca49148e0cd452b543f8dca0d72a1ec037020e45cc0fe543b89a64872a1cc4d3286f16a41e1543581d6045aa19c9e90a3227baa18c5a109660eaaa17c1ff285b190ca15c8390f0d50a6357816706b9509e020914ca84b188432154238b360eaaa10c62b244d507ea0f82f105ea2782a0fc9b505e62a92a0ec37106e6506e027821aa8330d9c34b8828a82f06bc0db818ca82b07cc0f8829aa82711cc27546318c6a18c2a08c6970d894d76012924326b9503e01b81f8a81b458414f824d0422161aa05c5fb089e1852991c0ab264550261b981c6883b076c053841d0abd501e0ef8190a80b058c355850ea8071cc43278690a70f1c9c9c35401815a02bc0125291a5220e029ffc14d27fb1a5c18753fb869a48229fcc66d05d94fde39385190ab94fd639793f082d3073440b881d0e821d5c0b480c2a7e70d441c553f183b611342af53ef83c64fb618093e6a7d7149c0be53e98f161dfa9f3c735236d4f960348e5c8ee721043b953e38a42147c5ff528783a2053c28d92870ab54f8675e82771ee54f7e0b981751d2d4f767c0907904ee3b2a9edc13109d54f6628c89b0a7af075c0a353d582a606329e9c0f301de071a9e8c03f00e94f3e23284e2a79b0644903815504c14f2e005801300e94b9e0eb92e6a7930dbc0ab81c6a78f055c19553c582b20fac28853c38a7e0ea4209533580ca4cd29e0c52324554efe29f925f271a0092994c25f0c024ca29dec609017a10e29ddc26919ad49d60aa80b724e94ee67ba8ebf04d23fc29dbc331276b08fc95e53b3830a458a3d9c3110f661f029d8c5cb04bd4cae1a7932aa51b077494652bb8d324aea976c53725d94ebe1ab9316a75b055c90d53ab81223a629d4c69926f14e9e98593a5a28e031a8f8c72b03b647c29d1c0b9042e0a7a95bc1db256d4e8623284e6a4cf499c0bb521f8a92049490f855ea72f4e5c0ae82b6a6f718249bd539f853206f4176539d80ca051a9cbd1a3272e0ae29cdc5d304c14e6634a86c4a6c34d840bd53978c6a143a92dc52324b54e5601e8070a72704a4172441d883a1fbe3f7881ca7230d2c903538f8a7e4e360a9810d031d4e2e07482b6a71304c4274525ba3ee496c8e753878ab6496c361538588fe13129c1ce610792415a380c7eb0ffa1c0420f5381847a49b2959c72725654dfe921829ea6e74dcc23287110a1d4df61ce839b0a194dee05e829ea6f308fc8ed879f06214dde11f91daa6eb051c0d180c8a6e7119428684e707da450a9b8c437240a49b29b7c3ed02c214429b6c03d00e24dae00a8110a6d30f949b452f1a5e21fb2937d26f01914da6383870b26cf14449b2c1b70f214d8e17d91b70e121c2c9ab47778eee05f29b0c7750f711e7e3d9879ea4bb17842288727239e497440e86fd23954d7e3bb86c2a6bb092c8b0535b86ce1ec43a0830f023a0a8c1745359836e14429aac20d05360a6438c9354a6af083414f9355837a0baa9a9c5b500b60f0a980c34526014d46124926d817a49b29a7c097269b1d3c3ea4799800e1e629a5c60908a94d263f1873aa68316649a0532186de4c829a3c03d23fe0092874d0e91e8612548665345a4b6156a9a1c7670f860e02994c5d50f214a9634f92a4a4630744081932924614d0625e914ca50b077494247a7849e1e9a99fc80510314cf603180c8a6770dfc0be93078eea1f1a8f8c5f9014e47c281ad0351efa09cc7635301a60e09241c581ab035e4c023d3c2af004904860a981552269047e090811f05561cf63d3873ca67308f497ec14d25f94cde0a9815500494bf619d92fca66b048c0a351d583c64752999d1df0ab94cc60ac81908e031c04268532f80ce18443ad80ca8ef71d5c3bd532d80ce49a2995c15724114ca69278148a63b17ec0528817103a1e743ab884123b64c7406353278e121c4437648378e9e20da992c6670e454c8e2ff841ca6431a9419486318c621c8a98fc5ff05194c761388612a637473c98cc81d1082184298bc5f3050d4c0e0ab9302a62b00d404d531380a2) (q (ReplayFast.packedGroup 6 0xf02a9fc055038d084e10982eaaa7b045c0c7553b83be02bc0e3517581be45d2a9cc96515e2111c57c55378aca08a46125535837606e4a99c631057954c62aa80b3038d54be0e781d903aa2522a96c80d0fe954ae5248b7102062782a94c33314a5549e2fc91dcaa4b0d4c8ea55238c02161aa90c7130f2121c63978870aa3f17843928612aa3b029c22485f9083d546e9ed841508a9546638587130dcd545e0f180d6aa2b077c7d0551383c20e22a88c14f2a19543e0e8817aaa1b07440be550b806e5332692cdcd099a3492a84c621055532660708c98a2eb00dc8ba81fc94e329c45394d0198ce05c468054a189e6528461453fb84924feaa83c01b07e55416a1681fcaa070d3c3755501887e2e7aa7fc48d0c8553f600a82baa9f750ac0fe54f98c9e0d8aa7bc037020d53d624084eea9e7013c9e854f19986471c65354ef831601e2635cc6b099a32028a4c1db2291372e6e584f31bd1338e071862319c553b61368175013518f635b863c9a4709dc1348d22a9d703a408854e989625302a73c3a5269a026aa72c1670d5e1512a71c5cb04c153860ee872f070246ac920477b8ef60322a6fc00d2299537622380a7256d536e01e8233296153660289214a9af0104a6ac59f2299534e2e585f4a5d71cac9754d6f89e635baa68c62d01d20af2a21c62d2885533e138944b269a2162a66c61f145245f2535c5510aaa105c2798a6aa997188432254c9a31221628b8d17107c1531e2df84f307b553162a98555295152b625494aca987126c1d54c2f84e230ba266c5510aaa132e04485d507e5106e371854488331334265841b083247ea891d1230fa953062a984eea97f154c2a891c6a7b30c4c1ac4c4f8076313a922c041096a045a514d2450c8928969ec8a291446149c5124a298a361484514531f81564c7aa5ed1c7098952ee8db8bd4a973034422a54b7a3ba0e02a5ac72b08a2477c8e754b390b24d34a3c473b8e921cea1bdc72d06f547768ee87c4a963013c03a54af81d611faa56c5530aa252ae0758478a38f0e748e354a980a20efa538ca770a3229c2a53c6ab02c60caa97bc7290d2a4bda9ecc9ab27b226b2a52c4a707554aa60d592a88413012410454a384ee210aa50c56708c1527e8c6947380fe16fca39547b84e651eaa4ec75f0e95525ea4b8108a9370c4c9025499a2ea4632a4bc4610fe61d72a4ac61f2279524e11285baa91f1e2c8c6548d84e607faa45c69f0a1551ee0b7917503fd51e603f8096a8eb056428954678cc613baa21c31305794f6e03f933b8b7e0f7a123c5c104e2091a8aac2d7044144fe35086e8a2471d8c0834df98cde4f6a6f9c07f0b7e45541ef4def806600b47064deba4c60e923c7c1fd04161e3c3c14ddf89f2489a6e9c7890fa600ec2ca83a49b57164c31081fd0556036c3c04d81839e4cea6b7c0e31add35ee2ca803b03fd30de2ca803b186d35be3118460905751ec4154d6b8b3a195261bcc3703fd17962e085e49ac70cd45774d098b3a510a674c8391065338e1568cd18f561dfa662c7c9070132ce084875f0fa20e92657d46710a132a61b7837106da2d3c5a883331489326627984608e8b1d143ea4c5d8b5251ba62bc7370eb920d662b88350bc9310e01d8c4298af1f4c8c04c4f986e07ea624c36f06e24e2a621cc3703f930f62448642986f519c3c44c3384ee07ea617c5c1224530a603f84f307c13076a2d81fa982f013c9ca4c13882e21b22b2ccd7183a34241b883730b56088c004920f044a08d411b8c4f186e16542c98c1303f21e242b28caf182e310c6544c139a120994a3a8d1704d231b22b2cd09183a0dc41b9920f186e164c617858f0b2a159411b8c4f03d216ac1118015008a00243c08789189230a46198c570e6e0ff4609807f187930de1b88d0906e6483c11b8c1d189e089461b81fc989f00dc64c8c16986f30dc684837106e6483c11b8c4f2919314e2cc84b3229930a606f80e1291e30a2627cd0928f235bc6848c1d186e1e24617837106e632642d58223001231266968c438ec2166c8a68c49090237e466284a7027a310c6ef4c49890212cc24d8cd11bd604f4621c0e1020d30be1b88373241e16ac1118009046a36042cc8c2f1ad645342598d7a986f30741b88d0906e6483c1128c37193207f460e8c370f121f4c6218d0928f246041e48cb298871e1c41c8d2d1a120dc41b985ab044600242cd914d0902166c1b88d0906e616ac111801500120dbc8a686430c320afc6b14c37983a34241b883730b56088c004920f044a08dc60b803703fa1e043c487870fe61d843e98839230230cc2cd8c4f229a120424d84ad1892314c30f80e122fa19142908460983b0dc46848373241e089411b94790e42070c0d88c5d19c6164c6748dab186630dc60e81fd0f121f4c1d283c7091e310c62983f701a2370621d84549b573174671859306e234241b9920f044a00b40fe8ce3005a33a462e85931a120dc41b985ab0446005400487890fa634b4a4983a499d334241b883730b56088c004913f19d2313e1b88d0906e6483c11b8c4e99d333a4671802d06e234241b98c5d0b56088c004913f0802100c1fa8def27ba37cc6e08cfb8d6e4672674cd0906e20dcc2d58223001244fca3c8dab0796374a671cd0906e20dcc2d582230012483c11b947919d2522c671913f19f531761b88d0906e6) (ReplayFast.packedGroup 6 0x98a73ece7d1d0a43bc1e49100acd704f47a756698b5a0ef2ac1c1ad2b05599e5f08a6506762edab32c2130565598e14182870696098ab30ca050396298ab28c62d2ca1597e0f98282acbb1c4c38c85830c7211bc012565394aa0ccc5b5564b8e421c4c38f870b2ca55626390871f05260a54ac448318e421c7cb25960f10610c560788315056d596e02a83c0acb3173c12f5657810a071ab2ad2712bc5594e9108222aca34d8c261564f836e0cb2b26c5310a1558ae0d6962aabef146c0a79176a7d7149cafb93eaac97173c12e5649809a04cab23c10315515916149832ca73f07cc0f881f5273d590e3708654ac7f10fc1d7963f0abd59062d285baac13149408181d300ca11342ac962310320674b04563f8fde4b4ab1ec0170781049e055843f024d58ee24690b0ac7307c411d563788e218e2b1ac1db088e157ab19c43d2b0958c62bb857d0c1558be51c833315d904b617482e7025a087ab16c15f04bd4e3629f80d501ae55749c6818f007a5002b15c1bd01ad58a623384e699c707bc671562783be02cc22980d6ac4b11ac1f2850aab7b17142fa455b83e207d417341438396156c40d88190ece1dbcade8142a6c34ffc19d814d26c1548e3029522ac4714940818559249f493c0a04f4d9e8e3d341e48e28ac43083417f823aac3b13b4b0e561f841a0bfcae4561d88ce04be27384e3025e0f02b0dc39d0732138a9b1c1f5073a18dc2c342fb85f64d8c08ac20d022958663de927eac2f1a640a884f4ac2b07cc0f8957aabf357e44e156138a7a5462b08c5370a215436a868558abcf13a4af384e2ac1f020c12f560d8a2606d427550ed824643b2b05c103147d49460eb812324a158263b7950e883f02ac093c127083d4d169a29410883f0ebc32e841eac0f048c39392e6ac0b10fc578473b8e76026ab01c31304b958063ac87b8a4a349442ac55ff82620bb2afec127099d57ee52a8103171d57e651c810315e548d691a855cabef47042ad55f5948a040c5aa550da3825432978c0510869107e978841eabe7116426755f183be54c2af7c52706824902af6c4452bd7075c97555e988ae03e426255e7825611f2a9ec01b02aa54f2941c5110a16057490b47cb8e5e4a0c3e555e58e56157aaf1c72b0aad5626ac481c6abc300ec1d255df88822f22aeed2e702462d42aedc5f72bb3075caebc44b25d5575607881c6aba71cac22592e6aba3112c57c55cf82461cac97355cd85e62baa1dbc5a3076d572e0b1815b08f9572609882eaa9df12c4a7755c7807607f2ae2d5552b87005403855c18896113c4b555bf8e261c2c1a786eca733049caca42098b460822736d0911cda0f2484f528b903e1ef42ab855f0a2a0664945485f839e0d0442f5183900a1f0287cc03321f25202883c033000243e6a2381fa8eef053c3bb93989d1b3a3487c83c9220d05268c183e0828b05240cb8144ab7b06740bd55bb892a30daadcc3c101720a62ab6d5a900b655b2adbc15b226956d602b8220ab67287c1d78a12ab6346b417655af809a13aaad6c5370dcd56ae0b1832cab53016c10f55a7979610fc5ee5589836e562414c55a582c605641b044db80b2136c1e1558183aa10fcac055a3809e013417655a186260bb2acfc1d70abd567609192e6ab37109c22a5599a69a47d2986d30d0fd9565e7198f9d07923e92acac3af24ee1344ac9c7fd0fb15646213958f80b6484254aca951521563693b958ba5e6157aac4c319010a4b8aac3c31904c12a561d78a94ab0b0774ac05583837a0342920d24123561f2aac0c72f25aa1f2aabfc1e3236d027610682ea81331d34a3c4001813a000404c557d80a24842a59c035296555ee0588298aaf3472c40e55778526182aabac1ab036e0342ab9c0ed057555c60ef818caadf01441e0556d8c125502ab5c4272a8155a608480050135559e0ef80d0aacb037ca8454fd8a4e2a5a8aac2d729fa4552a93c44f2a4d338e1ca8ce2a99b1234a665499806652629aed41526b950368fe940ca43f075c90f52b583a64ad2963c1d9258d484e0e69212a33317348cc42b38b060acaa76c07d29d918f62c5863ca8f700cca3d441d888e10728f8c44923e14fae0e893eaa66b074c99a51578672455a974c44d25d1551e2d29546aa6b03c4a9a55118a365442619c0331865558e01b81fcaac3121c64c54a383d2528aaafc0350749459e2c69166a7c7146c9f1530386964c0a92fc53f24bd194e29e8652a4ff110493f52c983b64b22aacc2712ab134262518d08842704b4109551588a65452a52c5a1294937be01d8deea827199ca0953ff86764ffaa1dc49f28754f1629c93c4a61f073c987530b83a24c2a952c537254947d61c791f4908707a442147cb8e5e1f2aa10c4ab284114ee2a8853aaabb06ac0db80d6aab70d6c1b181570659542e246950aaab301f42e08244aaaf0fa405b8434aaab00f408b53898cde4e22aa9c5a50b4e1c8aaa8c1e90e6e1e040fc53f383c24fcaaa7c34b0492529aaa6c55d0fde107aaa5c1590a1d263e4c7844d08862faa4c7c999087e263a9ebc03f00e143b603482f527ad39fe02c83be9cfb39f41e683cb21d939f673f83c71cf92fbe0da81ad031d264e4c9954b0886113c5f7554b93262644220899caa9317341f955478b8a165c2c34993889a112c21f8992aa8b08e403b55438a7e14e423e55418b5a)))) (q (q (ReplayFast.packedGroup 6 0x5ca619f837ea557076422192aaae4f0764198837ea5ab1cb40ee844b25a91986330865f0b0d4cd60ec82f326864cd2b45c5e92d155c962fc84490c254a460ec9290a4d30764053872d0bf211249345723a8f245bc9ed572183b2018c948d291019149e639a957ea36749e48d9539d83a64e723b4c7692d614b4639592d0a813155405e9408ae3f1cc437352d183b64b42b8ec1df2ae21b940c7571b89c201641e157198cc613a2514c4750a2520862c888210c4228a2b8bc5fb014a4cb2b8ac5c907e5429e2d887229ceb39d485357138792413ab88d353053e1824b345243a82a0094921804f053d5c3e0f882a0ae1b4814150570b920224148fe570983b25bb2b83c1d906fd549e0ec872d2a4e0dfab82cb7115e60cc45b156d9adb24122b1ec57b2c795c0e2bb965aae034034825907f092a3cb2b7fc56b0aea17d2b7ec0730096014421c4d6395da358c57e56fba09641c42458f2cadf30d5c2f986ee8f1f0bcc3c756f78b8e17d2b7ac5f908821852ad8c53d0ddd042e098938922f2504cad8410583ba4b52001c10b00060412b79c5a90b755aee2e387a4a6671cac0e89332ad4b05c40ba8f1ea2670e6489949f585ee0bc44fa4a87866a2a1ab3ad6a52ce9578e14995e2ad731cac3938be0946b2b742908a34aa17164ca854f678b9e3d9ab14c5d92d7525560e98954ac3f199cb1455c98cca587a969c5ff25a530ce2c78c32ab5319bcae454138b6a56a29e2c12b28254eb635393c4a6fb0d3c9d644198a9e10629b9d37d26e54cb6227932c823f048c08f55af80a256baab6d6b92bc9493e2d7956c952b089c54a51338b5a161a898c1d7249d402e006801500e93dbe8988f6f226609a47674f6b8b4a3bf62cd85ba9d6f3adc8058efd04d23eea75aceb504ee09c47b54eb59d6a09ac74d423184621e4c3e156f1801e005c03a56ef8b4a182ab6ed2050815051e0a3876906f15b5e2d6842d2add578e02796dc8f9f14ac282c80d0f9d021e043850502c9401e1349006a45b05c4084800501294746b6b91d1245940368068f31091e3c82806c4930922413a75cceb92019402e75b900aaaf302c406855778b5e08725d3cba705ea2812662d5e32d61211e39681d5198a211a7f4c72b2af215727b3c5af2aed3ade7b3826b1d6d3d9e74e82711ed939060348a069c6b39047cb8f671c6939067f48f67044e39027f4ce7304523fa27b3c22d04563d9a7b7d13104d644ca75cceb91ede09c4750500da01a3c2c1348fc6ad6b16b4213860a947728ecb5a56edabc64a4a517c1dd145d5bae56281cf146928be0e88a2eadd301a40a34a97951e561454b55e3a4fa578aa3ec08128f95b9e51e8b10adcb123c61b477d80921df2b71c1f305013ce679a8f3f09123ce2b70c22d1c715b7e2c99080adbb16bc10f56dba102125479751e7a3ce164c2ca904ea17f13842895093a126125424590bea127426c2469092adb341ec24a8f2aadaf48b42468495208d5b5630f8644ada738b41358e42ad4f5a9c82296d31ca55a9eb5396d3078e3952b53d6a71cb15b4e1e583cd20815b4672e8fdd04523e02b67d05320920f2472e56c1ad82419aa86c1d12a195b362d296cb8b2e16eab64d57b0c155b1e7378f9304523f9ab59c3332d652afe5628a3506662afab62c72b26653ae61358eb8ad870a4cb2c56c19cba0f34824567d83ea59f2950c27725415a2631b9688a8bb01f4134945cad7f163c0fe56bd806e4672b5dc58d1f3d5ad6b5a8a62ad4f0f248285383a03a407c1e48e4ea24b4e0c8264fff9efa09dc7634ff19ffe3fc27facf7904d63fd27ffd1251ffe099c7c25661ad4e59827f8cff1207a09ac7ba56b98e56477a78bc1d11e2d5ade39691dd252d1fbe3f79322ad6b2ed419b8b0ead6705346c05661a2025982583d3d308f128f65838a3d06622972aefc7190b5a04bcb344f5583ba075444c4f499eaa12247a455a7829e146ca874941ab4e112caef48ad915a146c4a056b18e5a0e026d5c0df1b55578e3968612a3a347447945319a632578a96ad2d523515abe0ee92db8e5e4b6a582d1ab251928ee5828a5b066228ea307c72d0c1d5ab6396860f2d5749f49494b07867a0ccc5834b05867a0ccc58256a98df60c4287cc26921f158b68da962d24355a9e88081d5039e26b2b52d6a5066a0d0452d56a597860ccc54256a381ea130ab50c24902ae0d2c195569f84920d3414044f58d2a053c29084f4a3874c2c8e192fcacef1c8438f85cf04c659dc04181c6ad3b14cc373569b85460c32b4cc353050d5a5e0f9827ead2b46141315693a35a37e2105c04904151bde29486f6ad23149c8bb568f814e02945a2495583aa072c4aa568d83ba157a8f2c35323c95a2e2f785868d7f212435f567dacfa00928f2c5f323c95a2607a847c9ceb39d41e4909aad0f596c27543b780920edab42c9850682254ab35c0eb097d42ce8db81ad05d53a16742966b21655a0e2218926ad03260c2268b9eacff0644258818cac1b1c4c38c960c9e2f0534a864e979e2e00cc74b53458a4e4d123b5c76b108d59f6390871f01da5752b3dc24f011556de0af95b6acf30ba411982ecacef0214877558bab160f4ab3aca63176a0cec5ef42d182460b42b39c07901ed59c62d683c4acdf02cc21a405d815e0172b36c46909cd44060ee81d103ae269a745d0f71d160f2488250ef8b9e) (ReplayFast.packedGroup 6 0x1524b2650bf8e22137c7d04de1a17e10f41f2843307720e6423181b7254a070c2a384d92e5e06f424086ff0342066c37c85490cc6469c39186a70b42378427384fb0815378624083b9073216841f2863b09a64b3c29c8de10b0e16742065307a36e0d7285fc463037a136438c84310d0613a2231c4630d0613626f0c945113222ac6f089189acf14a46b34de18a520cec6b3d35f0ded16862d0914d001e161a299c1810225118e26c854b0a9a10f485f8533260e1864316862b0b1210b46e18de11ace038c23187f50fc6312c64753078e32586c26c93070b32548a299d0bf09b2151c21e879108725d7c1dc93070b320e6c29953078a96152449e4cc18736167466050bf887a42fc983575fae5e18ac31381bf09cd42febb084d9087a5d7c31587192c36180430290bf0b0d5d862cc84d8aebf1c642c484e7085a4d8285fc713087a5d7c0da83e5217e10d2bafc00f0e421c642408549087a13a4273842d229a250c22788872ebe54c427e840aaebf161424084d903564a9432a55218aee15ec1dc8d42a8eb05740124d43aa4610cc21c83ef037a5ce42c344d989b2350a9b0c1b5037a5484289530787ca1e427d0c1b7085e144a2c4c4e509c606f438c843886fb4c1c1be453387ce161a26cc54b0a922e6449992270b1215342a484d91f420e749b0853318122514bb245339266489c21e85330a6e4d62299cfa10a661204a3453618a9a152421e8791086606dc26992a518113e8626c8933244e16242a4843d26c25d741cc8fa10f225d7c0db89450d3e144a7d0d2270e26144c21e893309b24d84bae92cf0b121524a3a844f0a6e267c4a28fa0a8eb489c49984d9087a4b3c2a48537181d4d8621e92cf0a9a152429b8c0889b315342a48b93244e5d9c21e858912661524bae839909b223e4baf44d98b1214cc499843d244e5d8428a976710ba5d741cc84d90e2651d49b085130a92113cbb488f91f4305740b081ab07323e8489a96f2a6c31c4c0cd854912862f04541952326c2289abb4c713033615244438957130e548c4a893618c72040c9b05767887a162491389330a920e74bb184d308e210ccb379523110e113c4a157638a9a15245c957618a9a1524967935909a62e4a9acc433086a1c4c9ac52cf8a16143438993649267153c2a48b8290bb058c9674533a44e153c2a6854910ba5d8c4998be717c62fc42328533291524ce2a685492ec25d8c42e92270b121524276843d125e24cc5ff975f0d3e548c23885370a155d8e2a5854d0a92300c2768bf690bb152c2a4885d173159360598999089e302a42ec54f0a922e0c21e8589244e5d8c2a4885d0f2210cc0db839909a65d7c2868bbb8a6224ba42ed2272ec61c4c42e84652c9921763898719087a162491397630dfe1be42a4892f12662ff4a91844f08e2265428594750a2618e428a8a730356058c1518bbb27fe0cec3d88fa110ba0eac36285d908195d962389522aec715342a4976197e615342a4843d244e153c5f385892ec21e4421980bb286d5d862a68549126e153c5f3854b180624e4389952308d659329b0c2a326c15d7e219879109a60ee40db97590a255d76b068432aeb31a8c3538586aeab02cc21c552d8a9615245cc54d98a9615342a48c02a8e7153c2a6854907ca2f9a913c549244e152c5cc52278a9e15241f28b829bbf003c01081129b5b169c33385869b4f00fc9894d7b808212a48a64d03891e37c267bc03d262533ae0b887e5198f203c2964cc18b92161a1f1c7f910a102062a7854b0102170c1f14c7d8a9a15245de8b1b067230222c4c59b0b11202ebab880b1831314613a87f68b1316246aa4c4b8a9e152cbaa42a98c420aa261cc4a5244d307e06f82c32a1130662a5854919ed116e2a5854d0c3e116a2c4c5891a5d30462a5854d0c3e1214608952d08b530462a585490d6e121429545898ae615c42b785890ad6151c1e683c71a0630646288dad182233f4abe8051007632d46f0971b183e0e948c08481091e331c9138df1007a03ac27e8025016e071c0c3924c983f01442b985710f9a1f548ad878b2eae370c60f8cc7007a03ac1f48024983f528c6474c198ade15ac2a5854918fa307c61c803b196a312ca1d84d318320f0c24a9181002a1f4490b880f093233dc62a4cb58a96153465a4c7d8a9615346608ceb007631f46d38cb58912187cbac885898fb00ec2b7858918fa09dc6bd8c3728e6120424784951b4636c46ef8cb499ef1adc2954cc18ad651b4269975d19ee5d7c24a8cc10b725362bafc03b0ad651b4269805110b21f543c58c891866528c112921519815d762c4854b0a9a122430f845b0e7e1f441d291f52eb700ec6324d038b2e16242b5854b0a9a36cc6818c591bea51b401d84d31bce122430f83a52eb3498c22d57578a9e152c2df83daaeab01fc1ee575382e214b2ba8c3dd1017456c405574f8c460aaab7cc5432df15d363998386ae9716fc1f057498bf214942229332ae8f149c1a092c8ae8b1cac2ae47cb83ba1f2aba1c6490c9a548aba0c3710cca1c8ab9fc72d2e2d3a3e7478222ae7b257403289b4ae7701a4033894cae7319ac274539b86364e6ab9bc631057150be2c9942eae6b0ebc5f64a6f875e29ba317c6330c5e1c8ab99c6670e4618cc27557318b560882b97c6290c4e1c8ab96c1cd068602440be56258d465892b95c6a10659)) (q (ReplayFast.packedGroup 6 0x571e6f58d6e987b1654ae347ab8b221884aea87ab10a630f2a16d5c7091250b2bfec66505cd5fee8c493daaff3055c19253e983d2163c2df93e903fd313e2ca8c4eaf871cd48e6544faf86513abfbd7ed0032004403a57f5a2fe142abf9c5710af216ea9f5c72727d55fc639a8386afdf12ec20857ed872e0e64b6757eb8b2a07ea91ec7110e0e1a42105c5a304151d163a282089eb748f487d8f5b09164472bf4c0912eb95f9e229966eaf7f5efc473801103c600649f6807523415f96277946709d55efebe797bf0a2a21ec47489050bf252d447e53f38e6a4fcabf1c1d326795f860f093ecafbf242447a87250bc20d0c3bb531786a64c5a442c87d1bf22212bdfd7cf072e0e6cbdf57dd83c24f9abedc70707155f6634b92b2afaf17e497545fd8bfa4c2abeac23d23855f4e19d9410afa3076c0648757103a4b42be7c60907320e6c05e843aae4f446c87b8489224146ae39793f523565c9a378c0bd0de1350e2c88d42af9b0bf41c357cb85fa199417481ad07195f2633282e70b5604b2be3c63308ed5f1689d937aaf870d04a20544fa89e5102be0d35326f652a2bdfc45508155ef65b58b7917460cd43e557bb8e46140cbd857b98db21b3439157b783c60e32bdac1d703ba281abd9c35d050d5ec6317847cab4b569418e91eaaf5f3594208524986964922bd6d30d25a559ee0af967aaf57074428d9234a567149c0e892b2a8db16c4331946caf53174c18d8262af4f01449e857a58a0613129b9c53126e55e8e2e285c70e455e862ce862b0ca95e7e2f885eb0b0d599e8fe85870b964582af7d5fb13d92f4e53a8bd317fa57bc6004bc58b8a172c9474a87acce2a1c52e834117892a1e1998a86af3b57fc07a9178af372d6c4f682f316f15e66095978cacdb198cb3643f1816e0fc2bcbc6490c9a161abcac351240144fe399913eaf273c042448f0c878b16c433183c4a69f47d401a934eaf2314f4263578f8cca0bb2bc6c66309cd5e262e59788af1709f49d85789a9c60974041829e87e30fc43c8578781620a7abc2c1d10a361572bc1c44b2bca206c3ed9782a3671cac22591b2af07112c1e9578190d63e141398ece92b75e044ad806912955e060338065136557fe33795feaeff13e4b44577d84a21aa4196576f89465dbabbdc0cf23095de6210958eaeef0884907805322c15dd601e94b0aee7013c11b8074aee3187ca17576f8c5613e423e576d841a0a7abb5c333252d5da61798cc4aecf053419d817c8eef14843bb532f889e4cbab49d69323155d962b6857d0ca95c96247955ea87f062ca1f4ca9858632a2103c0db03d6188406f88250e6e081ca8452e58f8e1ef422485f9014e4b943e288412e4a176420753258aa64c92bb1c631057d5d8624080792e010c360a6830ca8a7187c070945288db0574236850ca92f458c08b548d8b265232a3dd37d06521a9432a40cb81c251ec2b19496818b03140cc80caaebf0da40918778a4df0764053926f2a394cfe2ae933f09ed1ece1999297029a1eca941c3eb25055d7605280c6ae9f0d4cba65715ab1e4e22adac81f2bc9181e058957b22c2071c30395b4a637114498d570f8e6a5d7ab2bc25b0106595ab70c203014a17ec43492dd01915a9611382291c9d5a2eb708fd4ac3717ec8efc72b25a211448ef531d8e564b44228931ca5bf073496f549f8b1e527a79cd0931e714d0eb448df8828b05140ea9342abab038cba754478b6e16e42c350bb88165c542094093806607fca2380929e77425485d848b1e75527e0198277293d54d60f9970eaa5b0dc409495d52a43199417454fb806205bc04d409981321e22580cb0105e6273aa79c01b00160442a3ac27d28ad4e1e8b19554a6d307540ec8950a6cf0c84a9a441f8bfe107a9b2d68b0dd14d8617882031fa94d66b528e9102e63afa85fc1c5036642fa0f6c1ed00fa1cda3bec1eb0ef94b3e2a985550b1142fe06b855513253e8611b94f29a871224aaf92472da933062c994fb2da932b6070848d1777187c230493f82ba03da49ed413017a563a49cc52703a24e1a49bd2d123565ac2497c51d10dd201603281408fff198c27146d5900a1ffa313c6510c96161a2d0c3730c0e1c8a2c4c5a9077905860b0947487df0fbc49944d99b1236142488cac88135d64660851087df5d8421e83ef2a5a102426c93690daa14c432a44639506113c4ab438583c60e12204d52d09b218ac1f7870b0e0e10f41f284331f421e421f7c4d9087a24dc1f7862b0c4e1024a9693610d06139a204c54b0a920f945cc43ef88c6136420483ef095e15245c643efaec210f449b85890b42102423185470a922eec1f745a1873a0e6c1cc975c87df548ca908d432eb2161c1f78791038642fc3914589881224dc23184d90a96151c2a4843d127e2fdc49e84a3095e16241dc97612a46161c33184e7037a06fc3c885d10e451026a96893708c613642a4843d07ca4b3c9ac839d0c5611941dc892f12724d9c35397590b421674204493989b218042cc9132926f586c23185490a9a2fcc49b89390a96300c26c843d2ec658941f292cf094e10242ce952326ca5932bb1c54b0a92153460183e50a9615242a68c03087a16a49ac575f85fa544ab26d7590b0e0fbc288561b8a9a15242318bf30a9614c4601535f82c61aac194446388c65d8a6f0c5a928d9118e6f084630a96) (q (ReplayFast.packedGroup 6 0x585447a830b088e2222137c8cb04de0b32167c51b25090b36b0a887884df242445788cb04de238c0f981f1053206bc9f6426f91f202fc2a488cb11b607c40f9872f04de1edc18388fd251a0b3ca0a82990e3217dc04f939f059a242a183c26f03ea07cc80983071ff11ede182837503e622f4197833511e21edc4a348bda82a1c649cf89132b0a0bcc44d426f919623e413781f503e207cca0a82990e26593c48d430b91b624a2137c72f11b607d41379285251a0b3c48b8163124a146c28c88a926fa24aa167c51525c909be46d832f11d2245c1379697117909be0f982cf23e209bc13a8f6c859f07cc13682731ed90b361b481f503e207cc39681d920263fe47ed830906160b3416791fa921b5cac1ac49098ae615eca494905814e4a4247ac8cb11b6241447a8886920b232c46d84510892249a47ed2c9250a23d622288828c1f149c942437b8c1e49f41bd48ad915a250a478c8c712420cc448d48e983ea07cc1928327036e1c4ca9a48e7866a5c1a46fc2f72e41236e05e86092a69234e2b981f10af616ec347823a88b3197422c48d18bb23dba467d0071dcd22fe0f993b891731764b2f48b183ea07cc1a597f88f6f17cc140413f83a6018c09f4579864a06acbed832682c7058c2bc4701875e1c023cdc30100ed09ee0a88699062209ec3cd87b6914f16ac11b9224914b077422285f9073522762769718912b27b42f089ee910b19cc33f872290fb2e34228897a8efb168c3be487b8a3e14a42928c0c8f5f4d6491f47ab86762dea3c7cee721c205c47a0458383a2073c0e6898a8af307d40f986ab065915c65c883411499032e0b780ca873b04f472e439b8e5a52da02ec20f00b90e66008864b0ca25032008c0112fe50e5e396933480230e643478397002240741ce9025044a1a0c81691e70f1e3dca1ccd7f72fda004411c9026857f0c04ba7412783be59fa082c5ff024d02a6397810480470f24618401f846e16ea008c895003e02a41778583004615e415e82bf0cca0044bdf88e727de04b2008c2ef0b0602a401182bd057e54840de8011003e075447e88df120a0e641cd8571087a1114b3788e88ae34b6c199956711490afe00f82bf27de15c200cd1dd06fd0046008801900ea007c177927911ce0bcc05482370b06008c15e97fd11b515c62b888e6857f22c417a88da851b024411f8eb082975a94b45401fafe602a417785830046007cbdf82f302960a34c0b414baf7e5f3c1cc839d057e22143d598071bf2029c0a547abaf7e5f3c491926912750afebdf97cf057e243443e8443075e49bc48a42bf8b06008c146c20d0519007e15f801f0032004403897ed0d060b04054858300460e5c1ce82bd1c9a396c72987ab1cc51e3e30f942c8f07168c070877c8ef71fc496e88688dab1ebc3c14659960a4fd22bfc7130dd50afe032887a851b0af4bfe401f90f6233c0e980a9051a239c46d8123003215e411180230b060afc008807100ca1cd400f857f04c6234c17786590daa544c1a888df047e22e236ac0a505de1b5446f88a52e9e053447e89090e4e5a4236ac6d5114e22fc0488e050586382236ac0a5072e0e6411f889d029a1dec6108e3d0daa38ea3bdc0a5072e0e641618e671cca30ac36ac3c70ef5196672282c31c6d0a36179981710fa234414687f1089e2452146c757103a4fd4488414baf9e243448a887d03aa1cb422489112c6a20743ab9817019102a647a82f311b602a447a82f705de052c43d88b12fce0e641ce8df911e223a4146820d120a08ec02f83af24fe1104986428d91d20e641ce8df911e2075446788fd0e5e58fa0a5c0a911ea052c20a8399073a37e447889050daa1cb42249619253d052e05488f505de19641ce839b10ba0e646fc893503aa0d9446788f111d20494146814b036e1d0421a87510f1d0a3614681bd2fbe08047ec87a1103e241496888fc8f1f10f43c74fd9b01e0a3a146c399073610ec48285f70e261cb47ec87a10f8e0a34b83823d065e0caa7ecc39b073210d421e87590f1f01943f84659af9e23a2054c0a911ea15c617988da815319941cc839d1bf223d417b97ff2f9e068c17785830ae20e5c47888b111d208349ab80a92e1608ec02f83af088256547ec8f792082196401d85950f1d5ffebff80a5119d5ffe43d88cf01565f9c47448f585de239c39a88f5070d5f7e33282ea91eb0bbc4738735303a22941ce839b10ba239c17798190e6a60741a297df073a0e6c42e83991bf2239cc0c87352f7e242447a88cf11e204948db97ff03c623f443d8727014a57dabefc8a511b6072c17a88b111724fbc43d890501225f7ac0ec3472a25606e39a8345070d606647383492e9920ae1b5882a925f1c4437546d5920a17e4474445988b21b54497445988b257f2309c4510c25605e032887c8a83150426258158fe6212cb6a48d386ce0dac46958138e6655fac08c1df2af14c760ed931cb01f17ec482580d9fde3dcc1348ebcaedb02c4bb6563f8bfe58fac05c43f24ed030e3a880c2926b15342a58934afcf0e641cd97e6b0130cec91b580787320e744868df9124522161cc839d110920ae2ff882a8d7f1afc40c5805850e0a0c1a28262b0071cb430a5801888a17e47f456e180c65b82bffc36506d65efc4674d8181223602bc9cf811ff609a476555d583761c8aae3c03b0b2a571a775d7931dd5) (ReplayFast.packedGroup 6 0x220c0f388b500de235c1018fd11ebe09a4754406f83ea07c4aff81e7116a220c1378879044a16140fa8021002e07c40f9800f00de22440318e4d1c5a390c71c81f7122208fc120820519c6058c23f8e5a83cf079c145844711ad0a2e441826f10f2089400b81f1001e080c037889100c638e20f3c1e7120e220c1378879044a0c1c19781f111c6076439497070f8e1efc15488dd05160b0418193608517079c483888304de21e4052822506d607d400b81f1001e235caff88ed0a9a0b34439828b2832195c176811d035201bc448830900c63932439c883044a005c0f9800f117e3da2166c1f103ea235caff88ed0a9a09bc052836b03e63f447e983090e82047493442a982c622c4479887f1141079e0f382cd055221e2166c30706ae2282154c1e710ea0c1c450835511f2238a0f3c88b110609bc43c8873060e07d40f381f103e622d416693ab01220a3437081f71d623aa475d8ed10482080c102862119a20aa2441c879110621d418381f3115e22d448388f911c60d241aa89111142024475848f992021cbc47c490186ea22d4183832f2e0e1f1c3df87750f62240445083590122058c479951111f1240645a826f060e0d3c46e93b725da23ca457c883120e222e2f9965e910721e4457890111f21144357888b03b607640e6888324c9222e4458900a5ef02449d3488b8e4a222c40f93f111f1222e183832f0f8e4a4c44588e2a4cb074c44b51718d3e56b248cc6630d2122e60e6809124c922ae0328e4e915307c4443488b802e003c18080712c71221e342823a910722ac4a1488183b6031a43bc72b0c29217e290885e90eb21dc43a844d10ea5a0c43b487f8a420c1c19788b925ed21de43a8883087e221a43ac875120223e4137872b0bf6251494f48759152240447c830704de220c445891911020d541a9834910ea21dc43f81d1047e4c7cada87a0915321e447c81db120209bc48c88a9123b17ec97548a9915209bc461c5270bf652d2454c5e104de17ec052872b11524a7c2ed85e103b6207c3ac87bd27ee03240638029250201fc8b848a9860e22a448e8351118556de3e38945903e4b4248cd5b711f122ae183826f128a22ac1a8834712322312aeac76f2e59571e393855eab6f0c1cac4c32f2d5d24668ab8918aa8f1674b21553f8a7205648a255378b321952a9ac5970be9016602c953ea5331cac94c52c781224b1aa91d331031d544e0ef853f2a134cdc0c754b78112175412f549381760092930c33d2509460e2a88537023648bc391485f829e49848c1885ea91b504c21b958ea67f053c0e8933ea4b311440ed9258a8bb138c9c48667057511860708460a89f2ca45b78b51083e2dcaa23d6932b1e56a2a16c4a52439030e053812500ca1c040615415808203ac2548116a14f16ac0f885990cfa046cb9785d30b0d007e2d5801e8b5b16b485340118022599aa06c0112f2d5006008979ea6ff00449bf53f58022511a313c0110c4d10260088408a6cb00449b253eb802259329dfc0112eb136b60088dac82c300440b052438022490a99bc011266d19860088660a5af004496b53a980225d0a9d2c0112cf91e9e00887a6a73f0044adb4121802204829c8c0112a454e36008938ca6d30044aa3535d80224d729acc01128014d1e008940ca68b00449df51fd802247f2998c011268d464e008919290c3004443050ff802243fa8dfc011237d45960089164a28300448a051438022450a89ac0112269009600880248b0f00442c353238a7e4e42085c66509da042a986c63309f611fa972c0110236174c3134ce9985e33a431e52dd806e4b6e310942e8e7b1cf4a8452b5875e5eb2955c34b0221051e0ea8146a4df06e4aea526983ea07c4bc7494783a2251a49ac56f126948fe0e893ea91cf1ca4473405d80d6017291ac4832b8d48b62fd9802a44b0dd4a2751b383ae46ca8f8c0372d7d477634f969c926f077449b504183b25cfa803c0a7255520c6ac48830924b161449249238cbe248a159c58505653f6601d97ea9eab13b4b364f418e5e5a32773c7352f99399ea9b8cd69ccb1a7cb084e3d8066523271dc5912e4938de0ee93689c0b0764b584a2982ba28a26edc72f2d713766298962487e318041f84cbd87de32f269dc3ef1a75364e1f78d92988b0fbc6224dd587de3762687c3ef1a1d35861f78d6099e70fbc6794c8387de320a6e7c3ef1bb536e61f78db89b4b0fbc6e74c3187de3692615c3ef1ba93086018922c960b074491a49478e4e4d1249dc5852cb924d62bb96509257072cb11411f83de047a494c03328b91bde0e586f69063173c41849258cd25992491c5772c39246e2fc95ec922f113495a42b38cd20aca48ac14b1ebe3dcc1158e2c922309bc46e823f116922fe11480731c850c1eb4b88b5060e22fa485c1512751242605987909197080c71c48bd9d62099c74c4307860e232c8eb81f503e6232c8da88dd11c60cc445e4307860e232c2f996e3060f22d40fa81f3119646d418388be91fb07d40f882ff2ff923d67aa891f03ae225a478d3a50ab923a63e387bd2645236e01a944a888f07d40f88446919715cc2c096970bea22d40f98ff0917b5a5c45a488986025fc23dbc1e12661111e17e97fc861715cc2bd85ba84df232c0f881f32af609ba183c8b511ba0cdc45042cd83e63dba137c8cb11b6115446588f904de))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c31e88510e9a22844168cbb099a0fd46508c63109e32fa450c61b0c3e21e41558481188213346118ce9182920b65f4813d1aea13341fa8d1d18ea213c6bb47779b06317c669471f8b820aac6a28879004612d42598be919561c5435b8d83027a334a38acccf027a35fa2e0cd4510f2008c259870d0e2a145437381b3096a06ec2a885c08c37351443c8023096a2fa4155849b09664b3c28a87150e1a154c2aa8da9198635e4626813d0c361c7c3738a15075e288238fcd4510f2008c25a849b19862fa46bc82ab189a04f40d98515038a06ec201818f1916034c6e881710182252230dcd4510f2008c25a849b19862fa46bc82ab189a04f40d985150376154435785c1831e2892155cd4510f2008c24d82ab19f21c7c155c8791a8a008c1d49773093612d425992cf17d212042e08d711b6e32dc6d48d0d006e0aac1138cc08b8321e401183a92ee61ddc41688a10556170430d48a1806e2fa46a288790046126c25984811af237b46888de90b26089c35b81fd0f0e20e4323482d8eee00dc43c8d4500460ea4bb9849b096a12cc5f48515036606ec2aa85d907fa100c30d818f1af237b46888c8b1b7e37442c9822702e201fc20b81fd14da1e24226874d01291dde43c8d4500460ea4bb9849b096a12cc6618777105917061f18d4510f2008c259870d0e2a14542ec86e7114234942e092a3192d228607088790902155430f950b227a212c3f98bbb08be146c47143e39a8a21e401184b30e1a1c5428a85d90dce12d496785530aa215542798bed180a0ebc6db8cb70c3e55841f1913c8e3f351443c802309661c3438a85150c36176437382ab1a8a21e401184b5259e14540d981bb19da063c4508a6e8c370aac011861b07fa1c7c67882ab0e3e20ac011840319e920ae27980230366100c0e285510aaa035c4c7477785561c7c0118d4510f212d464e471f8046100c1fe8d4510f212d425992cf09021c7c65b8cd318c632fc65d8593082e13cc03f96d522ba0f7238fc5150376351443c8023096a06cc0c7840307fa12cc967871f02e2542c6db8dcd14d6377238fc8790902325c640861f0b266054ab0461b8556351443c8023096a12cc6ff8ccf1a0a542c0b88c948a8f456c3f994a08557351443c80230a2a06ec25a81b3031e15440b140239a8a2fa443c8481004612dc24f82ab1ada365c6d0861f0c36339c2c9864310a61e2c63d803303fa08942a3461d805a08b4660461b855630d46a28879004612dc6d0849f1b2e187c5f48d6d0902339c0168593045a54120b1c1630a4e146452842ab8556008c30d88dd0b2221e4240864310a21f4c71d8c668c37351443c84b71a0d0aae43c84810b2a310c1558225045a309c2a3cd4510f2008c25b803d296223ca155c0231a8a21e425b8be91b06127c6bc861f090221fc670402399a22fa443c851519aa1314a5f8d310046306c1558d831ab2215463a42ab983600e40e08be90e3652fc17488a710f212042a38d691a2a0b0c15583a50b2a341a155c0df0aa615443e6878d01b6082c15582250c32402c23f454783822fa438d94bf05d2229c43c84810aa615442c891810fa220e42a380dd08fe1864321454790f212048c087d110721f543b1859100721c7c0e285470aa215544588109026e04ec0b8816b02e6190c323829f0c3a186c35986b7247e1ddc5a5882b17d5306ea5f88790902334c6538591290e578464e40239a6221e428a8cd5098a334401183c91835008e5f48023297e338c06f83c91859338e6718d0098bf04f462f4d0190f212046168d69027a22c2671c8790902338c66ec62119b9338e1e48c5e99bb1644925918084d709ac2f24cd58d063512668d2cf19da4b3c6c68879090216546218be91a8a4b3c6b888790a2a07042a9871b0aa20894113822d1a1a30ec34188a7009e0ba490a94bc91e7336c685822711e522fe143828304a20d7206cc1c50366155466880d9117d33460d981c50aaa52e2664c03d022132ae62f86b718b529ee2d585ba94df154c2aa8a6f14f531ae1f98d9097d31a3c6a24a3390f212cc6a249ab82e226aa488c5191465241e2e586e104fa17d2480c033285d23e657b8af90a322bf2479c8790902479c66d8c431a6123b6ba58005177521ce2c994ca905b21e44168ccf096a37da416c879072207a438687150a2a1b9c2a985510aaa163c43984b50936334c64f8cc30d6e168c30f882d2e6a3012416ccc309e632ec266882d194121ce38687150a2a1b9c6fd83910aa2155435b8d131992168ca568de30c3e23b4b9a8873099a3484416c82d0b824652476c5530aa215546028c0917d221cc21f83f51bad238e1d78bf091bb187c3108cf9297e337246bc621227922fe4c98d3c9163460401c9122915f374c61e48a19a023272309c5f9088a1cac940915f0c25224628e8b9891170ebc5c948838a322e2a43fc5912496578243cd4c11a8920b64168879099a348c682827119a921e66e5827710f120b664a8c67191609ac2798c6a8c4b1894416487999e213cc67c487599561a3c66448739b8a13cc6f146578d6e533227fc1dd2dd9139630f86211b2e52fc6ae44478a7a193c91740c383a6030a184c4ff2f490b3639392e885531974afe428b8bce17b43304241a8264e22102c13d28a507de070848b08bd079ea2e812b09c9058e5298521173101be0f981f104de) (ReplayFast.packedGroup 6 0x508a65dc31d00ee3c9c9e8801728460c7427281c4996f3dac14f4cb1863a419a12dc26525c6096c655cec71efa09a47fc4ca7a80a132a650d60515f1325631882ba950f2a1cb3a922528821cac64a444199421104a804ca1970a112c5c14c9f80664b6a64ec94113ea0bdc22595b2992f17441f945078a0e49ba642c2310701315e03f81710062026ca4e800298834efc2884a958646098a18ec31d00ed209e34f81648ebb41e49ee8ecb20ba41dc7c0907b006633ea18ec3f5080610049e8804f008a55f4a118481017e0c74259945f09361d7482a907120fa3b3482f8fdf20fe3cb43c1c3910f051d764138f3120ea418c768854781c205c401885470eba0422413c82720ae3b3c7f090611e5e41cc1c881eb00fe03840188c571881209e2c586b70c8e212c428915b0fe61d843a688271d8a3a44764861f2ac1209e6108f251e5216fc6144569a5ea567a1d8d07920de41747ee90770ad241ea18ed3d1002e00fc02780151ed64dfc2cd85bb0aea508c02680cf07ea100c200804b07620c7425e86850c9e49e4413835b0f4a0d8a413c1930f5e32121d8c0cf00260a1c141826306de0c6438f431d817e005400983b106da49e439a871f0e2a0e2c18e95a506aa45c40b243b1802e013c00a937f0aea004c12f8f6f2afa013444e88270d163e0464b8a9511da0ec403e8ff6952b415c7f08a952055325e7548ec3152a3af2413c5a7104e1a42476c07f076115a60f58568904f15dc027804d002a0c0c1b893f910f21c7c19082bc8fc746b494d91c68ad3162c2df839309e6187c41385690fc61cfc47647838c3e162c03f80310b7e1e0a64acb7716e62dbc59481d12c7d322e7dc81711d3932169ee8a3892c7320437340738b36590401f896307ea114c21d80bb00e50f461d792cd2b260f42640c53d284531ee73b83c921a931d62258f4098e311340544c6b816e02b422a4c6783be1e9256dc1d700d25e0a566c4410e0251624b1d7552df925864b1844b08822584baa8aca92c72b6c4b1843f2eaa2b32631c5d503e6198262fc25502be4bfc8b04c5b8b2e5bca626c3132359311e02b8053038d07de30f81f6988300c40b8917c987730ec6208f57091e3d12620c483090a3d2a61dcf491eb930d635083490dd530b604281c6984f029c2fc932c984709f4b014c1b8b2600dca12945510a61e2cab14c15852643ba02cc59710c25bda011c02300b1301601190a68b5b008c2d64bed8046548a5f4c02325c9221601188849703008cb9b4b7f80465e8a5a5c0232f752c1e01197b094df008cbdc4a6b8046525a519c0232cad288601197628c0f008c30345a1804616824d5c023270d263e011952c920f008c58348f380465cca471c0232a6518be011862e91bb008cb9748b180463a3a445c0232d7521e6011974090eb008ca9d484f8046554a318c0230c6120ae01193b28f4b008c9e4477780464f4a39ec02326611c8e01193208e3f008c8ff429780460a5a38dc02324411c5601187a48e1b008c87f411b8046046a31ec02322d9186e01191648aab008c8b445538046458a2a8c0230e45071e01181c689cb077c9c6437d839e0ccc1be92388383198434841b3886e4ca206cc02300b20f02011c4e50366070401180d90aaa55f41e38cb6838306cc01180d90aa615442aa83c7295236bc3418db70b2212548c08cdd0fa2357c41c91c71b52187c32140239a7a18f40118cdb18e209dc6a8402389ca35140d980231a96070465f8683007237742c8849510f212646e8861f0eed13964278d448747187c3c141c1836607046a2884f0d0618f41d18c370046352c1fb8cf0874706cc2728c3718ce06ccacc83a289cb06cc64a8ccf1bfe0e8c266d34d23010e8e0d9807f006a155404b80bf08a907066a280d90d1e213c34185550aa652a40d983a3038236dc24a8cb68383355c24081b3071e03640e085530e3615442aa8495091221d46318cc3105652fc911847903de0ba42be80dd0036229c1f98c9f19760124161807f0e790f660278237256106ce0d983d90c3642fa1ecc1b307b2186c6eb43d98366008c4458d4a87634634019945a8367366c0118d4b0aa613bc2588cb10932365c070848101b253146c68715099a368427285510aaa1a3c0d98ce707620ebc1d981e90b2600dc5c086431096209439b85bd00f60f6463541b381b253146c6871f0aaa154c5bf843f01b2017c38681b307aa1f7440e8f41236e2dca450c5770ade16ea266ca330aa613342778d9a911712b4a60484f804653a46a542ad8c460ab2416c14f2f5520ae2a9855129e11dde65786428e3f154c2aa888b17051c561c783911b1918f601184051a95186e01184011a9517062ce8906899b008c6a584af0972366a1f1c2c105710aae00d8260838b00249b541bb89625552011c8790a2a07140d981bb0aa215546a28023096a0aac30d83e307fa100c0c780d30c7a13342e089931b76321427989aa899b18f428a81bb1a8a21e401184b503660f8c0c7840307fa186c15592cf1876310460a84cd188d18f66a28879004612d41f1840307fa186c65d882b197d170628a81bb1a8a21e401184b503660f8c0c7840307fa186c9678be9027a35c46ba8c751aee13360b88a6a87c70aac6a28879004612d45f485c107c61c5462d43e38c362fa46a28879004612cc25a82ab0b821ddc30f871f0902)) (q (ReplayFast.packedGroup 6 0xe8c207831d044a0384a52849b189a33ec003910f02e201143c48851281e3e247d988d71f61011601887610e9a55a2003c031072601fc0848fc503f21e243a68cbb017e001c06f9084800f07a40228006821301fc018817101361d2c3a6875f0f120424a0780df1f150386a1183a3090205ac25980e103d600c42508fc31f7e3eac7e0817119e907ae7628f051e0e3c0c6408e9e81c3508c1d1816b096612040f58ec5083203843c0884b281e3a94a4a8ea681c313cc070878d0fe62eec6b795611d5e3bcc769861904160c4c1f14419872a3c447518f0f1de23ab430f80370b464fa20f5c0e1072a508c240803f006207ac0fc87890ec21d34084817120be01fc65d9551017e0116022807083d700c40f58faf1f663ec40b8865683d700c4070839500fe151c7e68fcb1f4e3d9430f858b0b7e1df20b5d42301f2130431d848103d600dc0fc87890ec212e41ca80e1021205ac7ee8171220a304c887416b806e07e43c4876101c253dc09d81090f021fcc8ad8ec51e123c2c7778c8d233a13cca63816b0d6a1ac420c845c897300dc0fc87850f2a1e043c681e909423b147828f031dda3aac6438c89072646742c785bf0b46082410586b50d62178c41285fb05860b2431244a1806e07e43c4874d0ec255a40b8907083d73ef47508f631f4a12e40f58561094112e62b384a199a63eb47e287e9185107ae2d181eb09423eb42df8fc689430e54669877e8747120425c84a1080212b477c8031222e24047d68fbb1ec23e8c7da839307452406832861f1201334e01887630e9e1e2cab481f919a533ee7868ef51e123c2c6408ea099f313b4678c0ed0265334e0b88fc48caf162c32b4cbfafbe0134038401784ca005c220885a991718b49fa485b844a101c1fe84031f420264abe8c99197e101c20194230966126c6788cd3191605c488c885b222533c674e8eff10b63bda64cc3fd080e100ca118481197e12cc24d8c991d3a3bfc77b80372ee132661fe840708063264669c0310806508c2408cf12ad2026c3af807f0f0e07e46694cf18e961d343af8789021207e40708fb4997f3be488a91091f6e00c40b8807f193b51940fc4c998062322c07d817122163fac8818393182701fc0249550802f101c1fe8403000a0bbc7d0957d2846017c9e8801700960134bef889d1826264c2729517193259844a08c9d13ea0bc4bc18ca1887e2eaa609d3d1009a00141778fa12fbe100c02585d900be0e7c03b951712c70f543ed883f0c225e6a002cfa1013203e4a11957d0b36001411c93d1063a004c00b80150096013465b8cbf1826328427295170d0a33c40028239063a4f440258c131942545ca11801709ca3e8465b804d002633ec11c868506060a0c332868b2f52258c67c4cfb850e304a67cc23906060d74ad0828299e3101c1fe85f30d1e13042dd857708fe4a6c66ac35d29113286aa2800499031adcb5e4c13800a08e403b80050d1e166c7d0800504724f44026804b063a035c34281b1284632dc0098cc32afa32fc00a80991942101c640853107f63dbc34585bb109e47ac18290531ff6417460990669943166c07c84c10d1616ec2bb884f08fe140c34f96f7081d314e38b851081973fd482b4005800a08940658ce1204e0f46abe93d1009a32fc7d0804b196e004c18e9423007e017c1cf84ad0936103c77e85750b4e0fcc8cb94051aca0a0c5758af107a22bd2065d57d000a08949e8804d197e3e840258cb7002a004c18e8099284612042cd840707fa1e0c112901f18a6172c131978b253616ec2bb847f1ee600dc81490211d7a406c81284f30195314e7b980372046408475e8cfb1fde105ca25916f28f91e0e13293b1301900163c183fd07f602646298cf928460fd41eb8ce1090232846788f911db633540b3803719da0014a324cf199422be451c90b50a3633c267cccf90f060fec1fe83f52846597c14184cb0baa3404aae91b127e93406a11878307ea120404c8c5307f60ff414184cb09e2264c6784cfba05205c475e4cf9a846120404c8c530f060fd41fd83fd27a2004c77e857507e613c4678957d0b4a01dc05f896099e33e4485a8edb216e33b40b886b70f1220442974c99817e103cb6689608f071e0c6298099193233c47b94cf580fe16fca264cf1a04233c4201902299e300dc814902b0d6e4f848ce4c998f06314c04c94232afa407c64c902099db164cab14c999ee6105c2408593006e07f43c0878722b620e464c807f19d30f7c2b3864299331fcc2408ee11dbe126c76e861f19311e0e6298fa10132508cabe840709421004256878319d242747c78ed9293e4292674d0ab21863b7c20b93db0fd21e2c8f88f928f073f948548edb213e42dc3c190b0874701fc2df858b0745339e0f985d50c4d335666a8edb1f2242dc0b8949899c34f848154c53807e40b4629902699ab42d41fa90ac994f09947b78ca72409334e20183fd1f51308e2e58c22997700cca3c4099a84602642208cd2813332ec66a80bf046e0894abe94230802100c1fa8ce1097a3c4c7488f2f1e4a00cc13b8099186533866708f131d223cbc7928ce384ee23b2670c481096a12a41d84cdb8e3a1c3c348412f8cc604ba66ad42313261154669cf27096a419a668c627038105262df8148999f36b427543b1a0a63f742d183b09987097c2ba85ba9977110465d4cbf913a) (q (ReplayFast.packedGroup 6 0x292419f8a569de30cdc5244eef88f63d6a776c331067a291a76ec32b02b632541934edb86e2450401281c701e20bb276ccc81038d2ea656482f5175136a643a8da89da7048c0a349bd937a2b141798ab8956f2b0c1798ab68c4b1c7c3124ec98a4a148c51b4ec591e65ce42c34eb7824a051a5dcd01d204240a48079025246a3dca555cf7d1fb6089c8114a819d823ddc1348ff294bf145c540493f927e4532102c02b040917462e886ac94b32ee452f8a590672299a13ad01b1ee609d4815410595562a8454d8aaf020a2a9a75acadd2d5e2b22758cc6d1a9a09dc66b4eafae2a57fa065c0cb224a3ad41e496d294bf0cc419f8a5e97730cf41a1833717713aae83c82751f013aa67168f7907923dda133cd1704ce335a753c2671ff122f69dc88bd04e609b47b44ea588323c4a71cc26528ae38e2751d01b1d7a09cc7b94e9faf023dd475f827720793a3e33181329cd7419c82483c720a5390e80e9023078e407a71ccd17277631b26ffc0391e2537ee75d8277203137de2c796de9bdb074c4ab4de98cd20ba26f1c1bd22d60a7a6eec0852b0d0a6e1b9829f053618f405a939a9baf095c1898dd38cd20bb2685c8dd1a15374626f85509b9b36dc11d4dcb8b2e0db493c87350cf22dfc2fa86cf109e16ea6e2c5971afd36feb0589d29b7716442ca96291f9d341e19686a51a0d36de2d588b09b5f0a4c11d4da9815a4d126d0d7871b371c6438586908d531a9435493f49b2f54643864d918b525ce26c6c6a50659360e84c8e730792429218cc319146507de79b90b1217242448c0926303ed2ede11f8bb69aff2dfc2fa4d6f8ba635ba355c6ab2b5535e65bf86ac9aef17b42f386689aeb16042b985f49903004c6404d71a3164d4a6b7c31b04b935b631792169ad30fa43c84d5f8362070c0684d5d812229526accc470435355e38d88b08dbb1b4436e4d518cd215426a5c711062e0ba235ac0130d69351639888789a7b01048a74d3185e62aea692c71b04410f462ca83d083cf468c0f34d23892230ea690cc3b092a43f268ec5c70d4a161a35ac0090d693456992866b0b0d344e4bb894d05e625ca688c405098d343631c877708ce04ca685c62f0989341e35485869a0b4efcb1b4d018e6245c236ec6dd0aa133ee29e841099eb33d42488493213533d684b84952191339e2478f3c99a7125424990f6998716b41e0466d9e7a432424690bc8cd319b43348586996f4efc0b08510996317442a84ca1a262567a64cc54306b519d633a86810aa13236bc4829a990f172c2c34c81803604ca631c28904de0dcc2e5829310b5315e144826f06e609848a18318988720ac0c2817f0c49304e04294e286330c640e34bc58d9e1b6c2a8467b8cf61a342a84bbb8686282240ac8151ced2a1e7359087079242224b1ce0b1dae0f2476c493f895a103a480d13526b2022a46bca65066e2eda43ed5752ae1216e27285f4902b04f47a1477f8402159431882e116fe161a3bec13d14491d2e39886e88d6b005492146b189da4d4a32bc87d171d168e2cb85cb0b45189609981c68b4717d42b4c373052616ac2724561856a161a272c6610e1912e6b18936887a3124462141f9889a2dda0f5c0e9004905ae35b86bd207d04ee02592f0813325ec4a6810312a5001e0ef8157031d00160b581f927de01ac0f58007000a026407c9423007e017c1cf844102760f447b7978103e6544cb578b8314a62e7c2fc96b687a30e7c57d89c30e5a15a457c413b93c22de45bb813b07aa4bccaf241f9a84605ac4c9957d03d608947d0809907a211540fc44b3a77e325a1e8c1eb08aa0f8a0fcc48103f20f42250c57d057111767c3912f210110667bd8f831efe151c74c43e39ffe41aa1e8d06b1efa41a47638c3302e20c76022878884b7450c275420b82c2143a0f5c20b0bce07ac0378407080605ac00282ef1f42508c2cd803f132616dc313866127ea46fca01881509364614038885b0c72012c655831304b5082e0f583fd080e100c0b58225000e3e8404c9423090255f42cd85f50b96264c655906920b63b1c64c8c5683d705ac9f7840302d6101c00380051f42026407c957d284655740f585e72e3a082c18e43a38362070c06b431d85de166c2db86270cc24fd439891bf0d22205424d83590c720dbc18996c90c61082e0f981f5121a0c1a0f5c59b03d616042fa41ebac5655742cd84e50bea2f142208363113a5bdc2fa85cb06562a1c105416b800a0bbc7d0957d0b36017c1cf93d1063a01340f58077017e49e4bef816a841732ac3c78a3882d717640b5896283d707ac00282ef00ee49e418e93d1017e166c7d0957d009a5f7c0b5d64102d507ae18e81eb20cd07e61fd83a283d7001c18e859b27a2004c7d0804b196e330c75b800505de0f420b5c94112c205764fa82f108963282084c40f01120a0a070d3bf0a15001e2208006802f0a7c1314007802e099400282ef1f42026407c94230b3600fc14182872cbe001c1fd84cb18c6022496b810901c212cc24d940507a235940ae937f0e2618e48fe415d82ba24fc8d881bd268d0426189939681c3005c141800709960fecb2f8fa1013203e4a11803f01c2129c67394050b4a359414f937f037a24fa070c007002e0a0c26594232cbe17541fd809901f2130423593f51961001e00b8287050609940028fa10132508c240957d007e) (ReplayFast.packedGroup 6 0x1eda5f6c17f17d917464ae8ab108a22aba120c30308821a3c2e886850d1605741f2866500ee5bc49e5900b2aba58ac84e83712f4e3784b7996d72db25e342cb871504822c1a2e8c0731cd50906209853d0ba20c141208743863e1d0a120d6d9225e0904762926d06363a7a5d2c2651749453ea958f2aa27b325caa48878a13b0dc484e513189f211e2897d02f21ef00e401a8e9082bb43dc88c815ca2472acc4a38a2ca23301dc3479278a1ff0db4b15955d03c654c42204aab8b7616acbef8aab283d390e0ef92489283402c88c807682bb057487a840c82bb43dc721868300ee58ac805868f0b2e5b34b7985bb121201cc2bb85ab2fbe0aec20581bb02ba41147938f7d20da404c24a8c1a82bb25040ae90fe9c8743dc03b80bf0d1e408c7b98ebd204200cc7218ce120565c8c20a84172afa407a721d0f70d1e165cb7980731c85446690a8875199144565c68b8f25aa2dc284ed4db213a0bb2889c04f2bc6443e43c8d24a21709241ae50f7a1ea43da884c8a706063682882c59714f543de87b8e6aa2071c345e28306a1ef43dcb79509d807a4274a7550ffaf3626e422289bca1fb0d0c19e8b7aa1ef165c20650f5af4e01ca879c0e92d453fd639a86651fe942c67dd82bc827f1d9c09f4969a16225a285fc3710cca2dfa762d1e7217d185e30b8ec49ea31cc43754d5186e2354277dd0e11df605bc7a849f985ee0bc44fc5097af8a4ef2784cf0902de3d62698d2171eb533766988ba88a13125466e45018aa23d5c8f585090a01402612690088a0314042084f05a4da481437848eda03a3af401a902b0b1a01dc05f900b19c23efc7b9848103fe23b43c490210e9a00040b38f051e3a425c24a8171205a5dbc8145019807640622b6c5750ada16ea872d0792092163476580351a8201dc05f900b1f024f740ff8c3711da1e24240905d0e9a00040b38f052db23cac33e867109162d2c83750df8e26126c1d3850f0c724e4426550b78e420fdc2a290b72c19436e2a897872f51258621e89608647098c1b7855106463d5a86ac1571ebd42fe7e38c37074a3e1ca438f70951f274454750bd9e4e124c8364dfba3ce158422e8fcd23021f4441c94251bf63dc285bc4d709fa3d5a85ac0512ad542ceb6c93dd1e894266b80909923a142c658b8451163142b69ac9516a15310e4853c719214b1c4c31c9390a1472c44a708b20974b52dc7b74ab78baa104255ac483223911ae23580e0937326e455a82f31581213629389a88e931d2442649f3956e27cc5d282f513c9427e2cf83aaa13b077c39e5099a8de16b4269930ca02b5094321861f2029425e80e8f1d09164092848d07b2092123c83b50899c722f1445e50858ade17d2830d3910871414e8fe829ea05f3b040188f20a03300d474c50119f0e3a6442a8f70853b5074027941b01620a72804c2190b0d3ffe22989089df3409475e90212052151c78e4929a01224a477c42739f023b2c13990389ddf12047774ffb9d2e00c47504ff780fe3fda7fac2fd21653fce0d6818c9fd70cf49634205891a0812221c51b267d030e22180c287333f741cc40119fba00427e8c1d51fa13bb6776962e84d7163c1354fe58e5a5bd2410c49510413f8601a94ce926b15f449a4fdf9fba4d1a7aacfdd2325089e1138d2898bf07448e9407380e6001205ac0b518bd30d63998c34825704ac7aa4a298d4628a27eed61500dd1c6e100871a8b6716cc2a84d678396359a7edc48d28a53f4e0ab947a8c0f0dcc3034fd18bf65da26c0c33d1b013f3e24095ee9117171444547a783ea1e9a78ccf131e3209a47484eab9d5640e27e6cf77209a09dc76045619e263cbc13b8e9082b7056c2b04f47a1ee43ec2498f468e8741e48248ffb0e863b2a7e3d04f20223ddc96e8f209e6f424479b849521713d2e3168f4a9f8b2e845bb834114a53f0e5bb8de993d60bdc55742e59bd207c41724fc185063eec1314d23890e348c87a4fbfa03a30dc7b94fbb85060c4c1434fb98c6e572c8d64c1d806630727dac513285a31027d9c55b25ad39c684b90a3079239c27d8d0951cde0f248504faf8c5e139a7d6cb771f5727ac1798b589f530bcc5d64fa7869a098a7d2d40d0d211586183856106553e8e07881c69f4301a47374ab7956e26ea7c8d479106e463a113c565044e335a4f9c2f705e227ca7c7caaf2b0a2a925d4cba9141134c669889be9f172ddca948b689f130c041ae4f79a73e3d7a7bad0ef0026592a2b0c2510ac20ca23d5c7ab16bd3da64f0925116a13d96183824f06520ad489a4f61a286139a7afc08504c5348687e8d2121e630ea7aec777160d1afebd482828abb1c9c35f855c9eaf033c06681c69a2b34542a84f0f95fa3c3c57749478676251a7a5c62b01ed087e623821e9e933dd461b902e9e8b412461b8f809e530c5c47149a3934627126bcc1591af1319e1b18c6706b53c461b1901a96070cec5814f0f868228e2786c6831e17350408d4f078e261bb24e8c0a915f1268e4e88341134535e60dc926f02ae35e273bd0df1cee0f2c86a490d921a0d8a782c03d2016044a71fc22d044e38fa781c201043a1c6e2b2871a9dff001c1ad45d18aa22d2c31783090ba1090612095fe9dfb0c1c0c88193007a4cda0b0c1610a19314e0dc8c529def3d0c87390e51dd2436c2a3c4870a8d28be51796ea9deb06d404591409de7)))) (q (q (ReplayFast.packedGroup 6 0x38fa7a2ce3304563d8c6fdc59914f52a9e55389b51bf62572762c5e10c212a9e56e8aaf136a2ac40eb872b0896579440e884115621664b2085bb0c2a16a42fc8aa71cdf114cbaa4dfb80ca397266dc5fb2bb12b766fd8d9b19b639bc76290c52182336c91e971f21861adc39c85bb0b56213cb63873515be2b7496a8ac89db7166cb794ec5a47a366c76d8ec51bf53b6e4a0873510f23b6a762cd9b19b64f74737c56d0b2e17d42dd85a7178939ae058960e9bf739ac91e8f511cde37ec2b68ec49db7270c54582f515d539be91e8f512fe225042b695351d5539ae7358edb1cde3c2e4e1806915153b6e735856d247a3d44762d53504e939ae2b6923d1ea254d41c28eab128137fe27e82bc9bf7256c7374533896214ca6bcd3910865297e43d852314bd348e5b48335174115c62b88b709a4317ec59e4d118afa421251eca3d078501160b8804499932e3c629c39b16e12aae633835b15563bd261dc4452fad217e5298b9916ee217c5d04bed8e561c945ff4aab84aa450251ed1eb0b5927ce304967091db06d47f941838312060c0e348d79f8e3b1461b8dfe90ff199476d4847a77e143a35ac37109fa4e4a312c2bd2c62238a303c1732291140601284fd81da3e8a1f9ca3d11ae5b9a1d8cd211876124c69143158be60a0a184caa322462aba14ec351032506ee0c98a3882bb16745bf86c70be901d6141910b050d01ce9e58077053a00f4b78900b00ea52c408b8051009a1204184831500e606ec922889d2fbe1a2433b815d1a5a335c11388ae82bb0574229856d2016332406680cf007a01d402687a52de20c5421e871f02b205fc1f984110bb2165cb6685bb0d6a15dc1d882632912513c8448ae115f6270c7e88aea862b33241c2818b17d901ce14e803d00ea0144805811719925bc403b815d00e615b418a86510c96193c33e86270ce259046a083b1819a033c02687a50e3e35e4280431582ba0a7401e94b12016045c03a805106123324026856d00e65f7c03b80cd019e1e942408cdb22121c7c131817f117a3d12184c68f053a402c664815d00ee033c01e807506120db438f817f0e6a0e2a184c29d201633240ae8077019a033c01e8075009a1e9408b848100a252c4b7883030cca568c84e94d1235a060425f840307ea0ec214ed0f5062a1a0c03b815d08a60c5414e83090b3259042dd85772a6e3c2c364869f192e104218ac29d061201dc0ae845311da1894277831524f2181c8e8970109ae402c0ae8d11044e3d5c27e88a108f9181e89789f320563c748168ebd203a21643ea878b29463dca18ac30900ee057414e84530c4a13bca3388ed2016033c066868d06060db41c583151bf64744b80909909ae3d5c43f84fd030642dc1a48164862b0aec15b8c95062a58c418986068c4b23b4b6c862524f227cc8134625adb223b4805815d019e0334181836d0e6a0e2c4238625062a37ea423d6d9108d23b60ae837111da13bc0988f57155656a48c5958f1f7237e2555c37102ba23b427781311eae1994bdb80cf019a0bbc3468aab2bfe563c6fc8dfb10fe4034af182831ede428c57792d515f12aae1b88fb92b5e37e4ab59367198523b6bdb96d9155643944764aabadb22aaa423d57d03ce37ea14ecc530d06314c2ec830900ee057421e840508a639ac14e9279108e4124795849120ed0a760ae80cf0d020c0c1b6838b2a8e17048af829d2af539ae1848c5306e25b3408d867d11ba1b1c6b54c538bb20c240ae8077087a017c62984052e0239ac93c88469cd70bbc4f28b8d16aa573c5c7484793ca2e3c5b889f3108e1842629c15d061201dcbdb84052e022aa44f28b7105ee4452555d7b705de445243fc5071eb90c8e17b89e486130c8c341832302ba120443f91190d1e0c246fd88ed2346314c1fb84c486130c8c88c868f0d1221fc0ae848100ee114c6fd88ed18a60fdc89e83092e3e54fc5554c53882233ec29f8aab95560a1c7dd835c95570d8c74f894195de270c17b8a8a90ff0574191900b09da01dc06780cd0b2e1a3c34496cd0cee007c2dd97870aee0fe420284c50fc611fc28397c918a618923a1d29b23590c8e240807702ba5bc480589410ada2aac34285990cfa19c43278627003e5bccb20978708a621fc3a1964906463dbc7a247439aa25ff48bf91eb060a1d0a43fd739037e21fa6fdd12f1bf63b12688d41f11d92aae859894182ba165c2b68d110c9e17d413284811e8921fe3ff93cf0946104465883f28f073f847f742419ede0c4c74f415da1ea0574120911920cd0576120815d07c63df403b962b2aba34e482287830d06250483695bb1e4d0576120815d05de01dcb1585971555057612080772c56408caae90450f0609047be8d3902ba1a1c83689411e4e125443f8c370c42099481a8cab2936404a3c1d067048343d4735807707465574b1589410d0619dc344900b223209040ae84412a62077c3c1916307ca104c7df83d905d65e6c2258fc29f7f4ef484b97c126f649b4304952109da444c47186a10a891e0e9e5901d205a3c7424a88ed1f7e165c3c196f327792fb61b68cc903c22fb49005169929a27ac22889eca2cb17cc1418287069a3592872cb7113ca0bdc5544e6b82ba459473596d721c9459603b844122c7165cb6696f32ea943fe313940d0a89090603b90ff0481457eb1888dc99631734658515d86a2) (ReplayFast.packedGroup 6 0x2e6c5ba8b5713d23f44597486d9ffa21b482f4ebf9d7e3c7c819903b0a8e40da96ecf2b20f6124c83b421ba2761bc410d50bda17a41a2932cf2720d2416c763854720c93c5605b93910f21014e219843500a6592a6d5c02b1b553a5674a8031006e3a7274acf1500663a523c7d2650f1d030672f80c11d994b5e8388f2d091a41fa88dcf592242123488d5223a956056491152d59cc6397c2428e5a9cef1eac73b52cf9326419a966d35d04451c8e39192c7847201ca77ec4051df94a060c2817f0e3d433e00695c29f37433c4578f9aa4fb5a04227844b130149a67c18c4f209547c68228c4f1ef943661b782b69ad3009405b8d689eab3d5452a50c5a0b25c4c73147238be636d42cb90d30e461a3c34586792d8235048628b7f04fa114cac1957b0b5258f4b5a8dad0779431639185a92f8619e4345868f060e165c21e85d905de357cac1957504fe2dfc1fc840508a6500462094070b1259844918dad025e17dcb5a84570492217c8628fe92f793d5651f8a49134a3f445224e7b9eaa51da391ce7b0d1e1c8c1808cc598b65b3a391c6790d161a14347872304fa43641778d4116fe10148488d41087a01bc2ec8cc52d9e12fc62d96b50c5e4fd2789cf13186e3c8286cd26d08a9434e11a8a7a8e471c8c73dc68f2d8111fe25f926308fd374686990d9079239ea391c72318b636d634796ce8e470c0422a823526f617ac2f984050b2e01bc34786850d1616dc9fa96cf04fe11542138723097e119c3179437002636d2391c06f0e46064c8f8472380f23744903826303561c8a7aad26d1ea902e6b8880b9017a0efa2bcc57906561a9415d4f559eaa563c2b595b8a4cb05cc0ba8e94a4c759ac263510b945a2abc55997d91545431688590c4a49717ec5985249a35a131227dc62f09f5490e315862d0c9659ca91fc48100f243a2903c191240e3d7a91cd047209e1214825523583e6084414984e48303060408c4501840215940f98291041e092c280437d8e5a0df27b4d5852a563da2911d21d295615dc620522196e256145c64f55a4da563c7aa9703053147fe2b887ab064e0ec28f8d6d90ae240e28e9c1af0319467620280d48437504c10d957700a610ea3d5d2250f56510261ccc390aa102de05b94928aff1c2c2bf492f8e1224ba8cbc1d32dc1433686684e6a32b3ef42448fc899932dc466481d912f506060c38181038d3746005944898731c6c30544fb987213ec6e89118a327022c8a141ff8b2618fc0ff4cc592f62dc45968b8f03b233128bfd1bf0dd545b69c591370c6a4f1a8b1cb7716b22cc44f58fd1173d0c860e383211bfd44f68a082eca2471a7cbe34b81856e2e0415c84fd085658c288cc62f24392ad655a9726a22b45fcaa5488391062e42862cb8d149a149c2f98b90956b2ad424790c4956b2ad487d50bb8a2e148c5ce4bffa1e25ac25e8c709217529ce5e88a7306822ffa889c9df13de0cd44f04327a94e5a24193510ba216149429185f314ad442e52985290be62e82193c327064a18ccae54cc58bf63312884c1590a191476542851d14f937061fc8dc0a1771c4438c8d14885b102c21690ba810f03cc04350f1a4fa1842872c4772c623fba86bcba114a60cec5b450cd8e221c6438e8d14a18b121487850c394aa2e8c19d8b6a904f087438d86a10402159410e821b1ab21c6c0098015104d42de5518a2d06662a92510ca21154942ce5518aa515662abc851c3352d5d2886b578aae863f29cc04889948557174c18f82ab144142769df8512a133004ca714f6386824a1266ec1db25ed1c8e3918cdd1ec539e673c83c921ad425e8df86e8a1133f142268cf4985b020c6164f638e463d8a842d60f06312eee07488e293632eec4d889a697770cf45dd427b847e09ea82ac4d5169507e60fc8976a07f5abc7d542cd82460b3281ec06503b6495cacf49b1867e26c27f0c31f1fc13f5e81f903d0d6e40ea115cfd70456394279fc4ed1a164e1279ace5f20aa0f248254cf5ad0a25da673ccf51e6a339c79f4ef5837a3bd2806c6a106b13fce0e689509293076c0e889489223149c4884fafaffa0bc26d6cd910b0e36b47d74fef8c5e11da66ec2510b0d31ee5578ab3145a470c5514ba998f6433256ec59b284d0bc6178941e8dab005456e42f985f21b540fe49f9975227e466e4fe18ba61ab210fc71b043d16c6ac785b081a7101406944bd897a5fba5f4c1f317d13f1e9de899297d32fa45534fbf8aa2213c3054fb98c121bc405e970c873b409c1ce8f2a9f474a2c4224e7f9efa396411690228cd319a417545b1ab520ef473f85b105d53e8630480bd05413d8e98885869ebb16acbbb4e3f8986131c29891c69bf73e0c1168e5e95bb004c0b28c468c8f166c53d46419cc238b413b8e068237173c2e9811a8ac7191c2b1864085e32b744f082f113b92b7617b82f516a12a9e33e86710e1a2374a9b482d905a2a2c41689c31f4237ec4a082f5247a366c39a887915d520b65538add247a38fc55789b515621454395844b263217842ec8ab30e621ba42a1853d0a6e0cbc5168aa9155a040c4164f4588964cca71fcadd1b3648f48138aa727ca27ac28a89ed1cba112c98c822d04563edc44a8f631a8a100489d959695bb2a9c28a859915ba2abc6a096411562046c22593190d9217845594add9bf6409a553d02715ba2a9c6fdcf451bf6)) (q (ReplayFast.packedGroup 6 0x18c49fa4f87a09e313c7c34f078e163c1a7b6c07710593da62cb84e489f74b1c8248f811a823da462796c109025b3c342907b21221224837868b09f6520cab54f69a0923e046a082252da21a1483d8f69186e1224b67906f249e1a2c27d4f69a0923e048488c369e8700cc0fd4f198a86064a784cf19150222bc8088f8289d30ee42744a33ab0603440588a328d7f5b6c82640d985ba4cca008cf8320fa417c6718ecc800f035406c86790d162dfc34785b90b6e001c2298f5f0806560ca9a936101620044ab38079038a587c99240d981b2035220fc5430ddd036606c8287087a107c0ef82ff000e03e417795751d3e064428a8f6c883f03649f7800700f256c434782871de640e206cc2ff000e3c240ef951502fe55e42db868f0cf21a2cac180d501b25c6421e841f2df20d2c35f441fa21a3dbc20f4f09a7de001ca79807925ee0354aba8453046a16dc33c868b05064eac86d96130d7d3bae7ce91071dd53ba67de89eb03aa2dda6d4d5832aea077c6d4956690fb12c425a841090bf0d4414344c38ba6097a003c00727de16dc2dc868f0cf21a2c06a887d1dd2130c9a38d7e898710f418382ef212e3a7c7798f0921d22bcc26384c30a62145422b885f0f962bba784c401272d3ba67af828686fb0df49ef8f0886fb3d0c774817121cd001e9f7837d065e0bbc2db85b90d1e19e434580071ed217645e286e50bee4b7406a843d08065e445c68b7109fe2e3a7b4c6790d1e0bbc06a9575087a3da4200853d21fa1b727b4d145201a5c7a003c32f06c60d6c6bf81df2a7e545400381572af20354ac180d9080214fc21e910d2e323dbc8728f5b21d50df69f780d51ebe597c229843d2aea0cbc11a82ef0b6e16e417f86790d164eac35f83571b2e145429e938d24423da45bb89eb16d20df452953ab85063eec12782492efa182c86d46bf8506560c7c481df2ace6044b3b86bf0e294656ab39811015a46529d3c1cf039627829d1caf315de2bf49e08af8a72f4b9487353938b3e1c8a911c6db0d9e488a886cd6f106215427dec1d703ba2782476c8ed0f493c067808fbd19c644329c6cb790f962e7a9c3ca53020627aa1bec10306f937fe73296ff18811aee6ff82ec82d71aec0b59080a70b41f435c907e9fc318c47f08550a6ff00a40188e1ea6d733ec8b88c970dcd465672192b88dd31c2c38986e89f3b46547ce52a18b1e4a846194c139d3e304c45e526f8b5a0f0a35fc0ad0d7d43f6a8c96d90a2a43f254ac1dd12390216042926f0ba62a529b3d36717194d0e9a1918a9f3f101420197009b7736ec7cf536788962e3a9b2caa524562aba9b0c60b22054d667788af315f228e491d8aeea69b1b9c80686eea68f10149a2c307237e3d42585cb172d5e2c2a99fcef315f24b949158aeea66f2de49158b9ea6673d9c2a848358b1620d2998c64f2b614c96a1b96cea643449479a86b721893c3e22983bc9de73bcc7874fa18e460a0a150d35305423e84b34531faaea24320aec7110e0e057220fcaf115ea2bac20f8ae0a61b574457d46a796f221c45cf4261a80a481413086a70a154bfe1b6957523423562250cfbb09423f0255cca9d15aa2ae420f8aca93a3274457752f786c60d6429e86a12e3d40ce20182829c6f38dc81952f39c6e4bcc0e9898a953353f454c4ff383963fca97acaa5250a2aba979ce37206628127b0c8311edd11a600d84691ec1079e9c481e69293252445e426784ce34aa976c20d26f543f65b8887117193bce87e8ef2a447179c68a50d98392063cb304c95a1b232528f9c48f090641d2875cb0b2b0a2c5a78ccf191e250e3e1c7839121d5464ea9789a697cf15242a6854f17cd460e8f9835ca177464cb8c4f5f88061c8a2d0d40d0cc2168238dc71b04453bd689492ec82b7006c0ad826285ab048c16a45b3843a55dc8f585b29db3098c7af80831db1030606090689d4f045ca1a8ea6974f41c4244907e937359844de89b915622444c0045e98bd213924fac9f5174d22465518ab3066a2a92441cef52fbd14ce44190bb11222e82029c6f100a5039e0738532a0a73f748294a718e0e29c289fc7292e513ac61a4913e9c7338e475850b98b9e42e20f5c1f503d5321e0f98c869a1b06f46864fb5ad9a13926e5d3ef1b952b362fc8acc9ecb4efc7da432b9eca0caa62bcc5704bd15a60f88568920301b44804f298e62460a6ebc1f31bad322e0fa8c8a8eff07d43bf44098b3a1022769c30726c929c63898f2894bf0bcc769451d94e2297c28e4a15949a2dc419e9220941f1e44a9c488391062e32506d2fb186a534a4fdc8390ac527c6911856f2439116650a8a0b141e27c4506845913f52d162fc8b44a32706d40de9192a5e315fcade41739daa05d40b98e92a3f30a7c64681b72435091603e944b23f2091264ec03319394bb60aa92e2a5cf22f4972cafd1472149c57c52e3821e04340124efb8b9254d23c7c78f1df53cceae08afa9dab3ccc84681711da93a9e07284ea9293172cb1692fa85570aac2a848cf83ae2522078c2bb057203c4904426d84da3a9c4674ef19dda2d7c7788aeea1730a54b074f6d93862be49288aea9d3b0834ad4426d9d3a3db41368f98a06f58ec85c4217a746085c38c8fb2a067076c4bb44fb894a13ea46fc06325cd04fe396838111be1f0c0d1813e82ab05540454b578f2210d430283c293d3) (q (ReplayFast.packedGroup 6 0x1ac0368411011248a42659135096611d41054377887a48b4422881f1e81066600e845300e608dc11c95a9032e0824049801d087a4fbc7d6837703324fbcbcd872f087a1d1400c846f138d0dde03993ef1f5a1cbc21e82f306ee16043de88832f0e17dc00c876b10ed220e59b8ae30bf200623dec2f30e5e5abc91685fb2f021dae422928b15fd1606580842daf025aba1bbc43d0333562414340198e5a5e0400c41978126007421e807327de08dc11c819908a616040cb81d506ee289c50887450c2a21143de927f0e0228720cbc581003a01cc9f78453087a017c5e481970ed62f520cbc197033210b23b5c09300e64fbc2c0823704721c06ad48fac8b03007403993ef08a6082421e82372f6a07740eb872b0e8a27fc237d28b253d10b638087d924ed082600e843d00e616e49f785b7046e01b402f85d9041223d4b30812108a610141fc957d21b210b4bda81dd03ae1cac3a2860d13fe20fc3ed980b1402198c75384ed1246321c85d442d80e600749f7820908a6065c0cc85d9012610f411b82391f5a56a42168bdd17922f543088701107510b60cb819903aa0ddc5138a11159a2872104c5d90126007421e8073046e0824237842d0ed616023c6c27d29a518c6398828b0bce3e922c0c07327de5e6a216c46f012601cc9f7979b041217640398237085a576cbc3442d803a01cc9f785d90412114c216801d01261764104846f08a610f4179858125d511be10485d9003a01cc2dc93ef0b6e08dc035806d0472017c47e95a92fbe0474318872f0f1a220c2ec845308de5762441d7df023a10f465080f92fbe5ff4ad4840507f232dc5f78883238e321c31684c52bf51e369f785d92b525f7c08e86310e5e10f43c6888d88a656ccac5478d8bb210f43b5d2eb0e8b17dc2fd85f92f0e114c4eb4631887a1bd497586310bee17ecbc389d48deb10f45eb8453179656541d786f52b1518c621e95eb0bee5e1c229842c8413176400e80cf019a10f403985b927de16dc11b806b00da08e402f820906e223f4ad497fd10fe5f7c4c7811d0e8a1a0c34484ef217e4fd49b182b10c6217dc229840507f218942628883049603e4978832f0f1a2f7450286110ed605023c6d6ad173d1d160398237047256a4bfe88fd003a16e42db806b00da10141fc8cb71106471c643862d097e2ad45c64209812601cc9f78fac812700742298073047208dc2db85b9003a1d1411280bf2afa024c341888d1f261a0c85086830b7216dc11290950d0602fc7ec87810f121e343a68edf1a823f9c1048cbb17d20a248dc90aa911b3e4c80188990b2a4072049c01d00e608e411b85b70b721d1411280bf0126223403d8f73112e226460e8eb2911b02fc0398225111a033c0668f73112e226468d8eb3200a154c8839011226a059c2408dde913343e475e488d9ee6223444b90f91159225e2c98595213522368028f1b2b764002049c89700e622346dd81f3003a08e411b85b70b721d1406780cd087a4fbc035806d017e274444d889900f6094c044824b0c16104427284e702ce062c7b98093115b3b5c77295bb1d25226601285531131226e6398cdf1afa51fc6718d729133009411287771e7243a244bc88d003a01cc11c82370b6e16e43a2843d27de0a1c4e8488d80e6089411c82370b6e16e400e8745080a40323a2c073044a0994c068ce11c72534c80e8fd51d7a07cc64385cb051619242728453080a4d8481690b520520a2480f87451c75160648d85fb166d10b6aec891b1a41007600e844100e608e411b962b2fbe4fbc2168b771f56408a216c01d2c56110403993ef1dd208e411b97df0b025e6c2164581aada11be2fb85fb0bf25e1c595442d803a1104039823920450ad62e7825321b5096e24a88ae81af198c12d401d816601cc11b937b0b724fbc2db806b00da08e4aae962b0746035c0ef801d003600842c0888d2722366c216893b09da11bc15a81eb16ae131429e83ff19aa0fc2216c60100424e4438c801b0166035c0ef955d00e601ac03684ef278a11ccb6b90a5213a0ad40f58263085a10342a285f30dca474445e8af2911b01ccaae962b074602cc06b81df003a0084baa8de1025622342be84732f321a2403c8f9c911b24241f393f48b0300842dc86710cfa160448488dd19624fd22c0c02124864e42273c283050e093c1ae43f186c63a7c99f401d80e608e411b962b2fbe4fbc035806d00be007401281f307e20a0c7b788c51176223446388c102460bccae943f180e601b4035801d004a02cc06b81df039208e411b962b2fbe4fbc2ec83f107ca225c273858111360bcc489489784de247c44b8cdb12411606183832f09ce250c45692408227089408944e7860e0cbc13785fb2d590fc6039806d00d60074012830703ea16040f980b301ae077c11b955d26f64fbc20589090dca1c4ca9a832d19a9044e183832f03e602fc494811307e2297c44c844b11350fc648f844b1241044e487844b1225007605980d703be58ac03985b90b6e01ac0368239003a0fc4aab83e91ad219846f0840d081617dc273868328de13b428a811323a22e345268f45171d139e38586911a12139a494c9291f6d43a680e8c4f1ee5439e3ed83d4a0f742546278f92a023313c2c9900121f23b5a806d01d1ee640a48168fbd891e313a76cc7130e2e0c6c31a97872ffa3b627cec02101ee) (ReplayFast.packedGroup 6 0x3d431b84d30936485a33ac59d2dee56f433a45898032369a23cc0eb2876134c23c86a30b12109c31e490b807a452a47ac23700e51e7e3cf8868918f45cc0014233846601ca45dca2d06822a92456cd1524dd226e6239730859b2bac57e8af912ca0b344e148998d2e0cec959488d80fe459c41b9314911722344454897a3fa43ba446d3412df1220618387310b6e16e484b40c7818e2204979488b86ae3c62150c2a10de1220e373887f8d3a1a6c9fa485f971e242c5b145058a0a0e9242ad23923e62e9a3c1d02b1d7a1e0c80e47ed806651c47a147bd806600b470347a5a73642e42a8476ba89620dc2f24745917a1ebc51c4701839a024493346f5824201ca35dc03d2b8916062b7856b22a9144e0c9837d147112ce377939b2e3d12863d286ba8917053c9394475a0523c7475e901d201e2154816446f90f23a3a22cc2f701510e0617b8380885b01cc72e43c580e620b21bbc1252dd10ad603c8f2a84b30d2c95c420b80e60352082c49f2869024e01e81e327de0bf497f825304b2024c0f1873507160bf49f7820b007a0db4aba95832a62035421e91a1001203e41778105075a0f148868f6f13662a245488a2b151a4b4c0e58123257e1fb2082c09300f200f4ac1889d03c64fbc17e836d2aea54c48d0810484b3078c39a838b007a4fbc17e92ff04160db48d0800b0506601433c82b48417010439181e30e6a372c1c5409386da01048eb820b01260104105803d2342078c1b68735227228cc7b7801c84a71a3cb68420b8e46217a104d30d13a1065e2ad82e70c5a161a089ccb11f7d024e4459534803b270c5708afb23662be200cc073047208dc00c800508a658acbef801d00e64fbc03685b900320014b1384530166508c035823900be58ac0cb81130125065e0029423095a1a0c2768de116ae10e41fe951903070a0c1f8401d80e601b42dc8019000a114c059823726f6508c035823903e65574b15801d012612b4341867709da37845ab84392aae0ff425090de8127024c6f0843920c2192c6cd40938256587c9c88d68803b07cc99494b700362d5c78a84ed2c3d00660498019041201cc9f7801d1ede2bba00ec0930032082403993ef003a3a7c577401d803a01cc2db85b90412114c0f9820b01264fbc0c18c9906b1060e0f9801d08a6094c00c80cd087a01cc2dc93ef046e01b41b7939f1eae060c82993f504b2450ca274183803a01cc0f9836f0636082422980930032033c06693ef00d601b40c1802504aa58c431e93dd15dd060e32f857d06360c4c1b7832f03e64fbc2db87770c721a0c325940d27ba4e8a049c253030600640cb82090126007406780cd087a01cc2dc85b70506597c143845304160fdc1bb836f04920c6cb3d8251226a4fd43bb846e86ef0a0c11e93ef16be1454197979b2e8a205c3d892bd06ee14dc5ba437786ba14e45ba425380e6082411c82372ffa23f400e80cd00d601b4067887f06ee0a0c12993f50c5a36ecad482871db216dc2dc9363049609940c1805f27de065cbef811d00321bd4395866506e2089405f8453041658c4386863d09ce059c29f8eeb167e2f3cb1f8bc686ef006403993ef046e08e4ad4801d087a060c0cb805f2fbe047437a95e510361f6c10483771ede114c2164377803201cc9f78237047256a400e843d0306065c02f97df023a1bd4af2881b0fb623f4066806b00da033c43f97fd06e208242dc85b70112033c066843d00e64fbc036805f08a6082c1bb842d1d3e09041ad442d961a49dc58443778a8633ec2aa84ef229d060e00c82090126007406780cd00e616e49f785b7046e01b411c891f08a6060cbc3957b23fa082c1bb83f7161e3a7c7d68aab2ffa0ac42a18358830701cc9f78453179210f402f8b410e024ad45ea401983062e7c0c181970412007421e8073046e10b423a84592f0e17dc00c4475887a17ec00cc01915f1116621e8ae90032114c5a2442d8126060c0cb8209003a033c066843d00e608dc141965f050e0cbc0cc8b3106ef4fbc035806d049621fc7d64199ad5648b20c1c199032e082400e80cf019a10f403985b90b6e08dc035806d04721cbc0c188fd2ffa21fcbef81b508b2567c40d8817103a1f6c3d88841085a11d41bb848b05060a1c3d3824b047a0224129832f27ea4d8c76c8513165e4af4593448b887a21dc2fb85f92f0e114c5734475803a017c23a843d163a114c93b8b1488eb01cc11c82372fbe06d447e801d019a01ac03680cf10fe5ff410485b90b6e0a0c14387a7047a0224129832f27ea4d8c76c851317364af45b544598e5e10f402f845906ee1d1400c84752b160ebc229848a88eb276423a89ca8917275c4e38475849655ea22cc43d1119060e0cc81970126007421e805f08a6060c22c89f71426287c32e939888b31cbc1798bab2b1a2ec20c1c01d00e608dc04981970332114c3978209019e033421e85b90b6e01ac036805f017e0ddc13795e5103620743b387db108211d4141828704160fdc25983732f0e47f4301824b04921c642fb8713274a44d43068a290eee18e4341864b281a43fc0c1958b07aa047422c82f302823c042458b5488b3279c1d78458896712cc2c0980b13b116061798b248967275c1798b3688eb21dcb5785f70bf25e04bc38ae688df197c2be807304120a1c14185b7046e3f047bc82630c720dbc33e93aa8417)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac2744aa785263dd254fce3725e529c60e88ff287271c5c538438f87260e3a515c32f23fd27e679f84c693d306fc68649bf8b322a9a4dcc5971f6926c600c8cbe93470dcc91a4909a0aa35b2476c36f1db922ee34f8f2888d715bc23543218c6a0c82333c5770ccd22661128fc28fc716645f447a79362268a3c7c1f3201118c60d7925f016d189629c915c8c2f114ca8a8e6f2f4e104a2e0c3e51ffd168ea06971e8ae3193cb8f455d850e0e8e02e827e870b0484aba432b913249ac8e14273808212a492641b3af223322069c84f0c61017600c80d300ba172c73581b3032a515c0f980d1035a319c2f686cf0db609cc12f80d50026114c2018cc30c2e4c92139c1b30b960174735819501a206b463385ed03be0d64139832b0526375a139c0d300ba172c73581950aba515c289882d00ba06cc2e58e6b032a03440d683a318cd06ce0d991d503660e142e5805d1cd609cca2b80d30aba144c1d1882c8a27001c181438580ba4bec2ae81b301aa1a842028f5084e706cc2f6805d01a615742e580d103be035420292f10656097ca7982730a250cae14f821918c506ce195805d81a615742e5827d0be617c400c80d52aea560c2298403080a0fe47af9407070a01742d8938905ca1f8c25f8ab500f215c477b405d84fa006406a8f5f070a1014aba940707f2100c229843d0be217cc13280d30aba07cc2ec805d0012009c0218079090206cc11d92110b565004111861904921eac6e8942f2b2d01761c29575280e01740d9c1b305e2092494d8f5522c627a428d902880bb0e14aba94072b0607cc112823b0b56563c7b38c410b4601740e2837d1ea9168e11192cd0492498c3d58533247e3e6a0d9c7ab05e2406a069c01901a6168c1d181b28b47034c2f985c1036607cc2d145c183665b34bc343a386e615742e580070476165c2b440d38366034c00c91ae81a71014069832b04fa100c39183850aba06cc12482652ec21eac7a4432b8b9654d20d9c5cb036654d421b827d04ca06cc069855d0b9607cc2ec832b070a0e8c039820b2b0610f420185c10b2e29ecb20866108a61a2448a97df234e1e3c4dc873d0c491e3e55d89bf15922b7c7e88a9e8e7b22ec5594625a11a421c8478fbd1f1917060d983a301a60cac03985d90b2e29ec48a830887470cac2e581270746098c009801b0032357cac1823b0b56114c11186890c4a54821d1c32b024e00641b785cb03e608ec2cb85ab08a63474b77863c865706cc9c987230806082c96c83fd03e6035403594c302c2034c13e8a2b2c560e8c2ec832b0e221c1c38991cd12123f8422096790f1e3d52195d3930e4606cc2e5840301aa082c03594c301a609f4515805f25b255741fe82ef03e61704194832b0f4e500459784410f1e295c4d28a452c0e294a2e0c1f304c6006c85687ab1d7d06ce2f981b2842b449c2c38215057506ce97d86a1296e172ca2b84370aba07cc3988f510b2e18f433b884f26c2114c0d989f682e705cc76a8ee102de3cf221bc0192339049e00c80d481a7034c2f980d724164bea06bc1df003255e2069c5cb024e034c13e8ddd01ae101490140d78162559c0588373228a20ac0ef81f30e3e1cf490a825527da0d6a069c12703be172c4fc8d112dfe4f344fc80b103be07cc29f80d3080a0ffc2e084372796402c277956f29c6550c06b803d11d927e6058837303be07ccab3824b00e644d42a993d4824f077c2e58019024e46749034127824e00640ef85cb03e609f4bc594752c1e002c00980d314d65422093c5cb21aa049c13e80192c1e559a334c5cb04fa51d4842455d803215722e0c06b2406077c77e455d8aba1b4c36385cb03e617cca2b884f2819157634285c1070a16742e581f30bb2534c13280d52b0655d46af843d08a6100c20294070cc219f42ae8be92d9636bc30d455d8cfa1a0cb30863b109e16942db85ab1252364434997870cd22ae42ae8ec905e241ea2aed0c10aba27e25e3c0b120a52ec62e2860a975702c47ef4ba7a9e607aa5a2c0c90eb621da59fc4811a612cde1438fa705052cbe30292ae965746fc31e4b1d81aa49f20d9c431086e308c0d990a7002650e20a4c07f186605242df82770fda14849504b158c7a1c544164b0d844a01ca580c3f70de11d160c9874495ff193c79f46678cce3412573d04515c722bc7be4acda09622bc7c14ac7a5c6063a3bfd18b0efe56a2560d0a708752aae34485b722fe27620b5cfd702d64e12241d049090641ba548d3271e0e1c32546c22500e6399a544c6831a81297e7c18ecd04ee41f2515c4b500f128a65bd83571491287e01a94e6943b00e46594a13aaca403a390c7210e161c646e24295852a0a0a500ca0116f62bf41988b6c94031abc6b18339067e2d7a3d2c0830f490c960ab916d064927ee05c93bc93ef10cc85c843493b31a2433b8dc493af06d40dc831887131ccc1c4491b923626da1c4c1e30711275607492ab271513feb238a2c888b17e422284fe92372b1c562891b1581272e2e984db0e1a4efc7f082e4938f320461649b38c3e53fa118c06903aa1cb41188380931f0804ad44943a31a1e243a6878122b600cc2df807f07c24a8c04d84f129c9138e5e884e292775cc484c8f5c925316ac48a4923a30227ec3e84921880a0a12489c2350c8d243e0988e7a8d47187ca42402d8b2600b411681fc81eb) (ReplayFast.packedGroup 6 0xe5c5aa49679472073c0e68966965f2cbc88d8f31090a3d4a2cacc2d2735121e96b8487092641d2289c5951cbd06c60d8851281a706c406949cb8362272a66fc1b12be12bfe0d88afe938f06c44e349d983622762548c1b115212cae0d88b2a955706c45554479836211e266dc1b1250130b60d88c2c915b06c44564675836219d2250c1b10941138e0d884e2913706c444d4cd78362488a003c1b1000d33560d88f6899a706c49374a33836228ca06cc1b101b133260d88da8998706c48724cbf83623f8265bc1b126c132ce0d88d96996306c46e645e9836217a2155c1b1055516ce0d885b2995306c488c41818362060261cc1b118712e060d88b80921306c44844bbb83622eea651c1b11b5932660d88fee93f306c44fc421f8362087a51ec1b1147926fe0d889be990f06c46b646d583621b523f1c1b10fc5046e0d8811a89fb06c427e4c81836235fa0aec1b102b931ce0d88cb098db06c48814c638362457a624c1b1221d311e0d890da978b06c45e249b9836226e236ec1b10db9310e0d88d0a984b06c46db4c238362310a60fc1b1198530160d88d5697f706c4692467b836219ea5d5c1b11ab113960d884e490b706c442d4b7f8362311a45dc1b11175008e0d8802296b706c460245ad836216b2442c1b111092d2e0d88b7e964b06c45a54b0783622c1a537c1b114dd29ae0d88a6a935706c44d549078362241a479c1b111e5238e0d888e28c5f06c431748dd83622372458c1b1116121d60d88874909f06c4427482b836220aa3bbc1b10eed1c7e0d8871e8e2b06c438a470d83621c3231ec1b10c79186e0d8861a8aab06c42aa45538362154a2a8c1b10aa1071e0d881c6962b1144b574b038a3a15147454adf83620a4c602451d8a3a4f8c43d8bfb0a4e2fda546d6fb1599124629381d126164704bb343f389220fca42fcb2d10be25ea544c1bd2d0d27de0e992ee81e303c48da48db8f5e3fc451c483587ca1bc23dfcef31e3d044e0d8868902251e568fe928e8f0b398409e8f2e8ee706c458a476b86964c123b4c0191b5d1d8e3e187bf0f5a1ec4b5482d28bcb205c3d885e48e3b19343248baa8d6b02c47ee9355041a1ad41259787226a36ba387c5b919a11a96106935504963eca334c4ed268519162768663274117968c892fc83773a7c3d781ba8b2b145473192d50926123c72e8e1f1ca60104082458f8ae2193c34f869b08fd0c660d88831053e0c622c1c3e50875159635c88348a5306c42cb867d0ce216dc5bf940d1afd11f69de94b713ed056e183858704c61a940ad43f3891e3cc21e3c9ef068226921d5c32f0ab90dce7b7906b1d8e3df47fc80330b1e1daa1b8c04108250db67638f2720d2164c00187d52abe41141b6906b07fa49941b7849b20cd0db635b836c86df3df4793863b0b3e535420383ab1d8e0ff40069069217a396482d926500fe000c3f4836f0ace18641f084f108f90dbe42985930c85000e0b887630e9e1e2c610800300c633b21b6c5930c76463495187870ace16fc41c864520b60fec85e42c383a61da49ce426789da1ffa123c7ab1de60cbc13f824904a25bba113c787107226ca0fdc08d0e6d06fe2c18955232506e611c90f4836335040d8868f1a5106c65448d5303620bbc38e870f0d22517c651856519ae089c2c98ced0f021e1c06d8839136634fca308c1f1a4d06c60d881bf1a5a0dbc1b98d2b1a2e359469a81b925f609746a68c6d0b7a163413c836f06da2a3466b87ed25420d0458141b986e60dbc6b28d351a5a0994636803500fe06e40b3809b0e9a1e246968a8d03f506e61238d2b037215946948c491952349a0dcc1b9048f1c8c14341b984ca06e41618c6c83730dcc1b78d651a6a34b46368cd7044e16543f641b1836208f40df8d2d06de0db4546826704fe34ac66b901918da35342ca8fd921f201f43c4874d29da4c546a3816707e610142278d38836306c407c8a8d0bb206fc11e8ff11a5a335c1238c6c8363176411e81bf036206e41408c6d1fe2063451c82c395be328a0dfc1bf194634b466b8e392b762a246a941fb9fb2335a0dfcd2d037e06c41b98c6d006a335c71c8a8d0b2a07ec3c4874d0bca35343348d1721f2236c0e685291a5a0b0c1e683c7184a33dc69942c386e606c40df85e51a9a19a468b8c6d1a5a335c2ca8a8d006a38e40fd87890e9a236c0b38c491a4e0cbc1b7836d06b20d741b882c30e461b8480645e59a5a335c2ca8a8d18da00d471c81fb0f0a1e5407c836f06e60db41238d171aca34d43f6942922cd091e2ca803503f61e243e991f50f0a1e543a6878122b243e412388da8a5300646af437186de0db4a1f4247839a461caac824711b61794294872530121dcca0542c38aca0b0c1b8837306da2c945a8819916b5307642a8b0a97d300640384385870a45125ead575228910d605b8434906f2694516806312a51fde13c85bf00fe1fdc41b94fa97a318848e44bcf806200ac01c8e0c965f446c249848722392b267a38cd30922448241acac90ace20d256fc16f1a552b262c58645248e47d255dd51f0bc21c948ec4ab98bf60a3a55ac48128d247423d2c0731c3d05262c781488387070c3d249d78082524244bc1b713ad1c5e0f988968cd716348c7438183aa0e02245c51f09150a8605e82a088d30034234446b8aee11aa190c7170641199e2c2866689d3)) (q (ReplayFast.packedGroup 6 0x39c1f584010bba0fdc6c745dd8a9e3394238d3db291e1fa21f5c7030a9e066c0d386f9006a0fac1fb8dc327b65c8c2ee87e9265a1e2c7ec8cfc87d709dc67e43b78a9e15341db418787d611c407383f71aaa162c0c344f9987e0f246d141878a9e34dc0c38cd888e31ddc6a443eb8f861ddc2408d5501ce02043b28d9d0c2e00d465a8de501d6367420883eb07ca108c3448b0687d713e46d8854f0a9615245f3892717d611c41e483eb18aa4fd403947659aaa039c35c87770a9e152c0d0819b034a1be42a4876514222fac29c8a6d020605ec3b8876f0ece1f040a0806500d2264456593ef06fe2f223b2cd5501ce152c2a484530eca14e45cc47658d7206840cd81a50a9227ac4c08a530dee019408187648f871ddc07384010a9e196e67f918d0f02456c9ed865a8eef12046aa848f092619be0738d550d6e162c69783f50a9e2b7464d8cb9030f09dc6f940e7810235540738d9f030e12042008dfd09262b74666452b80fe153c2a597510a55061e04080e71b3e0fd46e4859b00fe02040738d9f1aaa153c2a583dd0fca1cfc407845b1bce35ec666852b080237f2073c0811bea35542c8808101ce36cc0c38de709a613e46e494f50eb913e6269842117cd061e0408d550b2212243ae845b1b921cfc1fb87d11c7637f2073c0351aaa164404080e71bce12246f5845a81cf02041e48c59003235542c8866f1bfa126427c8495199a242c9ca803d01ce061c38f44f98a9615243ae8bf709f23722337c0811aaa152c2a48e3b091e1f44407852d02ce05c44858ccc8cb70fd46e343c387ee3672040c7c31a5e196c04087771aaa1644637875d09021224247866f0c2e3794075884d1b6250ec26985770b0a0f0c4f88118909b0f24aaa8c548cdf101469d465b81021f0c6aa865b1b321644681875d191d196e2028c2a810302043e187770cb6355463f8db91b1e32e433784051b8d19be2a585491c76123c3e687d10fe6203c22d852d1b7a059c4268da3079230fc485866e909b1da42478e3b0f9a1fcc22d8dbd0d5e370c688943a8103355432d87770f860202295c54b0a925d4a040c7cf114a213463c8c7f0b2e10148c08c910f9a1f448ad880f010214ac63486af29a52136452854b0a9222646c784052302371c42687d0914b125424984051b39226644c85910eb922662a58549080a312c6758d9c909b05c466347cf990636e46c98591092a1d723e1c7771aaa100c2cf8c831b721f0c2038dd48f87152c2a48c4b0fca1cfc40787c3197a124cba947c3a84e12a4240845b1b491dde32d8d5507f2320c3bb83fd1b251dde2e495350d5e1da41ff8dd48ed3152c2a48e3b091e1f3a3aecc4b2312557a337c591006a0e943e6915b1896370a32dc65b1aa919ae3c588128cb7099469d8cd9080a100c6a496e51a5d14ae2a585490a55185e2478495199517769ed91530cd50c86388832105d1170603289f725c2050221fd52105e10de62e9863c86ef01f47fb43238a7e14e49a184ee86335e6cab68fac862b01940e9881b103a1d9c3ab937485a30bbcbca417783a602440a68337018a04f40bb4231804648420a2cd05028a0c5205ac31905a202c405a80732ace0c5468291af2aea114c9fd832304620cc6129891484630804198823114322294505423184020cc41188be52ca65602198c37517fa285c44c8230863302c405a80732ace0c54682831906620ddc50d89a9109a112c7b143778e5e342c1c0433186ea286417b8bd286330c641ba8bfd142e29cc94987c510820bdc1188fe504024dec5f14315816a2aa2168c0b51a0a0b4418a837715a60de419e83311462482c55e437995a226ec56781d51a164a4a1bbcacf137607545688d0b227d0c566828145816a0c6418a8a19168e2ff417b872f235201a43e180a929c205143b3843f0a2a03e4876837717ca2ebc5fa86090b8219bc5fc85190a36300453a8617178a3c6218acd0506320c8c18a431983ba075450b43159a0a5ac43e3881f18ea2e32168cd05016a2a4c58c872d13920e043e3881f18ea2c5a05acd05165a02d416882d38d0a1a0c81342d185de1c7412ac20d0ed102d618a8b2d1a0a09bc09380b501ae10f4058837505a2001c02f806d0466033c9bd978705321c64301805d16163a7c18c8359023a090412a913d226a315c68b877709de329c3ae42d186ea598421e8d1521d65614498892d142e2ff48168379204e1f0c27787ad2b922eb416885f707350b46091928f2f0e0174100902b05a20b4c2c585dd284a188432d91ee9a2b10f468a8e9d041a13bc6d04d15ad5e345268bc43d0a2a4a1468a8147142d0eae003823a816b0dd4b8283ab065e02d468b8af3067e2e4268bc1df01624df4ab384fd22690eae526833d15e50c561d58b2d01ae0c5238ec9e505e62d5218ac019165a345c107820d042202c4682837504de16e411a8fdf0afa1c74ac195750aba0c541ae92c30492341c30495411b36468c66784ee862b15a418a471d816216e47ef871d15be55d48c1855c9a2f2cb4682837526f611043b482ef24411da605897870ed20a62426c84d143534567d48a169a1b17642f24d0b8f8e207c63a4d059a0a2cb25fdcb7f17f53426535803d01a134165b88019234133de1328f6f08fa329a0a4cf8120f23b2c83b814920b930b67b795f91e550c3e0a6830e872f2dc44bd8b8f13ca) (q (ReplayFast.packedGroup 6 0xfbc381819b034e1be4229899918160244996860d189e061c677415382a634ec20283f702ba039c0198683078505761db803282a7051c69d83eb073e00cc0a9826502ea4a741f28453082201bc2ce815d1bfe4dbc28581b729c618ac9c8843b034a068426f8c810e6a29641af82728343099437f81a10a9a15245de8c7d132e301c1509379169106962ce86d30bce16b42c3417582a609940a38d3b01ce153c2a48a6d142205d41fc83ed034a09c418e846504c234620bac54f0a92054c0a38a6d142205d413283eb073e00cc31d86ff03421be4208827302ba1b842858bf11ace119218ec0eb020632920a9c1531a76153c2a484531705054e0a38d3b07d60e7c019854d0a92054c22a83e50822167418e8a39163605d413986e10bea198c39a8b4a863b34ec22a806f07d60e7c1f284110be61c8c01983390902376418e9401044a01cc49443399ad65e84314850a863b03ac1f580e7189e116c64d427381d60fac1cf80e71b0e3c7c26c852b1b1105d607580e702de05d46654153828e0fac1cf83ef0e06153c2a4815316262c84587896b253a0f9451d84110bb25c220d2c0eb034a039a0a9cd3b02a60f9422a41a5999a05c46fe4153828e0fac1cf80330c761bfc37c854908224a6c2ec85f32cea054c0d28c0f17ba1b0443387c9261d06961f78703258200cc31d83ef0e061bfc37c854917be1b048e5886282a70fbc381854912ae2a0cb848a62828f34ec07383eb006a00cc0b3893308a601bc0a3859d07f210140a981591bfe09941398d3682a700cc0a380eb1a7610140c986e1065e176449984530c760fbc38186ff0a961be42a48c0b13323034b8486c117b2218c14e88412a3e2c7a0a3cd3b02ce00cc2a58549028e0fdc29c85431816303434180e707d600d46fa8dc30bc209ca0a3cd3b126603ac1f5839f17de104421084e92e3234ec49983e509d2108421180eb17de00cc0a381530cc619fc2768b2509d5051e2a58d3b1266114c2a4899901d6064c19781a50df2063c0f08a2317b2019499a814717660bbc33440eb89f20ce407583eb073e00cc31584ab243a24cc69d845300de01e4315853902b210442ce8471081244ac89483b906390ce607584f909560fac1cf80330672522c28584110c5235aa19cc4f901d6217407383eb006a0fbc38186ff0a92145429b853909762a1452d8a83097a09cc19c8aba897b00cc07586831b8512ee27c85370a2a03e469d80e7006618ec37f854f0342066c37c8549097605ec3b687750f6221943618bf11786114c188899f047a02445918405050512ee2a48b6909f2152429b833b174112ae27c80eb1a760fac1cf803307de1c0c2a68549097612ac25b929b2916142c28691090e221c1c0d581b527422f9c53c8c09177a114c25e833b132e301c2ec815d2e121c8ca5d44f98a961524511854f17d603e469d83ef033606940d384530b822662075c933006603ac1f2942081d734ec21084e901d61ffa274d47329b111c6255862b2a8d116e67f852b19dd0f0e6e183c31be90fae69783eb07ea34ea1f5cd2f01ce34dc69d84031a9e00cc1e183b78d0633f218ed3eb272215d4274843b199e140c4424273989645bca3540eb8d0600ca073c0330d06323a040c5c71e1900ce01980e701d602042008c90810300cc1398c610102324c07580e71aaa124c40583f518fd09ce01982731912020464980eb01ce35542008c11192109cea0a80eb806631e46aa80eb00663244247975b1aaa16440198081192632442828c18830f5324bab40eb81ce00cc0408d5507ee324c63c8c7f0b7e5d5c8ad87cd105e46046308033191e319401980811926355462894ef18ed039e6418033810235540738dcf00663754679827701d632f42498171063a528a075c6b70ed2364ca2f8c2a8067039c6aa80811b9e061c6d28c2b093233cc0198d9304e632f407583c31b7244c42698c31231a1e041e487d7188a0edc0939395009e343a1e1c54f08e100ce1fd80331b7109ce0c38da5185612642c5839f230212543e787d12efe20e4a128d608067153c9ed87e90f161d3c0c38da5006609dca51946b04e632f20c3c1871b260f0c6dc8c1107f637521e1c54f08e233ca0c3c0351969039e6aa80e70b16061c1e18035196a0e943ae87d1101e30641f58dbd07ee37921f5c18707863554073858b0eba152c2a6854907d6116c1fb8cb9094a370c5fb8bf30a72134c48584f888b700d42c583a50fa2203c60c87d50f16463467f43eb9aaa039c0c383c3006a162c1d287d50f16528c3e8880f18320fac1fb8cfe87d700d42c583a50faa1e2ca51875d19dd0f0e0c380e71aaa0fac1e183f50802116c07c85dc88b70fac1e1840107ea371c22d8cb9095219ba2eeccef1b8e32e460c866b2945116e1e183eb030e039c6aa85dd1b7a116c3fa880d183210046e345dd87ea0f0a232c54f0a922f9c2328be287870fac6c7818701ce355467285dd1b2a30441e145dd87ee367435b8c191026203c408878b1066214471e8c2f10e6361468f8c4d1ab50fae0c38d5501ce162c381854f0336069c37c85bf27b61fa48ad874f0f1620bc1f58ce504ee32ec619932d0bc50fae200854f27b61f944078c190e7e116c6f28cff0a9e4f6c3f4878b0e9e00cc13b94a328d6332c139c16704e5061e0738d550a9e1ddc0c383eb1a06196c6ce43eb830e) (ReplayFast.packedGroup 6 0x540a0d9c5430046000c9ab820d245e24bc1a78c8c8337066c2a18003030e01bc0d281a785162f120d2c7311105066e9d7854300061bbc0cd8577042247e414f9137282d066e2a180030b724d120c8d27d2045008e0018191030e475c01182ef00de08e42dc85b70d1e19e438685f70a864b740cd840324fa41b47be81a186da39620cdd2dd24fa06ca0c8c003030e01bc2dc85b70cf2150c65940839ede2742011c003030e01bc011808282ab54e41b940e99ede13ea041c8810b7216dc33c818b1965008e2a180230bda000c2db9344804703a42f685e702aa061c0418003069e06140bf86cf038e0644011871f1b69064603793f505fe19849c589e881d317b42f38155030e020c001806f01d20d3c0c2817f0d9e20ac4d581c729064fd417f86610d1e4e2c099863909c25b3a074c543030e020c037857f01d20fe422a8189829610ea074c54302aa17b40c38723000608940378189117a03a44b48aab212106262a187232dba1a847a84155a9ae020c20183fd080e061c25a81550afe1e4496741558952020c44584b5080e0ff420181550bce167c001818700de0d3c0c2817f0db61b3ca7192fb038e004c9b88c1f09c6271c10682d91aee18e482941558082222c0018225030e01bc0b38155021a06240c2817f105600944c98023086906262bf88bd141d020e0c4840711160bbc0c391d722520d3c041410d995641b47be8ec720b6164c3f640838106100c02081b700de53540868631132632ac4e841898312150c0c3872322520d3c041819124fa32aa0c8c5ed0bce061c0378455085619845e241898bda150c0c387230006089403791d722520cbc36d8189087a115463580bb08564b8c66b8ca91839062620580e92a7202ec21793952d4d052e2f385a919a903a6822906d20d2123c8f84003a75e000c0c391d7128249f44e8400382964ebc00191d70312066c074834f030a05fc36d86cf178a2eec0c88073038e20b426e81a129c65e2417189c6834360348b0821f1f5d0646074834f0336000c0a586db177606249d791d7037a020c21f980c8107020ca7140e9833606240a593af000606840c881bd117a44a42e580832c1e1b64a71829126fa03a4bef8c948343055c6094191a75e06240018073105a066c0a591d71d4606440d682f12fbe21846a241918322154c0e3967f0d9a1b64537948308dd066e0a585c50e261c2c0c3806f109e26e20c4c189034a052a0c4c1890a8615fa0c4c14b0bda475c3988003060635143508bbb029619945378bc5275e4d140c491f91291062610c894882974ebc00191d70296107c0c2818b2a3206247b783031a8a1cc42ca82db03410626001841f031654640a58073275e061c8eb8189090204341818d450726256c7318e2d1c9a327c70341898006107c0c58073275e061c579895b0a25052e20f873103124ebc8eb8941030e4ebc001834f031648bc0c4951917761b9c0cd817f030a059c9178073105a069c0de82e928be01cc7b9900d1136052a0d3c073105a154c9228783205a40a4247901c8337062c0c2920503864e6c2a98013223e20b492284108313000c0c5922f069e4ebc7b792050e621a44a2f841080071cc40c485432a32000c9d7819b1e320d3c8eb8bef1ede3384259801b11c610fa0c4cf190db61b3c42796ca80073c640d280030336475c18193af034e0b6c33c87311e3209cc2ca8f6e8007066c8eb8303034e0b5c34782c100e63c64357816703124b7470d81a514be11742b0856317a2214c7b88ebb000639320d3d3af03363c640d38189034a1cc4a8c86e703423dba0d3c68f1e3219e40d38731275e066c13082730b2a3ae2139cf610aa109860d28f18834f150c5f741a58d9e5b3438a41a18e2235bc0e1829e83374ebc0c389650a862a2c35780731386018c70f8e631c5a397c24985632856210a0c3c543030e077c00c95672aea02bc056818f03364b8c56e419b8032077c0c3819b11160d3c519812708063dbc45a419b83be0c1c2a1819a830f150c0c3419ba252064437a9566830f049c21e81df23ae0064ab380b3016202bc8948357069e28cc0c386db0d9e179c60f96cf109e234c25c8cd4830f0cbc20883d71ede061c57489cd16422c3c58981d511d24a4a0c3d6af15ca2c444e28b090e561fbcacf4175918a02a4460415d9e8e2b241f98f5882a73fac0cf8d80828f166446e858681d735c473d40e78d8e3c32040d3690b3202042c3403381d634ec1f580e70066153c2a58549028e054c5f58a7d02ba0e842408453133202449138175080a106c2a286af030e05bc65c8df31999061e2a78d8b1be6361a0bad2270a92152c0a9814714fa039c69d854f17d60fac0ae84531332024458f839f082217cc43d8d4882bb152c2a48153028e29f42a78beb01d634ec1f580e70e06066c0d386f917ee114c4cc8c0b01224cb4627815d02ea05c464d415d87d6054c2a58549028e29f40738d3b0a9e2fac22989990122066c0d387030df2302c9968c4f01d6057464d41759a76054c1fb854b0a92153460184ed1be105762a58549028e054c53e80e702de05c469d80330dfe1be40ba85d9080a05746c4883d0dc221243628c0c82eb152c2a4814702a629f4073816f02e22fdc1f5839f006618ec37f86f919f605746069253107905762a58549028e054c53e854f17d634ec07383eb006a)))) (q (q (ReplayFast.packedGroup 6 0x602089c817103a1ec43ab8311033e0322074cb0108a9032e1bc93f48107114c0c180e90226104428a81c30e16020c347957f0032560c0c3843d0bee1c6414c82eb0b62032c7b3832305063dbcb3082a10dd20fc2150c32f08122bea14ccfad2f3609d6b2a88768227070c229870b01061a3cabf8019087a1c4c2fb8719022602c4ab396610632032e0e180e908a61c2c041868f2afe0064ac181830e320bac04e85b105260a0c06541c381d2114c38580830d1e55fc0c38183087a1694389871900320a648168ebd1c9e4074014827507ee044c8148289091e051427681c3270509d680e8ebd205a02fc2089021054253bc91982752036059c35c888c85433af403f902d1e3a1fdc24a918120361f543a78097012a09940b392f714290a660748083048f1a3c81540e988a61c2c041868f2afe00640c38183087a16942fb85d92d9601742028bb1044a4d54abc81c9016a603480640b59f5a4bacbcd40838032061c6cd80070ada22842d296cb05de560c0c1843d0e32114c30591a1036203a405a82ed05263e8404140b58162366c17782d7053202d4097979d189a42c474f89d0816b0a2471f8eef016903a60c380190b4a001c2b684530c1646840d880b12ace5904b65958303061c4c3858719081e0714329956b048e03a417683a1175103a614980e8830f0a8400c87130e16087c45486850306061c66486850e321a0c00c81830e160a840c394030c0217142e6957f048e104425195df175222fc1b141878b8a1734385957f030e1042205d5912d9d061ebb281870b9e1714371957512424c447f8935885430064389870b043e22a42cc85a50e32189c2c3862b0816103c15083f72ace55d420dd09d21fd103e03c81df1a11102e05980b10c350a862d280190e261c2c10f88a90b321a0c0c185870c565034313870b0e2655d4ac191450a1e43340e18b0283071694385871900323dac2cd93ef2aea060c342840111524d048a284530806102c30d85870c5a36bc141890d0541102e0c186850d0600647b588a90b4a55d42cd83f5080231049a091450e320e74205914d2806289483b440b8b9e060c3418019080655d42009341228a0ea41418c2c8307100c38c870b00323dac003869108024fbca2f845308165464aba9145000e36bc0c1440b8e321c2c00c8f6b000e1a44200951927de55d4a2f91450b4a182c2e7828306c6236a204d56d07df2c3c0cc8ae88197032c4a043ed8ffe18acaf343eb897e18bc23f43c3809610ea1dbc2830696062cbd743a186ba3eec1b143939cf608ea19cc33905050dce87090e321ba0d5c7cc435f8936537c1af4357806e0d5a1b6c51500de149c28c895312fe4efcaa5435f9212321c5838c4109aa141a1abcced0f121d843c087f3198232b4290917c869f07940e34339a96e48a42ea8fc10c710c7601e939519b60442171d01d1ee640b412d8f1c85b7338487442d99d52449479a90c5186e1adc823861d1ca50abe7b294ae854315743a2426b8fc209aa14fc01b055e098a139c64d0dae1b2c139887905421b843418eb90d061b84371864d0dae1b2c13988790542000c2b8829e854318b4189944300361c5a14fc2832bf20ad2139c64d00061b8c36586e10ae21a0c31686d7225a55cca2882bb23465e341a68313001a0054669914d04e6433c75c95f91e9909ce75c95f900323d32136c941152d09861f38d788473394c6278e2c843f166442785ba8387109c1de40e7851209bc8fe4023801654f2001c003275e008c03980e70d0a20b2073c6830005008e001802303861c6407341c38006192400180230d8e1b4c2a8818700de4da2019c03323f506ce019975e82d300cc0b441a980664d6a0d3c0330351066e0198740831300cc3bc415580661c120a5c0331051043636b86cb0aa1008e001864f021a150c011800303261b2c786410d821a1a14001410d8006008c0c3948300de4e5411d85ab137d008e0c3810d08aa150cadf810d275e000c0c381670b321c4c385806f0d5e008c0aa410d8006061c03793a88047180c2d04003adf2150c0a58187033606cc0c492fb000608940b3802307fa49f4201810c8047052c0c3819b23ae0624b808023235a14ec2a08af317165c1442f40238296061c0cd91d7004606cc2ec806f0d5e059c0d3927d0bce17b41458f1917de2f1454f82e50bee5e6c97591628367061c03781a50005069e80e902d1e3a20848074189869e064a0aac40f240a2e940aa414b8006052c0c3806f0349052e0a581c30366066c0118003030e01bc0d3818502fe4bec03787191b3649d40c492e3272a13bc65881312d2610c40e34189830a05fc66d82131961052e2bf81b3030e01bc0c4814b225210e20c4c57f0366061c037912907f206220e1c1b30336061c037932b069e52dc2bf9129031106ce0c3819b000608940b381b326560d3c9d8807b08aa264c7be9035193a3b1a0d9c1b303364bec0c391d70046000c037821f0472070c35d823a847317644c9826d15f62b8457c8a9515dd087e0c384548387179c36d817f030a1b3c61c8d77180906ce0cd92fb030e000c11281670902070c22a81b28387061c4c941b395ce0ff4086419b8a86008c00193af03361c2ca8c81c303664d5410694e3001626c411d41b38336008c304818723ae17dc54f845513260c64811419ba75e06cc0cd41c38d42) (ReplayFast.packedGroup 6 0x409a06dc68301b601648b5825f1e3a16ac0f896cb13b2089431e86af26d23dcc81686190b2618fc67640db91ea16ac26d916b01b6191c9c140db844a1a0c8b5825f1e3a015c7b9902d006e37dc0fe87810f0e036c41c89b3204a135c077813305820b7c509425fa2d6097c2d582e70e7216ea173c25f2eea45ac02b80e505ce16ac26d938286bf165c14142e7aeea4ac4a2f8041105a4d744eb8d9a853b03a47e38e6c84df243c9a9425f846e45ac2d5902709b6517c9c14257906a115212ac59915be192c0a8c0e722c103b60bf8185038d030e12a80c301da2bea061c15114aa09544c1809113da3a745ca866526ae18240618b8484ab054452a8e9d172a0bec5bc820d2eda4d5412b92ed0e322bec5c2821305ce0cf44f993d9075e40c20a8c25505f603b457d898313da2de40ea800317461ca489f87c7103e4fc45cf40ed93064bb45c280a705f62de40ec935504922dac74e8b95047a0834137800317460cd412f81512ffa5f7c5cd91ad01da14e488a426f93064bb45c280a705f62de40ec935504922dac74e8b95047a083452a9653029a097e5bc836513da04940d397fd0f725a6a12bc1150d6901ee0b9807b073e115421e898117422e7c52989eb0e4a01941ea87d90fbe1f6c3d887c9107e4c3ca058b7716624c04936933916d101ee21e825704be09bc229898312da17ec03d895303a255b2137c45501060014a2f84030b361a3c33b868902e649e4137856d14f615748ca828309ce311a137c4550d1e49e43448083000a517c1fa84010b3616dc469835f070a10d43d5835d1d7d097e12f8455000a05cc8d080b10106100c96295672f65097e144826f04ae0fd4200843d0b360e7c22986f10c12260c4c283ad0b521cac1e786890fba0d7c40e836d0aad095ea2f83f50802166c05f806f08aa095c37886090b521a0c76d863d24da1a240b993bf01960d7c132937b0c3202e447a84ed1c3614cc83f8f2d1f0641c4246942e84af10f41cf81db04be2e8c4f682572b8d097eb0d92d113a6095e40d806521cd083e0ed8ba3166627b4ae380a5228e27da042c98116622e845cf89eb014a45443ad89f680f7114c0b9945f080210f40c9829d065e01ec0e48085037725dc5bc8b292c362dda042d6af166206645cf407b88a6517c0b98401053a01ec93a8193065e0d2c03786890d061a3c21e859b031e056426e85bb1dd202142fb9391037614cc1d4845b124a2e020ddd3372d8a2ddc0cc8b30810b517c0b98401053a1a3c2cd868903260d2c0c7815909ba3ba40db8453065e2fbc03783f5087a18f421d835f06420eb477c8fad1a2640fc6ed958b00ca278203dd45f08022fbc0c9817306961a2433b807b031e59dc042407ba8be10040c981730696059c1328689035e01ec2d2841e80f706bc229806f0d06517c1fa84010b3616ec11281bb272243bc30c800b00f65dec8a68e1b0902126c752942f193a3b420ddc59b0b76114c03786890cee1a3c1fa863d0876272c6d3846482e71a0c347945f07ea100c200859b02e601bc107825f03760d6c182929b08aa0a6c12b8f6f1ade18f212fc6890d1e483434797f104be0d821f8c1db2ad90a6e5708af912ca586c57d425f87ea100494d8305041e05cc03786890d061a3c201859b236e0fc40d78257086a3b6c21d4257882a095c7b788f910d9095e300825f2c06002c22d914c841f05cc03786890d1e0fd42cd829b2fe20fc4906836126f649b437886090c8e083c18d825711590a6e0b9945f080610042cd81bb06c6130c7b58a7b0535130e037819306b64d2c21a41738d1e517c20084c324f212f41b1808328be100c20097871d3e191c1068a3915de270cae681728987020c31e86890d1e517c20184010b36137c8a6800b098655fc7b784bd2bf20d8c3df44df80321a24341868f11a655fc66492f7037513768f5884e89b3273c4a589c12c36273226ac73123b912f677f8192897707640cc44b9850e06ea259d73b2e7907ee7168e6325b6393207fc03101fe07ea255d47715be39ea254d06520da3df41ab8f268947154418b88e288e3005490b446f83be5422232d4770475116e6cd849b214d10d6354863c88674d4c11d4431ac8210ca217c00502762fa2215c6d50441109e5d581590b6510860ed8b4486830d04307438baa3248bc3864383a6c60b921bcc6dd08210cc6001934c859b12041d8837902b90aae22595e4843b0874112807306610876112873505560b341c18421071608740398427237a4b3a213c7350706108410e807323421152210c21d22761084782421d843a000c413438b8d1e0b36112913b055601cc39a91b7105a06acb98920f002a0e2c16688a105750e2e11280730e6a55fc782899307e239fa166d20f059a1c4c18d8f5c859b591431e42ab85565fc439a838b03c60894039868f059a5b3449d96d0859b08940398e9f12ca270c0318e5c85575fc411280730d1e5b44bf8867905de1cd41c581e3035601ccb988013002a15e4b6182ab0ee6486c02c8e9f0599108610d8349084249b410ec21d1756569478144218baa377418d8bfa883f16a4427858323d5102601a803b805e00ec70143f1aafe11521bcd43909a600543448c8686335f7c17842a1a222445c2468f4e853327d44de4297824a57ca0e1c5b90d0642a20c3c05d251d060e2bb8629052e088a026c04b009a)) (q (ReplayFast.packedGroup 6 0x4fc20c8c64f0a7a06920c0c2fd27de01cc0c88181155e2d6403491a1241e232c598419193d606060c097c3068a4fcc17e93ef2a4a06444f689ef134a277c225832a8323075c0c882ab10361d9c0ce81a1037e17942ec8946837f2acc8768b5c834329148768a2c833b2a8c8768b4e832329545b58ba3128e343462f418183024fbc17e821d1515060618080730302017413281e31d3e560c2ca88310e2906067b782651b9622f20a5c993005504861838121280d04de1138cec820f01441e140ff88aa0fa421d405588da5fd2015d0670056517c0ce825b0056011c24c943b0aee136ca1c8055030100ae015804704b60fec82d8f7d0932101c76383e3128641aa015cf271efa00ac1129045187a1e243e986830295011e09b9069008e3c9c2498f7d03220682023c13728be4114834848f03ed00ae0c88e5904b600ac240810720a2011c1c8868320da06fca2f8f27217a0dbc7638e9507f63df483583e32946416c0f48ce30f021e2403f80ff28c506fe12d802b0902041c0cec1912d4d041e2699439002a485c2b786332c8218f2015c02b1e4e517c0fb402b83223964015813d04bd00ae0ce825b0322396401581bf0ebe041c06f90132de6099c12d819109365a9a0cec1911cb200ac0df875f1efa041c06f901304b609bc269847b09361264822819d20d247148dd83d084df06442cd96a684cf2aa48d191bb05ae39fa0dfc1371efa1e1c0c881bf19d9096e832868320da3df42c9825b1e4e089c7be868320da064472c802d04bf1a3c811425ba0ca1a0c836945f208a12240fbc19115ce06fe3478e7e832306fc0c8943121ea508c1128481095a126c2549068832306fc0c88f26837f006401e80712906120425a904500e60894571404d896201320cecae718ba39fa0c8c683161a3df4822825b20d9052e8c0906c826f1a0c83641338da61b1c2f685e700de19244278586822b370421c40f38bda179c36686e5060e1b640798d512d9a17b42f386cd0dca0c1c36c80f31aa21014203853d0a6e17cc21b86df0d5e045409b9343231616b489982b126c6097409941378d5e1b7c37284370be614dc29e83ff080e101407983070bda179c36686d91aa204546bb821319a604dc0a5860516ae06f41c18133826622f4799414b9326330c099413788fa5bba08ad2ed1d3a4d5408a89932172241c099cec720da41146a1906481e71b94ba686e5060e1b6436680d30d9a10dc2a181bf01e6176431e85f7016b5e6c7d6844b016903de03c952b1e3903ce20280f300320642079c0f30dbe1b946cd853d080e17cc2a180791e3a03dc78e84ef026657bc227844b12a2265408189568267132473684d303ed03de2fb85d900ba0e24954952b2bde4824776837a81e71b3431e902681df57e403c8f1c81bb3bcc78840d7833a04dca8740d1858a052a065c13b27ad01ee065807b114e1a0c2558fb0819701ec02b8599002a5cc42d58223001a07c48a6867d0ce2192c56f84a70c4e09545a58c7323fa06dc2eb80f70d52514203dc07b002a5cc411288a71e3a005406e800d1ee640b467685930f0e50f441c839d01964e0c35194392049032e2cd914d093626cc812407b802a5cc42dc81f101de16ac00a822323fa034403d84812e623c740068057229a424c07980d7035e4584065902681af071c05e965b01ad03be068807b090200542d582231e3a00342b7914d212611cca1b80d799ce03a493e8f3681a300542cc84810b56088c006805703e203448fe92f90d0612ac79d867d1e1a5c649df8c9881a312042cc800d0c564534068407b80f616642d580150446229c02b81f12aea3d2c56f879481a31a0c79d407b802a229c2d5822301a202c42408f1d001a0354ab391a1087a511403d832f1d4657e2068c0b10902003406b80d50aba065421e832f288a01ee2408f1d19ce1454a9587cb270d015e03d8057023a09bc06889e5171e04cc07792b105125f2c0a28b71058625ea077c133046e03ba099c07b01a227948b581ad036a229c6128289028a22ac4bd40ef858209bc173916b04be3c74112826681a301ec8b580d10262036e277902681a309bc03d82e701b645ac12f8f1d00ae06f40d681b50b5607c4b9888a7184a16e47ef865f01de18e49df91bf247a034429984db24fa19b4074903681df015c8b580ef0266135c813426f80f60b9c06d826522d6097c78e8057037a06b40da85ab03e20b7c27e82bb19e2468c15b88a7184a55e430c856f0c6a13249fd96a1053a121c78e829d0a1e09bc28e80371f290a762a2909d07ca0fdc1fd899303ed09be287851d1f2a50bc8644221971a195c4f28b8f155225ec39588de80f745ac02b825f01b60b9c03d85ab04420b7c47a848104ca0db478e42679c9e403c7b98dab205901ee47a848105ce036c132825f22d616ac232807b0b7223d417380db04be015c8b581bd035a16ac1068fdf0cbe099c4f487070e2648f462184db01a20a72133ccf9126901ee06d81ad27da16e447a848105ce09948b5825f1e3a015c0de85ab08ca08347ef807b0c6e33c4133826f0752140203dc65f11ea06b40de85b901a20894240805722d616ac0f889e90e0e46fc354923d0c6613b4256927d02664e3c03d93070f560dca232cf1d035a06d445882df06db393c8078f73205a00ac96d43658b3216ea173c68305cd036e06d82e7a2d6) (q (ReplayFast.packedGroup 6 0x3eba026c5ef0bd1005e039804d26da000c9ca804f13b2099466d9201290612dc240804b219e461401e810500de0b0c11285d90b2e26c413f85cb153e005c3448c950bee089a00bc66127ea18e438986a9002d0136161803d00e608cc9ca8013002a0134aaa8105038a120466d872300060894111937b276222f4799926900560fe488488f8858712d484f42c1992a0b8425142b7ad9a276433b8bc4856343ec61b8fc8852b3374985819f2baa206210dc21b26f50a46048891684fb07140138ba684b30d0c94a421590ae08ba107c35b00060d62106c48320ed07fe2268bdc8127083c4c14027804e010439181ff050609241068027050e002410a80751f120bf40499731049b4dec111c455029508560ff8027050e00f4020817f03160614c0883710822093422a84251bc6071a0ffc02700120a1c141800b2f520b14c0287150cf2088c00682c3042a07fc01e8041001e01e412684a50c724fd418191792649093602083710822020c211845484470a1c02083b6842b1a3c013420d804e07fc14382832d320d34005820d049a085433c873100060104006800b0446378c38a86dd0d3e325c0b29255017a39bc1a742238c1245c4aa442158082002c0138287041a0854304829519f610342078454842b19e41bc420d85060b1459b41ff8d0a009e013803d03fe08ec087800d00163eec15b90b1041a0b02013c03d03fe08ec2d5810f05060a1c007800b004e1c2c2e78daf0c16096403c85b90c4e1c3c24f90a6804f00f40ff823b021e0a0c1118291049a09241068215044a0a1c19782650082009c007800b00122d6c2dc93f523ce15a41ae92e33022062c6118667201a49f42998fad1a26397c7c1928500ca0be2111c03d03fe08ec2d5810f050e0a0c020800b0012088cbd4918b0c7a4c9210ac03d03fe08ec2d58009042a070c1114215821e5e5401e81ff047608941418265001e09348d0821516b61cd42dc81c0842b01e4240803d00821a0c258849f24fa0b6c015887d2ef208520ffc10f001a07fc45090b083ff00f40ff89150b5600241b29731021e0a1c1328041231650dc9c182b104fa53bc24f8214856300f40ff891500125cc48c58009007a01042779324842b215416c41ff807a010400481ff042a55ac16f4215956217dcb53843d010625741f88aae83ff043c143832f050600f4020800903fe5b0410a843d0e6a288213ec009008200f4b98918b2649085699296cf123216a43f141ff821e0a0c11e828703fe000cb4c834d0c7a1a4c5588a2d154a1ecc55141ff821e0a1c01e804100121a0c55981ff056250dc919932083ff00f4020800f00160024971818b15524c84a1c8854821f00f4007800b0012176408796cd042a245462d85f315662abc55881ff2632149c2918a2d25c62aa210ac10f220907fe2288960821f00f4020800f001208ec2d585eb2802043c0ff8627042a101425f84672649085601e810f00825b020ffc00f007a08ec08785f3044a099402080792d8216ac20283f903fe102c4df41ffa47a4244956853324d1043e0ff82e7021e11520ffc2e7007a1a2411d85ab00121574ac18083053a18f410f8222821f0c24132803d0b2e1a0c112804105ce10141fc800f047616aca0086190bd6009c006800b00121bc4111827d042a5a4c2778481021e37647c38acd1d52058c0ff430985ce101401e85970d121a0c11d85ab00820024a1b92112ad650e427682b10efe114c42a9795072d0b9e01e82df963a00aa162c5cf0ba61c52161d0b1058315f47e042b189da01e210ac20d001e003400482150562363213ec20d04fa172ca4486a9042a0ca4158c1b52a410a7606a8083030d0a6e1a2830884df114c2654267849a268a12fc4ed1231096e33285b90e19087e3888d4b17760ba20e1c7351dce5f2c43c8317177504ee9428981173e12ec59840bbaab21f9c9ed4037aff647d200fc01f0176014456e80368177007c3de801f00a200dc25a8e3300a200dc25a80291d4101462048def1c6200a474d401f80a2007c01b9395182e4db466d937b050e3a7c14d40b387ce10ea00fc051219e007a03bc73105161542023c1f72479007e013805100de02dc02392c7006e101403b8dc10c02181408b870b0bee1c6403784030bb2120431386910b2e007cb66939526da26c41128cdb2fc22aac54f8265044d01de013931280a3114c023c037004e02cc24080bb096e12c425a849f003201bc9ca8077230a0144025813b044a4ef421c87190bee1c2c3898605008e084c2dc81c3043e09944ea8339070e176454f8227816a43a210fd659005640645408f32808f1c4c01b90cf230a4e54013811119b6552c8cc87232cb222f47998046817702cc013801901764c4c03784390e161c4c3008605258e089c387821e844f4b1c6cd9313087102ee05d807083ef16dc4df40b3806e009c0fb80b300f2077c53541f7806e009cae240379c3643dc817803703ee12b4a1141f7a1ee40bc70d942321ee40bc01b849b09da07dc70d9431004e006403986890cee00142cd977317d23784037918503224dec025822707ea33dc6398e9521523f04799422780960064037859b000a50c449f8107158205cc3008fc083ef43dc8178e1b004e100c1fe842e806f00dc7fd41e9a69a0d8a01bc0371d2d078eac197de837f1cc457f41a1830249e20cec44d062a) (ReplayFast.packedGroup 6 0x17ec434420f843a27944bd81c1171a2e3c03c81ed17124b4440e8757102e1ec409284510e5613fc110806305ea478490994dd018a57d459695f916fa05bcbe5930124da0a8c5b1823d061907b62778f2a83832e3410e8a4d038225ec10e807913ca22245548073171e018c1078e5102de181a0e0c97b13ca08740e081ed068a2bcc5c7821d12f60cbc4f281c103da0d241a282950e560a4214aca77147249742f08515052a14720f6ca4d171e279419781ed171e27943958b9106a60a4457941ed88a21cac293930b102e206441187b10ede21241bc8b63029a1a5cc0491c309224ffc8cf91f711d62d5408080fb284a06cc42580a303d90de698588170f620bf48c582a327fe2d8a10ed3f303c208741bc81e127da2aa21bccb8f13ca000c5f682250e6a4fcc5c6819d15b60bbc17a83ad303a3db45aa8373ad2613ba10ed7e1071a08744af4295a5364a741eb861314d108ce6cd8691247a01dc9174211829e029445c420f80c61e92104c1e10e6a5f849f9838d241a0acc55841f583b623c20bac2950bf9057e0ed844d2b3e0dcc650412f80f257bc78e412783ae55b2090c6f30dfa1852075ce011c2a38641a78e02819f382472282691c5d0336108937a80db126c269837880d701ac04984030d1e03aa035c12f0d0a001c02e8127019a033c03683f908063d7c202806b087a06041778555024207d427e91351202057c1ac823282430894090890d041e4e7c0ba97611e11048645e820880d7049c02e812f000610147af83f91aea01ac33a800680d701ac03686f5019a0484237882b12010ca619783070dd50ace10e8302825f04bc347838302ed0a7648485032a0d04be21e82b30b2e264c09783fd05390c1e77886a11de50ace159820a85b7131c0ae81448567100c14ec68f02ed08ee4f582f516b1070653888cf1bd906d685b9364832f001cab39765031f02b4b314185889247b20c1c18300d2019c4a7418392be01944dd41478d1e1a140ae40eb81d64b1cb6740eb8e46165c0bb82ff028e1a1407585b7258e19e41d5959b18d9051e0f885b52b2239ec2e5885a81a7034c0a3830102ef01cc662414781a60c040c083fd0806167c111812f98b610c2069c12f2e9a604c39986cf00de034a097c12f0ad615dc2bd8177028e4e441e297f10e6a4f9c1a281af083d05fe9c88dc120c105de0bb96fe828f04bc0a3820b0445051e1e297950bb210f422a97c300e60cbc1a28929221504beb6585b927da06bc93c806f0e6a051c09785c90b8a2d2ca36843b044505de2f585f124f201bc09741478b2e58e493c93ed025e06bc2e485c5028e100c3c88222828f1cd48db81af2afe165cb1c812f028e17142e590bf072637020a3d1b7035e165cb1c812f0aea17242e28b4b0f22198c1de8e7c825f008c39a81c081d754d439085c70e29039620b83dc81c329040bb8b38816b0064b1c40238d0a17642cc83bf0b6e19c433e868316963204645812f00de4fd466881470c5617dc0119423046e065c04983f9080a03840729795153e02d45dc40e5a846089428e80791519024e93e802a80470efc33e85b70ce22d2c097806f028e17dc9fa862b0c521a0c34285991902024c3c6832f1916176411d80eb053a0b6cbca8023036a05fc07240238b321a141df86830ce219f46408093025e16dc5a5806f19a208ec645878d01d64fd4315829d0c520b6c1839795028e17dc19785d9004606b40c280e585ca03944c9805307fa5b3a072ce8513da2784b84894c8047063c5bf8023021e045c15980e503050c1e2038e7c85b701bc668878d060e0d748db81ab05b60ffc20d42db80f2143c28e82da860f01bc35590ff0a3a01e416dc0c101323d6214ec3bf0ce219f45a5868319161a1404985990f1a08ec07584032d9d04be2cc86710cfa2d2c2db801901aa0a74454845305b5024e338867d169616dc18381470126006404180d48127088c34283bf0cfa19c45a585991902322c2db8307028e17dc3418cd11112182413f812f230a098c9af8fd30a3a40e467a8fc5211252d4049412f877e19f42db867116960c1c0a386090d0a16646408c8b025e0f449fa86290d06334411d83c306524d7c7e981b521fe1474172871b0012535479a43c38d0a16641df86710cfa320418386830b6e2d2c645812f028e18249fa862b11120f0ca44801326490f466f08432825f0c1c9fa862b0c5219f42db81470d0616643ff812f2316433430484ab036a08ec194969504fd0f0e33e86830ce22d2c2cc830719a20ff42019341080e51140708193001228f473b43bf8be61b841838528876f029c2fc8420872f3aac54543918eae2074ae342958a4e0a521c4c1df036e02b40578ac6870f17e4395841c84f7024413d4383880600aa18ed0cf063901c6038810708a90e0640a908a86f70bc48134379877a0efc2bb847086e7068c92b4371971629345c68b910d2a1c9c221436f9b7e2cb21b6c9411c090d96228892b0346496214bc48b0df60a5a1adc6c90a890d5e4f589a50a4e27ba09fc2f7027d0d3e2428356842f002410b434380321aea19cc66927110c5632784d4807f00fc5f443098356225a17cc72d07010086010846885cf161423542e183021e6a16dcc630b0d05e604881cd02f10b662cb8aaa858b53e497b42c3860e3bd2119c27f0e8904fe0ea813e844f1254491404f85de))))) (q (q (q (ReplayFast.packedGroup 6 0x69e00c840117aa07cc05a8083034210d41ae414989e228d4488851b146d05162cd8689034d02d600c8149016a087c041859b0d0a001c2b6868b028a560c6514145829206043428019000e083cb30868b016a51140068add01060bbc200843d190e2cbc0a28b8f0bf6314a10fc00f0ae6453205ac1490032087c18580b5000d08a600c8cc8843f0e9c0a4818105de100c00c843d0d0a244c00388a10ada06c49ee96d104162a3a10ec9eb2b0a27820a4d0270292087493c82f0843b00640a4864703c5052620083f5080608940a44095923a30ec59e407b961e2f7c5a091571769016e2db81a500b61392014c21d012a01ec01482ef08020fd420180192aea58e410f822909de0522114c2ef2c7241f42cd85b70322310451287850443517c83c421d812a00a417784010806006483e8ecf2c72087c10e8add1e5e1e140b889a4843f55d46648add228908762769078812b01ec01482ef087a2ac40d086470c22025442295a9103e0a64395959f18ea26da04ac07b156210f43088845103e20fc3ed8453073e246c7a08acb15aa0ebc1e7407b80520bbc2018019044a191c71a4029805201ec04a818105a6083cb308ab108a610f45ff891a80f7100c00c8e6100520b4c04a820f0c8e1004201807b1f9608a47f6420f8b360c2c45086790c8e100400c958317aa077c0c09427071212840d8407b810602540c08403087a083c10e8e4100d2269c502807b0a3622ec501421dacc210f45ff843d00d202a4513420f812a0604014859b061615b4450864705a6100c00c81b10417560c1418bc71ba60a7c8584095880640aa014c2d3044a10041fa8403003202fc0038e73215e3b8c014902728be01fc86390cb1e3a05c404a874d0f1233b47cb4195815a065427341fd8cc60fb20fdc4bd06c5057e032815e83e3038c156407d80fa1e64aac41eb804e07aa0e3c019110e0eaa07ac4950ac903ae052925881cb376c5bb872d173d033e39595dc819705ac3d78a568183009ca1a404587fa100c022800500db00640654045880e0ff420180eb038e386c71680cf1cc6164c0fe878901ca01b47238269008901b670d859303fa1e243a6878122b601b406082691c9605c4249854722ea392407a8e4480db38ac70e947d0b861054614806d1c4d03063f68cbb018205c470f40459d06388c249804481cb01742018092819f398c0e38407019e387c2498e5e819f071c70d8e2d0b2607f43c0915b01d6101c1fe8403019e07c403f81fb1c56389c7128e2109e603920fdc59303f604dc74441fb8a8e396a0f8ce831c460d3c74040cf838e38b4075840707fa100c24d8e571caa01fc70d859303fa1e1c41c878122b6033c743841719d1033e70f807f1c36164c0fe878910221d343b0878122b605c46108c9d22ea033cb4484f107ba14bc29686b329b9033e1328e69019e105c23e8b7c838f167c69e40eb8b3e34f42038e1701d6126ca6a8e191c06164c0358e0b1c3607f43c388390f02456c2038e1701d6126c700849307fa38442018e13001250e470784170b26306c3218e090ace5a2427883da837f1cc41194085973e492c04241a789ba16ea0c1d7f10d1e01ac17e830103060acc1cb418380ae5fc205ac68500de02d4185414b834e1e8455c411b8b6e19f4342868303e6046c387414786c63bcc03c838082531e9cb57807b9412271412c89a680b71a74786405780d60a1a029ca7b122900562d585bb00ae165c00a868f00a5015e1af801500ae0b74144805b05261b7400a82350b02166c2cb93af04ca1a3c039805102520b6c03d412980f2009c088812b0b1d01ee11a868f028e131c0c181fa80af016c00a823506a60c0a00ac5b900b60054398812906a6052c2cd85970ade16ac9d7807b2a325c7c34f81bf00ae0794215405780ae0cbc10f952119ce46b42628413087a48820dfc28900ae06fc10f952119ce46b42628144837f0ae4b9881c508e901ee02d801505121cc4094859b0ade1b440e381bf0416020c058853d0dba21e431e8145081e198c03d8b3e838f44ec9278878837f00542cb80e9001504a62dc81c70b2e0a0c02d83530296166c0f893af0e62005433282890526092c34886dd0aa21a7c09480791f8659842778339059a0eb45c7814503065e0a094c7310cca154434f86dd0d220d4c10781292282009c0df420f887e087c92441c780b60d4c2dc82f082970d3402dc597050d00562b785ab0e6216e4958920f2f92005415e86a1069a3b4a029c3d903e216ac005805300b608d4a0996ce80b7016c39885b90d221994907405b8b5616ec440834d03e246fc1ec800b00a60a0c02d9477154e021e31e96ce80b707c42d5800b00a6459467d85bb11020d34869825b2b220dcc6cd40538b3610041c5400b8b5607c402d859b0c8e244c11b8881069a035414182671aca014c12d8d9b182a002c49f4053a8ee014c0a5405b80b608dc16f405b80e61cc49d796a726a644eca09893d00b6493ca468c490d420a1c1a991af026207940e38321010e1a3cbc641eda75204320e0d351044505a610e8a4d13ca25ec032821d13ca25ec0e08b8d171e01e40f68b8925a2206c40088170f3a083c11095f525960eb41b4830127da06bc092845100de05a405280a7165a2df49de860924da0334378811509de03a412b83d70baa011c2d1837084430bec7fa8b2d0402) (ReplayFast.packedGroup 6 0xcbc05a81b10cca01e400880dd01061b7206ec7312a321044b8f83b102ba31cc14e40b5ab0a03da034c0252df201740d0800f087a1bbcad8851500d221c407b4069804a003c37785370a2a1ba4ad896f900ba10f43988871003206840d8807900222dc4034968919321a3c75740698d1e3d6a003c069004a006400393af00ba06840078011087a33ec20880f70a2a21c2034c00f00d2132c34f83f72e3d01a600780b5251e01a205ac3f72a3101a68b2802480bb000c02e801b01b101764f580030032001c00d809500f22abc026c01900d2387a00dc00f062a1cc400884530a7a4daca8c801b29e627e2012c04d087a0174012808b85de02a2012c0250006013402e81a1001e006421e808b0a2a14f49428079065e0c1c05a839d20f23b2c13c89c2816b1a0c3a5408b804a000c026805d0342003c21e96af065e0c1c39886ec809b114c01281a1009a022c39880b509de519c04185510d42511c7d6800301b301e404a8f1c816b00940d08731003220b48138fad0cca23f434880af810607da045c6850032560c05a81a1003206c4332800f004a1cc400382ef009a10f4176808b0a8602bc3a5835904a6090454740b5834200640d8800f004a1cc4026845305ae022c2a180af0e96036498f40af80f200940d083070da23c7c04ad3871719022e007802503420cc202ec1a116ee068402e8a49009a2dc40d08b7908a65d245b7407b858a4cc202ec00300490136012864f0e62068400780030a7a4d32012c1a1001e004400c843d004a0bbc02e81df015e013404580951f863eb45ee891f08a616c42f095791d1a046403d409588a606846ed808b03be0bbc0d08019087a0254bcd8a072f6a2f2cacf9579102e2d0c3ce80ab0bfe58fc147898f17ad02560d0800f002210f42f0809513fe17e47d1951e812b075c0d08019087a55e404a408b83422dea026c43d016a01345d08ba308a6022c5c3404d816a0754057833f01ba01345cf40dd815e02d40ea913f0f8e207c0d080e5087a567a05ac0af08a627bc44a89eb13da278c19f8444815f270c57c8afb087a114c578808b8bf2049a02ec1a100ba2bbc02e808b15f101760d08ef32cc201740578b9f009a2e82057c05d011710f40d08ef32d5d01760d08ef306c60094177800f0022006402e8fad17be2f7422985e10b6239e4868405d83422de402e81a1087a09645bd405d834229940458a66809b178405a4025809a0094007868f27b9016677981571401013622981a10022006406e95752706077c11840418bf22dba012c1a1087a2742007c12927de020c0948187004a003c22985e70b2e16dc33b8cb6801f0094035843700b204a4011801124c6131c0018111001e06fa012c0250252008c2cb80590022006477d8d112dfe35d44ec8453080a131c25f81c72b0655d4ac7889d055d0096094806b003258e4011808300b2017400881c70aba16dcaba80af009a0d741fc84350d520cb402090f304fa0b0402189350e12009410982ba8253165c035801914f6068409481e305e104a662d8011003201ac9c140af8452016600c80af28ce13bc34180830d12234c31e8059080a114caba812903be2f5411880271d4d04a6057801911a6020c31e81450252560c202806b24f20174008835d062e1aa4355843f18b614747384145803202bca33868909de1a0c46980830c7a0e8c02c4129815e519c27786830d12006446980830c7a17cc02ccb4b0106165c035927900220064a9a805910b610dc0018bc510fe56a42d4832905e22a1a057c06b00320514b1c85b701060604023957500ee10142299279087a02bca038079028e0df44d78129135902be00c958300ba0044633955b015e596c0f39324830301ac00c8145010658e42db804d07f20174aba80412b06008c023818724f21764008843d080a17ac28881810a3a01e4b308a2b05b605745c781990bf63fa45bb418180d60064b1c859703be0e1443a81eb05ca32c20a2c01102ed022e2f0808a8233020c21a40b5887a02c639690f106fd022e21e966108a6022c058825918762f32058cc3b1611022e61d8a6080b717e413a404198d6022a014ca9d158a2afc0cc4011816a004402081050032560c05a840307ea004443e84ef28ce34f42b584532fca2a241e0956702310046008868301690046008840303e63dbc00c80290162559c00c8029234200441328401080607ec02d870703d1016e20084032e3d00a6014801104ca10041fa8403003235bc1848511228a016cc098ce114be19043be856080b735bcb8f81fa8053004413280b5005210041fa8403003210f40c0868700b60514aba8a5f1d3e21ac320845d11a2451435b8d6f2e3e144451280691d69051605a86870d1a00440c084010806006405882651d3e559c0f4405b816a006434380068023069c0f9832f028a02d420080192aea451451c868f016a10042018019002258e4041859b00b605ca008c40107ea100c21e80bf04da0044c098a98834f02d400c81a683e7100420184b8828b157481980b5003205140d3c2250c8e1a3c48a4145803210045ea823d07ea10f40a281f3034e31ec94d8aac83e70064aba832f07ea100c21e96991cca2dd4b578b98828b0064ac1832f03e602d420181452d32083c041859b165616ac0e3420f887a3e3c17786470631051627880b5034e020c0a2831b0c79)) (q (ReplayFast.packedGroup 6 0x24a007c00f00e90096007802483db01bc0f6405b80de016a020c00f00810936007824c810b003c0424115801e04520e0c00f038105fe007806f02fd05a60078168837f01bc0df425780de21fa129c00f0639092e0079168802f003c00b4071801e01c2111c00f044501de0378076832301bc0c8413b801e04ea023c06f008d08d6037826081ff003c07f41bb801e06ea119c00f09b108c6037845a8453003c2594133801e04ca074c00f01d1087e00782568433003c6e04213801e259a107c00f063d02060378080834b01bc0d2420b80de14a2103c00f106d07ee0378a9083f301bc16c40c7801e031a0fbc06f227907ce037828a82c301bc0b041eb801e118a0f4c00f24f902de03780b683cf003c0fc41e5801e17420f1c00f1a25077e007936c8133003c04c41d780de50020eac06f27e9073e03793ea838f01bc33041c580de4ea20d8c00f12a9069e03793908343003c8c2419980de1c320cbc00f08a9065600781e4831f003c4bd418b801e25d20c3c00f13090606007897682e3003c4b94165801e25f20aec00f1301055e007894c82ab003c4ae4149801e25920a3c00f12d505160078988826f003c4c3412f80de161a096c00f12d904ae007896e8253003c4ce4127801e263208dc00f12f1046600789828223003c4a9410d801e256207bc00f13410396007897081bb003c4c540d5801e267a065c00f133502fe007897e816b003c4cc406f801e01ba058c5350f6d02be18a812b02c902b6a1287492901025e0a48ad912222b5a049c64f037d022638e8b70810f4404b578a650107184403fd271055501d65318957150601a60ec80b080bb09ac42c405b82b219149b981ad24bd013e0e7833306fd00ce052815500661e8c1638868809b4404975404582e2124c4638cec802b01cc112805f002901064c18d5d15f500964c289810a3225fa010c4030037003c04940198b2604da00ad43100890046124834b02ae4c0c19291d2800f001ca8d400f80320354003c0070cc6169c78780070e321c440088019010d001e041801b002a077c00c8539004a14fc026863d09de008472180072b0655d466f82310d1223cc35685bd2ae20cbcab380ad30221a3c1918c25188e5f94b44868307ee059c28a81a1087a003cbcd8fad04ea40fc020400f80220e3c0128265001e006405f8f1d1b06258c73a8bcf00020ddc2c587470e9e1f548c09083040e3f8a026c01b002a006429c853f004a6044007965f000e01342a880211c8613748f485bb032e011a026c0192aea006c0ef87072b06337c1188011010d008600d8015004a003c0c58286803700541fb801b002a001c0128265001e004405f912f009e016c01090431d82413403f85bf28f21d1c3a6915b0f120f842788545095e413ca518f76804310f400a85150036013c02d8011225e0094132800f003202fc02e8e071cc2469472b8021009a5c8a02ec01b009e0f2402d8011225e1a0c0348ec320b2125402e40698d06016c008912f004a099455a805d1da256ec74c405d804a099400780bf00ba01fc83195bb1ef501769a78097099a420202dc00f002200941328019017e387c7908e911e5e3c9403f934f07921a0c55a8f22809f006c795801b002244bc00780150a2a0094132843d017e41747659079209201fcb91858d269e01367c8805b270d00867038e612966395a00dc025004e044400a8079246600840e2801100324c9200ac00f0022104400a800f004a006400d95673022063a00dc01b0b720064ac18007004a0684007855d050601d40ca97a90742020c38a863d087e409a00dc015000e00940d0800f009a15dc00d826f009e195402e806901120bc4bd99405093a409a044c0192b0616ac17540698aee09bc044800f004a597c00c81a10d020c0c10585af0432469c131405d8aee001c08d8654809f01342db804d0b56003c00c81a1009a006c044804f036215dc00a80252cbe082a027c019004a09940d08011009e0bc4494900c809f005400c9583000e009400782e505d609f410c82630626032a00dc01b0049013600a800f004a597c00c9575000e06842c3804d0c56211c13791830509013600a800f004a597c2c380192aea001c0d08011009a46c4137828506ba341c9b1827d0989013600a80192b06001c01282650342003c00880790aba0a0c1d08075032a0d74bd4804d03620bb4027815d11ad013e346867b084630e2026c00f004a597c00c958303420044174804d19ce057408c82f0809b06840088b7113ca2d5417984748037003c1414015801e00940088ab70505001e00a8685000d00560d08025275e5984003843d0c9e006c2fb8015025e0e6c07b4015800e1924326801b01ce1c6400a80250342003c00c82f1009a156c13993a92b060a047b38318809b0bc438c812d0b5e013a00dc007002a068400d86650ce60dea00dc025275e001c3278731001e0044086855105021a7c350835b2f5e2d6cbc34015800e0064b1c864f015d001e00380030035001e003855d0049001e00a86d1065e001c0018079034210f40418d450dba519c81f914e802b1cc400382ef004a06840078019245e1a44277801505e258e40d24015a45e156cad481a50029001e22980252df2006c034832f004a5be4003805d034201e4b19952b016a2b0c02689e4816b068402e80252df2003c00c843d00d2) (q (ReplayFast.packedGroup 6 0x193403580150d06003c03786ed03f61a7c2d481fd2246083456e84b880df19c40f68222802b00543648197038a3c3200ac0150dc601ac327800300f23c7c7e7802b00f23c7c04c8451270d005603785f70a2a00540ab89ed296a27aa00ac6490c9a01bc0738003002a295451f8a530006586c08840158c92193403780e7034e17dc38c851500d618ec08181cb002a046408d812d06d602ac220815d0ab21cac40d88172a9a20043fd8803075a125c22b8537017e57dc14b811d09d6059200ac1cb00d6040c324864d00de039c0d38515088200545cf8b330ab20dac0528819103a1dbc3ab817915f601c415f8b79018e0324353872f02da04e48bb4071a67a2ac200ac64d0c9201bc0d38441039601ac08180030c9e01e407386e30a2a01c403b8301057e3c7400a8b8316622be419b809116d25d7403f8750802b072c08185590e560d944118015027202440b6807515c101de220810300ee2e0c598968f1f1601fc3a889f680ff1e743f587fd1006476ca8e823d075a529c19380f1173237e414b8b9280e3193432481a7088201ac08180e70bee1b8c03f8aaf00e204fc5bb407f820601de395815e80e32cc4b478aaf232e5f8c5ac875105fa1e7490c8869035a0804bef406f8d923c32035c06b0c9e05a4324864d00061cc45268b7100de0cbc19e833315e62d8c03b800f0dda1454038407790f215444768251038d01c65c6818f034e039c2208b2d171e478c94c406f8c9e05a45b88003149a063c03586490c9a1cc45c68b8f26ce4b2494b85150a361f145c5884100de15442fb887680df198c94181c680d7193c5c6864f02d22dc40018a4d0d422d8c199869f1716063c28d92c9171d013e526804f16c5016e29e806e80a713b402d40138026085a026c1f3088d011e3898046807f127c23c403d84f203d2014c0b91e09009e63580fe80470dac16482cb029500860a7851b2a19007e1f28160802f1144be84015a2f6067c0fa400f802a003c4ec95350b96007c00b800f002a54d42e5822324da00844ec80d31a225bfc040802b080a424401384bf2e36008a013cee90bb22e3c5c6891d1659008e00b8223005610a400a800f080a0084a9a85cb1a225bfc0408efb13b2131c01180ed275a0b0c1dd847e804700ac00a800f13b2034c1b18015001e1014a9a85cb13b2034c77992e72075005e00780152a6a172c111926d004227640698d112dfe02042cb85d9046a05fc21e8405037a424400b971908fe2e3c5c68b2d0bf63ba4975401faf264c3200bc17f036e073a007c01700d6005410582570006176407981bf00ee07e42fb832f0446182400f800f04262bec98695d707dd003e00f801700d60054105825700ee088c30480f3037e07e419785f700061764011800f08960132007c5d9001e113c0f580dd274e5ab2007c5d90c22003c42293a725821d6406e97e91681008e00f801700d60054105825700ee088c30480f3037e07e419785e703aa000c5cf8223002a1764011929d004e021c226810c804f009cb57922b089a146c0654027968600fc5ed81270a360842011c25d004600a401383e505ce2e3c292923b176e3ff2014cb43167646ac072402394ca04348d58a5c803f005c03580150416095c03b82230c1203cc0df81f9065e17dc2cb800327da30d450681c903564a9400f8afb004600a453f8a43021a26bc52e844d014a4ed4b0089f680532ccc013c027028a032c11f851b1ff9009e048828d1d9a146c5df40238bb2302c5418b4d025209ec5e0401f8bb2575c0f4801500d61764308884510761dd43ac879d0f62007c0118ae9046602944fb4023b01a008c07089da80474ddc05289f713f9007e09580b5026e4ed40a340178006005403585ed01e604cc0df82b72d9a01cc31e97f10d42088c62d809314f607a400a806b0bb200ac2019383002e2ac4517861100fe00a200bcef10455005600a85f100e617cc03585d9002e007cbf897950535007e00a802300e617c400b81e50056100c20285eb044617cc00f832f1441007e859827f04ca4a74013801f090208a411c4027812e1cf497a401f849e09240c9912b007a0304bf284ef0772056a00bc06b00a5005601186830446007c00a801703d23e7c01540178046009ca2f801b080a041442a40158bd6075430c82250046099400a945f23ce3e1ca178643195e3dda00ac0150c32099403581e900561014201900d23ce3e1c11c8f1311ae0814a1786371efd005630c802304ca005400b912f03d200ac20283f92e023e1c78988d7285e18dc20c404394aa05d45b5403d804e045a011c06b017a16dc0118d9b003610f40cb84050806034c0eb9091007a010c0389263097e02dc23383d1043101c677485d9171a020c5c7404380d6043c021403d8b6e075c30c85eb08060fe42028197004608942cb826500e2007c7c3803d1e26235ca179363083102f62cb806b14f601cc05e802b122a079205ec40302ed02ce0cb802a8127182405e811480ab1d0c02a406d86a228b2025c3f50de2065a01fc1ff024d001687a8237000a4dec2cd81b92846162401f81a1009616dc049857d0c9601b41fe83f5174a10e41188fc1261a00aa036d4230b1200fc025859b000a43d42db80930c9615f40d0823726f606e40368107080610046cd82312a323f040b94093825e069c059407586d602940c4406f80de) (ReplayFast.packedGroup 6 0x140048e611f0a41e403982250032120425a88af209900660048e6106860012004c00500120884826400980be00141cf83cd224a41e40158683007e420483984891f0a00bc34190810b220e943ea878b005a091a002c0050d1e41e2002d079000a39848158f85045a01a4797813d0d06166c840801920e6126c8a68ecf00120114a1c907d20ae10041e5802a80d340ac0028e61209a1a0c35f8f85045a22ba002d079000a01a43ea878b1e5e3e143419081161a33b2034d04d1e5e4604341908080cf061c0ae81112386062a026c32f0099017605180c880b727bc0c380631565013601e8ef2809301cc7274039a03a0014727403580e6397a013c1e7030227840328b7900162dec39288e111ca00e43ee88411d8a2ddc0af8917002e18441ea8027006a028c05085df02ce1cec07e8a1e807306045bc800b16f61c9440e93f116ed009e524966116f2009c024819f0072016a024c00f0e560604228930b2f0a2dec0108b74804f2de40c0804916f6009c29380eb165101265bc872b030211444f09661009a2d7c02e959e804f2de40c084512cc2009c5bd8527261201740248b5e807306040d1881d0eae2de439589e125d22de40c084512a560314048816f15de019c0e0835d0071019e177853d0c9e00740df405d903a1d5c4118367029a016c5bc872b030211444f0921f03665f8c5b98b512b922a9202dcb790e56060422889e11652029495b81350abe01d4411404d8d4254ac007853d0ae101260e08aee807359845bb89e1030223944708b7b020203ec0148b5f0a4e473c0138aef001e478c9828b288053149c8e7881910921dbc40b87b11046114439383672fa64ffc0a697670d2e470c04686c30c42047c03a80290335009e5bb89e103022dec0488727122d002e013800b04960bbc01e832f043900a6051807c804f007403587310d22197c332800f247a1b9c48c800b0006016c03c917108ee092c06d8089054210047ad400b803a00a4032800300d6003c00581970072012429e9519007a003c001807b069a14f402681950e6201ac8b887150d361a740ea8303004e53cc02e83eb021604c4057940880bb191c9bd8b36804f14f4bc884c10c8e3b6c1d491ad004e07da024c0950569002e1118003001600e60358731247a366c02d88791f5a0362005c00f000601ac963800b2a3214f404a80791c51002e33c800f000600f403587310dba1c549a6869d00164dec0848b3680530074032842d009200f4197844d2d5e00740328003036200e401e832f2c12003c226806500d61abc01481a50a2a156440d881d0fb61d5c1ea80c5073e089c04882b0809300f4197844d2d5e000c5244039a04e0bfc0678b788053003c01e832f00d6069428a8559103620643b3876f01ae0502010c06b1a01007601e832f0006007401081e900522924b578a5280531cc40f4800f00d60994001934d0a2a00f41979337005249849448180805305745bb872d02a5008600e82650006003c01e806b069207a401081a50a2a00a401c8b3114a605745b492df173d00e601e832f00d61cc402481d1007215640c5812d102e08fc3d892bd22e202fa024c11114aa4c7451f4029807a0d241118029019a182433185b9033100e604892891e2e2daa010c1e9007a0d2400e8003001e0cbc03586af0042294c0ae88fb11ee2da45578b9f039a02440a68067265e1c0406280f90eaa1d443a987590fb61e4c3d8876f108a0f541e9817d024200e41f9885906220c3c02e87cd0486037c11780490e6d0086001803d065e01ac3988021023204440c5872b03a205342af956d102e207437e91710f62210418880bf0c2209c49434021800600f419781db0042291c5168a5500ce579440e91df0eae210437e80c50c2209c4089402183b600f4197806b0e6200840488069103a1d5c062806722e22ab2034c06b0e620aac2ac8b9b0a2a466a00ec003007a0cbc03f806915f2052451c8f0b151607a40e896af15de0d2457d8aed2bca1cacbc183b7029a206c40b881d2e2e00748ef83ad15e21e4c3d8875710821bf47dc8311018a1844100821480d3000c007803d065e01ac398835300de294c0ae8b77155e019c0f480690a2a1b9c34f8b990a3e2e3427689eb1f863adc5c9406980de003c035873100d245c45cc406980de2abc01e834d16d20d4c5bb815d0006294c197869901024aec0349527173d01a65bb815d007a0cbc99b90410e5a01a43d980bb2d6502060ae8067100e20243ab87bb200e1fc495e8b8327022cc2037c03d06a6000cb30834d001e0cbc03586af01060204b8f85152456079c5af8559029a20643b7817b0a7a01ba040d6610d261a7c040851b029e06d491588e5030223840f38b5f00ce1564a868113102e206440e808d011e1ec4401876f0eae0c3c27b817b019247b406f85c307be028c9a44083865e28a432c8110810302fc32c8b7480ff01fc035800f034a020401e86d10c790206007806b2a3214540f482bf007a0cbc04086090165020609d81ba80ff000c007803d065e2be40a4844d00fe5abc577407f947200f4197806b06922bec57681a50e56053428a8b05032257e2010c091004101de081923680df0254b57952a807b00f4035800f110100f6001806b001e1bbc998806f00f201cc00782291ca639447318e611c3e00f4703406f8802006a035c7310c9e)))) (q (q (ReplayFast.packedGroup 6 0x5401c814902220d44bca815711125c3c17781710452567201cc03b0bf652d40064023807a4c5c1aa8a3880370034292801b007617ec7a2401b801a074401d81e90a4a5d1441187c90046006c8d480268037008c00d80150292059c240800d00761cac07789c3060248c40318a8a8037010c011800d03a200ec0f485252e8a20743ab88170f621cac00793172602006c17e8301000a00e4081923124a2050c02d833b169d00e600681d103d227bc4ef81571126223c4ee89b5029a0cec9fe92fd0922011c152808f00f9006e0b38481008601e49809317004600340e8803b03d21494ba288190ede5fc478e832f00360cac01c4043801a074401d81e90a4a5d1440c876f09020054570812d262e010c59a402385de01240288023004e00340e8803b03d21494ba288230f92059c02b92c9261e0f1c1b282f300be016cb108b5c80af009c987818680470bbc028800d03a200ec0f485252e8a20643b781670902015c98097f1065e00e4011818b0132602201ccb6d00ee27ba011c02305f60bbc02b97f1065e4c0400681d1007607a42929745102e1ec439580392c1227744ef89e306d2053434b93fd0bf2034201cc0572602003401d81e902ce1cac936823d2386006c01c402385de015cbf8832f2602014402e80231565017603982ef00a200342928167090201742a28dfa804700340e8803b03d21494ba288190ede26d40118aa280bb00ec0f4802b001a0744114821f075a5e0a02bc2ef2fe20cbc00a8149001a58244e14051801a074401d81e90a4a5d1440b8803002a003c01e8731003a01ac019891900a24c5c1a48af715ea21bc5764051807a0cbc00681d1007607a4292974510461f249468026809300340e8803b03d21494ba288230f9200545708049262e00f4013804b865e4a32024c12d002a2b8400681d1007607a4292974510321dbc2408b352e8e009c021c0431536012403189d2809300ec0068525025a0d944e9404780c20172021c16711120d141b79809164d00ee0f4801515f6003401d8027008e0d4c0218ba2808f00ec0138119002a2bec4449317156227b403180731ca2011c0528b3326024fcc8614047801a00ec013801515f64c5c5d189ed111204640ed839100e1010e47f890302320d141a880428083003c143403b93da003422c8ab101521cbc1ba811905de5e6c0618b33014a40f201cc15f13bd005e29c8159002e064a019c06b22e1007e006903d13dd005e28694150821004eacf89ee801b010401c82ef0076011c5c189eb001a2e7c01c82ef2e9e2e84392805714a601440ae93ed11121cd40d7834516d21a5c0a6801316b2005c0918b3124da08f497e87b50f721d9c400877500662e341cc825f00ca2e4c05c89fb0cba133c074804b2bd20502009cb9f02ba0becbe58ff516620a8c10085fb0f3e4ffa006c03905de606c4f58039155e4c5c5d0823b0cca1cd40ae806300ae294c028804717060bbc0f48b6921ae1a5c0a68049014a2cc4304926d00265f2c03981c311c646b465f8e1f001a007c298809480930124bf1405785a200e2028c15d03a627aa024c1a90ea1011e20a8222807300e40248072807300e40238049008207a40078e610056088c3428051004e4c5c17e80851742086c1fb800880a32e7c0248aaf02ba011c39681d92082321401f8b30809301040238039173e07a40ae8049004e1cb4702890525222e0c0cf81a3014a2cc40e0937b00d24bb45b4820100ae08f45ac832f0ec501261808038807700ec4f540398072393c023c15d00ca27aa01cc03903be094c4f59201007500e602f8039073e409c0398683044a0b8a01dc03b0083005457c403b82ba009c5cf872d00764cd45ac403b804e00ec020802f166101060ae8b9f03d2009c00580650076074c2fd87f10ef61d443ab82010f3a1f14ad497df23b64a4c0d6823d065e3f146919323278e13bc023403b82ba2abc6f48063009100ce18286af14a6435c011c14d0ded006e4ef8103148d005e2fd80a506d6008c0194015801e00543418040802b005400d80170e6a0014132803b05c23a7c22e8fcd241a094c1b085610482142403f403b802e1cd4002804104ca1a3c0c1845d1f9a01449068361048201fc01d80810ac253bcbb0403b892a162c020808310a21f4c8fa803b0749020e2c594250ac640542f086b7171e126480b40818b1632bca12401788ba5e0474f800504ca0d8c44a80170bc21adc99b407f9ee209dc75d401b80360054132817327b9005600793dd0d060052020c00f27b9005600a800f0dde01040018265058a0074b8f923d06020b8411486408083000c007801500f201ac0208169003a4b72020c2650e624d3200ac0150036145400780050006099400e807504f2010429e840100f25b641078a4d2512063a03ac01d1d9501be348864b0ca209548294069a4da088a022c3e5032d00fe100824c805f4bb41114017802e00b60018186802f000c0168223082a003c002802f002e08246ed8be102be40f448b80f90062028401f4017805e1cac0ce82ef2fba003c0028223082a000c01680650e56245c00b80a102be03e40188027007f00ac0b396af08b20cbc13c8193013632741fb874722b64f6c7bd402f80062e82016c02d089a113c607402d81ee112c06a4019954a07941a08a2c800f0fd4003905e8013398c35b8e5e800b) (ReplayFast.packedGroup 6 0x3200cc00d00322aca008c00f0036003401d8011004e4b2419791cf10461f2400e8023260a009c01d889105f2444a008c023002207a401487350cca5f2c1c682fd1fea00ac0d7806f0d62065c034821f0c1232fa014c01702d1008e006803b0036008cba7802725920cbc01e40238036003401d91cf10461f241778e05262e009a00ec02f0023006c00e801116ba4c5c00e800d0076473c41187c900222d740018a450036003c01392c92ed60cbc9828b4e802300744ee800d0076473c00e802310461f240148a452fc2009c00d801111ce2d3a014c00d0076473c00e802311b2235440c876f03b6006cba38027260222245a7832f301203ec010402390461f2440e8757001a076c00d803b03d22a844ee80632fc60be48f6809f004e2d4c98093f30c122d3c8b097d514890076006803b03d2007401392c910e20cbc179803d065e006c00782810492444a00ec01b003a008c98b800d0076473c40e875703b600a45c3805b030900a601d801b26022db400691cf102e200c10d83d725760f945ce4023803600749f99301001a00ec8e78817100620740ed8023148e00a4525821b07ae0f9495d8a5080531d5c10381848047007400d9301001a00ec8e7881d0eae205c4018289002e07a40118aa300522d8405397e313bd00a610d83d707ca4a9c5b34023a39e2064424876f102e1ec40ed872b0d2e5d9cbe991c327fe0cec8cf91f72ab20a9ca428796803b006c980800d002e07a439a82bf27e64fb40b48301035e0e6412f801d0cba2e5c527832b16c9007600d9301001a00ec8e7881b0f5a00fc15f93f311120cbc00b816906024fb40d787350732097c00e82d503de008c5cb8a4f16ca23bc15280208047003401d91cf10361eb401f801b2602093415f93f311120cbc00b816906024fb40d787350732097c00e812305aa4d4c112880103d2005415484d1072a038c0118b6d14ae3c5c1d9808f011a00acaa880e91f05008e071800d0076473c40c884910361f6c00b872b03d2008c523941100ca32842ef8a1d07a9008e0718623072a07bc006801700761cac007802103e21ea40af87f9000a00cc2304021a39e20643b781db00520404c04401d801a00ec8e7881910921dbc40d880103b61cac4ef89ef134a279ca0897670d2e602415485df011e3f6c49c401b802a270c0068149007600848e7881d0eae006c013872b03d2008c51c801d065e222478580c502de057a00ec01d002a2bf401680231472270c0068149007600848e788190ede205c3d881db116622dc00b803315ee010c57693ff3012037cbb380310051010e00b801515e614c40a4803b001a4a7494d8af107ae0e1a019c5db0bbe473c40c88490ede205c40187eb2b4e544434a84f5254e00c407d808d23ee26cc30f884b22b61fcc41287372676117c1da951c803b00540118a39001a052401d8021239e20643b788171006006c013801715e6003c18a806b007a007457b8eb1065e569c57680f92c2e14f422b84c0805b005400681490076008498d40238036009c00a800d029200ec01091cf103a21043ab81e902ce078401193ed15163c2c0628611002a05244e1803b03d2003401091cf103a1d5cbf180a115fa206c3ed80170bbe287c1ea40218042006c01381e102ce145400680150292076c00b8af30076270c01188f902b2014c57a812525a2206c3b393ed1e1649ec0a04021802a003451c92e50a362bdc007801b004e1ccc019401b802e0054579800f06ea008400d807b25c9006e0f4800d0116008428a803b002a05244e1801b001a24dc58a961b2b9a0cbc570866522560272010c03b002a05244e1800d0e56011c006801513860dd401d814903d2006c0218ae110e2573433282ef013a06b4964804d00060164197818c803700340f4801506ea25040544017807600540068017004205248e788230f92012400d836d004d006e0168049003600540108a39001a00ec39581e924025c3c4e18f0b05de5674575402d802a00840068017007605248e788191092006c51c872b065e000c1a38afd15da1a5ca0885db002a00840248a8b001a005c01d8149239e20743ab881b0ece076c016801b03d2270c78597e3018a044c0d1824500620502024c0150042052400d8a39002e00ec0068049065e4b240254049802a008400d8a390092012ebf080268093003400b803b002a00840a491cf10461f240168ae1003628e4395837525923814177803d00b2270cae68665013a06b40c6804781f2057a010c017001a00ec0f48021004e0774ba288230f92012c020403991220bdc8894021801a005c01d801b27e604448e7881d0eae076c451889f090207a400a8079134a0084516820700e6011cbf180c50f4a02849bf80fd0e7500869f9801b005a28fc9808a47002a008c52b8697001a269400b803b0222473c40d87db0ece076c0f4888905f60cbc522925b02462014032849507a9005e00d8481001a1454291851700a2005c024803914ad005e00685170a46006c240800f002e295c0108a50802f003401d8027001e000c0c38533162a0cbc00b83d707ca0e1c5c34051801a148c00d80151472000c57e4049a3ca1a7c0018a5080731894299402d801a00e4291801b0076586c0168110807300ec2fd81e9001a00e401381dd2d89010e006803b002a586c0a440398076006c006872b03d2)) (q (ReplayFast.packedGroup 5 0x3408881d10a4e4c2c1a088171032009c3d8876f10925fc419783450316019c34b93ff301247dc01880ac80170034004800b0222006c01d81e900ea061c248818b02ae00440139301236604b2008c1e906820032005c00900364ebc00b818f03d2002c29f802b1d9a009494e819680170024005812d00364ebc00b818f0316004401381e106a21cd4b8793ed084e02c40b88155004a080c29f8eac8023002400d93af030e07a4851800c8017002400d8017031e003c9f9802702ae00640c5800b05de0bdc0f181550cca1a9400893c28033006c007876a802300240ab801b27e6009c00582f703c60554976819680170024006801b27e6009c9d78187066a07a4ac2400980120cbc00540098012008a005c0410035002600d801106a6002c00480a50076003439581e9003d004600d8009007600340078281047a476c4a287a08013002c004801b262e2cd2005c00d0076004400988c300760044005800d03b61cacb8b8a2c80274fcc00d4011801e002400d8017165a004451f979506a214fc342816a8023002c0f4800d0a4e4c2c40e875700122a6c01d81e90056003c002800d03b6005c03989d300c6452401a91ed07ee100472b80371ca5002e004801b001a00ec39581e927e6222419783450016232446689d3147e2c9c293814d004203ec582400b80364fcc357800d00761cac0f4800b103e473cacf8356801717ec94f40098016007400482ef00360d4c00893f3001a00ec39580188013002c00d801d06a6004428a93f3002600340048a570a362e74014800b003600741a9800900224fcc0f4802b1566003452b851b173a004c28a873500e60d5c02d91b71c9e06b417a8b5d2a42011402a40098016006c00e83530022003c28a93f300260034293802d00da001439a807306ae081c8db8e4f001206bc17a86510c9629140a8878f20a500b600d80110a2a002c9f98163002600a69f681ab035e46c42dc8fde803b002c00e97f08027145400d8017001a293428d85271716004c5c8401d85de006c005801127e6003401d872b262e00660ce835680271a7c8f2400b8036004c01d800f001a5a7cadb800b0026000c01d8027002e0034395800f0322013a009c00f0076009c00d800b000a00440068937162a0cbc35e802f05022d7412482f32225002e01d80270022145400681db0e56004c0b397470a36002c00c8b9d184e2e1c94e92251629004e005802700760044006872b03d200740168519156600a470287c7103e004a016c011004e00345568c7100530bdca19401d804e007400c800d134a0bdc638401d8036553c013801d0072008e013803b162a003200ec1e90152) (q (ReplayFast.packedGroup 2 0x4c2c40d87670682009c000830105fa05540b890ed02ad001600082ef03d2003400980a9004d0006004800f000a061c0f4802b0016005c0c7801b002a0034008816727e614fc00080270e8e1d3c8ad87d523ea001c35e96ae800f003c00280072095004601d800f000a00240c385df0016006c00b81e9002a) (ReplayFast.packedGroup 1 0x5c004818f003607a4006800f0002000c088803d062a4c5c19780bf059e009a000c009030e07a400680050222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34366 : (runProg 6 (evenMask 217) (s34366,get4 s34366 0) p34366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h120 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7424,(R u1 Z4 1)⟩,⟨Z917,(R Z5006 u76 76),Z917,Z917⟩,⟨(R u102 Z1961 102),(R Z5851 u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2846 127),(R Z6713 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4006,(R (R Z7566 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5186,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2136,(R Z6072 u70 70),Z2136,Z2136⟩,⟨(R u124 Z3110 124),Z6857,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z470,(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z7777 u44 44),Z470⟩,⟨(R u124 Z1438 124),(R Z5349 u120 120),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2331,(R Z6220 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3241 63),(R (R Z7022 u44 44) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R (R (R Z4822 u26 26) u90 90) u112 112),Z704,Z704⟩,⟨(R Z1631 u24 24),(R (R Z5561 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),Z6490,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7504 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z967,(R Z5046 u76 76),Z967,Z967⟩,⟨Z2004,Z5967,Z2004,Z2004⟩,⟨(R u49 Z2921 49),Z6739,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4134 u26 26) u90 90),(R Z7655 u44 44),(R u15 Z302 15)⟩,⟨Z1181,(R (R Z5222 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2167,Z6112,Z2167,Z2167⟩,⟨(R u127 Z3154 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4542 u120 120),(R Z7845 u44 44),(R u15 Z517 15)⟩,⟨Z1492,(R (R Z5412 u112 112) u120 120),Z1492,Z1492⟩,⟨Z2358,(R Z6332 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4902 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1726 36),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2575 113),Z6568,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R Z7256 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R (R Z7522 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1027,(R Z5098 u112 112),Z1027,Z1027⟩,⟨(R u36 Z2036 36),Z6000,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2988 u26 26) u60 60),Z6777,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z366,Z4270,(R Z7678 u44 44),Z366⟩,⟨Z1341,Z5260,Z1341,Z1341⟩,⟨Z2185,Z6147,Z2185,Z2185⟩,⟨Z3199,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u44 44),(R Z4698 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1516,(R Z5460 u112 112),Z1516,Z1516⟩,⟨Z2393,(R (R (R Z6382 u24 24) u44 44) u88 88),Z2393,Z2393⟩,⟨Z3325,Z7121,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R Z4937 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R (R Z5702 u112 112) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6610 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7281 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z147,Z3875,(R (R Z7544 u24 24) u88 88),Z147⟩,⟨Z1074,Z5140,Z1074,Z1074⟩,⟨Z2108,(R Z6031 u70 70),Z2108,Z2108⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6804 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4377 u26 26) u90 90),Z7714,(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5313 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2230,(R Z6188 u82 82),Z2230,Z2230⟩,⟨Z3221,(R Z6978 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),(R Z4780 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u90 90),(R (R Z5524 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2510 49),Z6423,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R Z7181 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R Z5751 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,(R Z6655 u44 44),Z2768,Z2768⟩,⟨Z3661,(R (R Z7318 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7469 u44 44),(R u65 Z19 65)⟩,⟨Z940,(R Z5011 u76 76),Z940,Z940⟩,⟨(R u102 Z1971 102),(R Z5859 u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2852 127),(R Z6718 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u120 120),Z7634,(R u65 Z239 65)⟩,⟨Z1129,Z5193,Z1129,Z1129⟩,⟨Z2144,(R Z6079 u70 70),Z2144,Z2144⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6870,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4420 u26 26) u90 90),(R Z7798 u44 44),(R Z484 u26 26)⟩,⟨Z1464,Z5365,Z1464,Z1464⟩,⟨Z2341,(R (R Z6238 u24 24) u88 88),Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R (R Z7027 u44 44) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,(R Z4846 u120 120),Z713,Z713⟩,⟨Z1655,(R (R Z5566 u26 26) u90 90),Z1655,Z1655⟩,⟨Z2541,Z6519,Z2541,Z2541⟩,⟨Z3495,(R Z7219 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R (R Z7508 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5053 u76 76) u112 112),Z973,Z973⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨(R u113 Z2943 113),(R Z6743 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4158,Z7660,(R u15 Z318 15)⟩,⟨(R Z1257 u26 26),(R (R Z5228 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,⟨(R u127 Z3165 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4638 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5420 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2367,(R (R Z6354 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4914 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1756 102),Z5607,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6580,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3560,(R Z7265 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R (R (R Z7526 u24 24) u44 44) u88 88),(R u1 Z104 1)⟩,⟨Z1051,(R (R Z5104 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2040,Z6006,Z2040,Z2040⟩,⟨(R u124 Z2992 124),Z6787,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4313 u26 26) u90 90),Z7684,(R Z378 u24 24)⟩,⟨Z1350,Z5267,Z1350,Z1350⟩,⟨Z2189,(R Z6152 u44 44),Z2189,Z2189⟩,⟨Z3209,(R (R (R Z6953 u24 24) u70 70) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z591 u44 44),(R Z4733 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1530,(R Z5495 u112 112),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6387 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,Z7133,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4945 u76 76),Z758,Z758⟩,⟨(R u36 Z1822 36),(R Z5728 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2732 113),Z6623,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,(R (R Z7286 u44 44) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3880,(R (R Z7548 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z1082,Z5165,Z1082,Z1082⟩,⟨Z2113,(R Z6043 u70 70),Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z6811,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4392 u26 26) u90 90),(R Z7726 u44 44),(R u65 Z440 65)⟩,⟨Z1390,(R Z5323 u112 112),Z1390,Z1390⟩,⟨Z2240,(R Z6198 u82 82),Z2240,Z2240⟩,⟨Z3225,(R (R Z6987 u44 44) u70 70),Z3225,Z3225⟩⟩,⟨⟨Z676,Z4792,Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),Z5827,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2788,Z6668,Z2788,Z2788⟩,⟨Z3670,Z7341,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R (R Z7491 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z950,(R (R Z5032 u76 76) u112 112),Z950,Z950⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5935 u44 44),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6723 u70 70),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z261,(R (R (R Z4066 u26 26) u76 76) u90 90),Z7645,Z261⟩,⟨Z1167,Z5200,Z1167,Z1167⟩,⟨Z2154,(R Z6087 u70 70),Z2154,Z2154⟩,⟨(R u124 Z3120 124),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4456 u112 112),(R Z7818 u44 44),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R Z5370 u120 120),Z1471,Z1471⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z7033 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4879 u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5571 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6540,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R Z7231 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R (R Z7513 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z5066,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2022,Z5984,Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R Z6754 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4200 u26 26) u90 90),Z7667,(R u79 Z334 79)⟩,⟨Z1274,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1274,Z1274⟩,⟨Z2175,Z6132,Z2175,Z2175⟩,⟨Z3185,(R (R (R Z6932 u24 24) u70 70) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),(R Z4659 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1502,Z1502⟩,⟨(R u102 Z2379 102),(R (R Z6364 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7094 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4920 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1773 36),(R Z5640 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7270 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R (R Z7532 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1058,(R (R Z5110 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2050,(R Z6011 u44 44),Z2050,Z2050⟩,⟨(R u124 Z3005 124),(R (R Z6795 u24 24) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4320,Z7695,(R (R Z400 u70 70) u88 88)⟩,⟨Z1362,(R Z5295 u120 120),Z1362,Z1362⟩,⟨(R Z2214 u44 44),Z6166,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3213,(R (R (R Z6958 u24 24) u70 70) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4747 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1540,(R (R Z5510 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6396 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z7154,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R Z4951 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5734 u112 112),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u113 Z2743 113),Z6632,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R (R Z7293 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3886,(R (R Z7553 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1086,Z5173,Z1086,Z1086⟩,⟨Z2121,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2121,Z2121⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6825,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4400 u26 26) u90 90),(R Z7754 u44 44),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z5332 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2295,(R Z6204 u82 82),Z2295,Z2295⟩,⟨Z3229,(R Z7005 u70 70),Z3229,Z3229⟩⟩,⟨⟨Z689,(R Z4810 u120 120),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5535 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6460,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4983 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R Z5834 u112 112),Z1913,Z1913⟩,⟨(R u102 Z2798 102),(R Z6675 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3686,(R (R Z7400 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7499 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5039 u76 76) u120 120),Z961,Z961⟩,⟨Z1989,Z5959,Z1989,Z1989⟩,⟨Z2912,(R Z6730 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4106 u76 76) u112 112),Z7650,(R Z271 u38 38)⟩,⟨(R Z1176 u88 88),Z5207,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2163,(R Z6102 u82 82),Z2163,Z2163⟩,⟨(R u63 Z3140 63),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4498 u112 112),Z7829,(R Z510 u90 90)⟩,⟨Z1481,(R Z5400 u120 120),Z1481,Z1481⟩,⟨Z2351,(R (R Z6295 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4894 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6551 u44 44),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3524,(R Z7241 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R (R (R Z7517 u24 24) u44 44) u88 88),(R u1 Z44 1)⟩,⟨(R u116 Z1016 116),(R (R Z5074 u26 26) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2028,Z5995,Z2028,Z2028⟩,⟨Z2961,(R (R Z6765 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4260 u26 26) u90 90),Z7672,(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R Z5243 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2179,Z6139,Z2179,Z2179⟩,⟨Z3195,(R (R Z6941 u44 44) u70 70),Z3195,Z3195⟩⟩,⟨⟨Z573,(R Z4680 u112 112),Z573,Z573⟩,⟨Z1509,(R Z5450 u112 112),Z1509,Z1509⟩,⟨(R u102 Z2383 102),(R (R Z6374 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),(R Z4929 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R u124 (R u116 Z2688 116) 124),Z6603,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3595,(R Z7274 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R (R Z7538 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1069,Z5127,Z1069,Z1069⟩,⟨Z2084,Z6023,Z2084,Z2084⟩,⟨(R u63 Z3035 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4371 u26 26) u90 90),Z7704,(R Z404 u88 88)⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨Z2223,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2223,Z2223⟩,⟨Z3217,(R Z6973 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R Z4765 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1547 u90 90),(R (R (R Z5517 u26 26) u90 90) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2476 u44 44),Z6404,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3397,(R Z7163 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R Z4960 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1891,(R Z5743 u112 112),Z1891,Z1891⟩,⟨Z2753,Z6639,Z2753,Z2753⟩,⟨Z3652,(R (R Z7311 u24 24) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z3994 u26 26) u90 90),(R (R (R Z7559 u24 24) u44 44) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1096,(R Z5179 u112 112),Z1096,Z1096⟩,⟨Z2131,(R Z6063 u70 70),Z2131,Z2131⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6837,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z459,(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7761 u44 44),Z459⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R (R Z5336 u26 26) u90 90) u112 112),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2326,(R Z6212 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R (R Z7017 u44 44) u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,(R (R Z4818 u26 26) u90 90),Z693,Z693⟩,⟨(R Z1627 u24 24),(R (R (R Z5539 u26 26) u90 90) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),Z6472,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z885 u26 26),(R Z4990 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1953 102),(R Z5844 u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2814 63),(R Z6686 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,(R (R Z7404 u24 24) u88 88),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7429 u44 44),(R u1 Z5 1)⟩,⟨Z922,(R Z5007 u76 76),Z922,Z922⟩,⟨(R u102 Z1962 102),(R Z5853 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2847 127),(R (R Z6714 u70 70) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4018,Z7568,(R u65 Z232 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5187 u112 112) u120 120),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2141,(R Z6075 u70 70),Z2141,Z2141⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6859,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨Z472,(R (R (R Z4411 u26 26) u90 90) u120 120),Z7778,Z472⟩,⟨(R (R Z1441 u76 76) u90 90),Z5352,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2338,(R Z6227 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R Z7023 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z707,(R (R (R Z4823 u26 26) u90 90) u120 120),Z707,Z707⟩,⟨Z1644,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1644,Z1644⟩,⟨(R u113 Z2537 113),Z6492,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7505 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5047 u76 76) u112 112),Z969,Z969⟩,⟨Z2006,Z5972,Z2006,Z2006⟩,⟨(R u49 Z2932 49),Z6740,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4135 u26 26) u90 90),Z7656,(R u15 Z305 15)⟩,⟨Z1235,(R (R Z5223 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2168,(R (R Z6114 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,(R Z5414 u112 112),Z1493,Z1493⟩,⟨Z2360,Z6344,Z2360,Z2360⟩,⟨(R u127 Z3263 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4905 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1727 36),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2610 49),Z6571,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,(R Z7258 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3830,(R (R Z7523 u24 24) u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨Z1031,(R Z5099 u120 120),Z1031,Z1031⟩,⟨(R u36 Z2037 36),Z6002,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2989 u26 26) u60 60),(R (R Z6779 u24 24) u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z375,Z4282,(R Z7680 u44 44),Z375⟩,⟨Z1343,Z5261,Z1343,Z1343⟩,⟨Z2186,Z6148,Z2186,Z2186⟩,⟨Z3200,(R (R (R Z6950 u24 24) u70 70) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4710 u112 112) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1520,(R Z5461 u120 120),Z1520,Z1520⟩,⟨(R u102 Z2394 102),(R (R (R Z6383 u24 24) u44 44) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3326,(R Z7123 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z5704 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6611 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z7282 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z158,Z3877,(R (R Z7545 u24 24) u88 88),Z158⟩,⟨Z1075,(R Z5144 u112 112),Z1075,Z1075⟩,⟨Z2109,(R Z6032 u70 70),Z2109,Z2109⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6805 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4378 u26 26) u90 90),Z7717,(R u1 Z426 1)⟩,⟨Z1387,Z5314,Z1387,Z1387⟩,⟨Z2236,(R Z6194 u82 82),Z2236,Z2236⟩,⟨Z3222,(R Z6980 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z660 79),(R Z4781 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1552 u90 90),(R (R Z5525 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2511 49),Z6426,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R (R Z7183 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R Z5819 u112 112),Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R Z6656 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3665,Z7333,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,Z7472,(R u65 Z20 65)⟩,⟨Z941,(R Z5029 u76 76),Z941,Z941⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z5863 u112 112) u120 120),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2855 u120 120),(R Z6719 u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z244 u70 70),Z4046,(R Z7638 u44 44),(R Z244 u70 70)⟩,⟨Z1142,(R (R Z5194 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2145,(R Z6080 u70 70),Z2145,Z2145⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6874 u44 44),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R Z485 u26 26),Z4438,Z7799,(R Z485 u26 26)⟩,⟨Z1465,Z5366,Z1465,Z1465⟩,⟨Z2342,(R (R Z6240 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R (R Z7029 u44 44) u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,(R Z4855 u112 112),Z716,Z716⟩,⟨(R Z1656 u88 88),(R (R Z5567 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6527,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R (R Z7222 u44 44) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7510 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z978,Z5057,Z978,Z978⟩,⟨Z2013,Z5979,Z2013,Z2013⟩,⟨(R u113 Z2946 113),Z6744,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4174 u112 112),(R Z7662 u44 44),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R (R Z5229 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,Z6124,Z2172,Z2172⟩,⟨(R u127 Z3166 127),(R Z6926 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4646,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5423 u26 26) u90 90),Z1497,Z1497⟩,⟨(R Z2369 u38 38),(R (R Z6358 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3272 63),(R (R (R Z7090 u24 24) u44 44) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4916 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R Z5629 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6582 u44 44),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3561,(R Z7266 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R (R Z7527 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1052,(R (R Z5107 u26 26) u90 90),Z1052,Z1052⟩,⟨(R u36 Z2047 36),Z6007,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u124 Z2994 124),Z6789,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4314 u26 26) u90 90),Z7687,(R Z379 u24 24)⟩,⟨Z1351,(R Z5288 u112 112),Z1351,Z1351⟩,⟨Z2203,Z6155,Z2203,Z2203⟩,⟨Z3210,(R (R (R (R Z6954 u24 24) u44 44) u70 70) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z618,(R Z4735 u76 76),Z618,Z618⟩,⟨Z1534,(R Z5499 u112 112),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6388 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3376,Z7136,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z759 15),(R Z4946 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1825 36),(R Z5729 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2733 113),Z6624,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R Z7288 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,Z3881,(R (R Z7550 u24 24) u88 88),Z173⟩,⟨Z1083,Z5167,Z1083,Z1083⟩,⟨Z2115,(R Z6044 u70 70),Z2115,Z2115⟩,⟨(R u127 Z3061 127),Z6818,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4395 u26 26) u90 90),Z7733,(R u65 Z441 65)⟩,⟨Z1392,(R (R Z5327 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2241,(R Z6199 u82 82),Z2241,Z2241⟩,⟨Z3226,(R (R Z6996 u44 44) u70 70),Z3226,Z3226⟩⟩,⟨⟨Z678,(R Z4795 u112 112),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6454,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R Z7192 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5828 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2789 102),Z6670,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3680,Z7379,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R (R Z7494 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z951,(R (R Z5033 u76 76) u120 120),Z951,Z951⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z5954 u70 70),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R Z2883 u24 24),(R Z6724 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z268,(R (R (R Z4067 u26 26) u76 76) u90 90),Z7646,Z268⟩,⟨Z1168,Z5201,Z1168,Z1168⟩,⟨Z2155,(R Z6095 u70 70),Z2155,Z2155⟩,⟨Z3124,(R Z6889 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R Z507 u76 76),(R Z4458 u120 120),Z7819,(R Z507 u76 76)⟩,⟨Z1478,(R Z5393 u112 112),Z1478,Z1478⟩,⟨Z2347,(R Z6276 u44 44),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4880 u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6543,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,(R (R Z7233 u44 44) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R (R Z7514 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1004,Z5068,Z1004,Z1004⟩,⟨Z2024,Z5990,Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4257 u26 26) u90 90),(R Z7668 u44 44),(R u79 Z335 79)⟩,⟨Z1277,(R (R Z5234 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2176,Z6134,Z2176,Z2176⟩,⟨Z3189,(R Z6934 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R Z562 u76 76),(R Z4660 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1503,Z1503⟩,⟨Z2380,(R (R Z6366 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3294 127),Z7107,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4921 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1774 36),(R Z5643 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2635 113),Z6595,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7271 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R (R (R Z7534 u24 24) u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z1059,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1059,Z1059⟩,⟨(R u102 Z2060 102),Z6014,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3008,(R (R Z6796 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z401 u70 70),Z4324,Z7696,(R Z401 u70 70)⟩,⟨Z1366,Z5297,Z1366,Z1366⟩,⟨Z2217,Z6168,Z2217,Z2217⟩,⟨Z3214,(R Z6970 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4754 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1541,(R (R Z5513 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6398 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,(R Z7158 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5735 u120 120),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2744 113),(R Z6634 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R (R Z7307 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3919 u26 26) u90 90),(R (R Z7555 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1093,(R Z5174 u112 112),Z1093,Z1093⟩,⟨Z2125,(R Z6054 u70 70),Z2125,Z2125⟩,⟨(R u124 Z3100 124),Z6827,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4402 u26 26) u90 90),Z7755,(R u65 Z450 65)⟩,⟨Z1400,(R (R Z5333 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2300,(R Z6207 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7008 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R (R Z4813 u26 26) u90 90),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5536 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6462,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4984 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5839 u112 112),Z1923,Z1923⟩,⟨(R u102 Z2799 102),(R Z6682 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3697,(R (R Z7401 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7501 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z964,(R Z5041 u76 76),Z964,Z964⟩,⟨Z1990,Z5960,Z1990,Z1990⟩,⟨(R u49 Z2914 49),(R Z6731 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4110 u76 76) u120 120),Z7651,(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5208 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2164,(R Z6103 u82 82),Z2164,Z2164⟩,⟨(R u127 Z3151 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4502 u120 120),(R Z7833 u44 44),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,(R Z5404 u112 112),Z1482,Z1482⟩,⟨Z2352,Z6302,Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z7070,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4895 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6552 u44 44),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3531,(R Z7244 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R (R Z7518 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5084 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨Z2965,Z6769,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4262,(R Z7673 u44 44),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z5246,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2181,Z6140,Z2181,Z2181⟩,⟨Z3196,(R (R (R Z6946 u24 24) u70 70) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z577,(R Z4684 u120 120),Z577,Z577⟩,⟨Z1510,(R Z5451 u120 120),Z1510,Z1510⟩,⟨Z2384,(R (R Z6375 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3321,(R Z7113 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),(R Z4930 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R Z5689 u112 112),Z1809,Z1809⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6604,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3596,(R Z7276 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7539 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1070,(R Z5134 u112 112),Z1070,Z1070⟩,⟨Z2104,Z6024,Z2104,Z2104⟩,⟨(R u63 Z3036 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4372 u26 26) u90 90),(R Z7707 u44 44),(R (R Z405 u70 70) u88 88)⟩,⟨Z1375,(R (R Z5307 u112 112) u120 120),Z1375,Z1375⟩,⟨Z2224,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2224,Z2224⟩,⟨Z3218,(R Z6975 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z656 79),Z4768,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1548 u90 90),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2477 u44 44),Z6411,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3399,(R Z7166 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4962 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R Z5744 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z6647,Z2755,Z2755⟩,⟨Z3654,(R (R Z7313 u24 24) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3996 u26 26) u90 90),(R (R (R Z7560 u24 24) u44 44) u88 88),Z194⟩,⟨(R Z1100 u24 24),Z5182,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2133,(R Z6064 u70 70),Z2133,Z2133⟩,⟨(R u124 Z3107 124),Z6838,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z460,(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z7762 u44 44),Z460⟩,⟨Z1425,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1425,Z1425⟩,⟨Z2327,(R (R Z6214 u44 44) u82 82),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z7018 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,(R (R Z4819 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1628 u24 24),(R (R Z5541 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6474 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z887,(R Z4994 u76 76),Z887,Z887⟩,⟨(R u102 Z1955 102),Z5846,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2815 63),(R Z6688 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3710,(R (R (R Z7406 u24 24) u44 44) u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7433,(R u1 Z12 1)⟩,⟨Z924,(R (R Z5008 u76 76) u112 112),Z924,Z924⟩,⟨(R u102 Z1964 102),Z5856,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2849 127),(R Z6715 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4028,(R Z7623 u44 44),(R u65 Z237 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z5189 u112 112),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2142,(R Z6076 u70 70),Z2142,Z2142⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z6864 u44 44),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z7787 u44 44),(R Z482 u26 26)⟩,⟨Z1447,(R Z5359 u112 112),Z1447,Z1447⟩,⟨Z2339,(R Z6228 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z7025 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z709,(R (R Z4825 u26 26) u90 90),Z709,Z709⟩,⟨(R Z1653 u88 88),(R (R (R Z5563 u26 26) u90 90) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6495,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7506 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z970,(R Z5050 u76 76),Z970,Z970⟩,⟨Z2007,(R (R Z5974 u24 24) u88 88),Z2007,Z2007⟩,⟨Z2935,Z6741,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4136 u26 26) u90 90),Z7658,(R u15 Z308 15)⟩,⟨Z1247,(R (R Z5224 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2169,(R (R Z6115 u24 24) u88 88),Z2169,Z2169⟩,⟨(R u127 Z3163 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4630,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,(R (R Z5418 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2361,Z6348,Z2361,Z2361⟩,⟨(R u63 Z3266 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),Z5601,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6575,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3553,(R (R Z7260 u44 44) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R (R Z7524 u24 24) u88 88),Z88⟩,⟨Z1046,(R (R Z5102 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2038,Z6003,Z2038,Z2038⟩,⟨(R Z2990 u26 26),Z6780,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4298 u112 112),(R Z7681 u44 44),(R Z376 u24 24)⟩,⟨Z1345,(R Z5264 u112 112),Z1345,Z1345⟩,⟨Z2187,(R Z6150 u44 44),Z2187,Z2187⟩,⟨Z3201,(R (R (R Z6951 u24 24) u70 70) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z589 u44 44),(R Z4718 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1528,(R Z5484 u112 112),Z1528,Z1528⟩,⟨(R Z2397 u112 112),(R (R (R Z6384 u24 24) u44 44) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z755 79),(R Z4941 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R Z5706 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6612 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,(R (R Z7283 u44 44) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3878,(R (R Z7546 u24 24) u88 88),(R u36 Z159 36)⟩,⟨Z1076,(R Z5145 u120 120),Z1076,Z1076⟩,⟨Z2110,(R (R Z6035 u70 70) u82 82),Z2110,Z2110⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6808,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4379 u26 26) u90 90),(R Z7718 u44 44),(R u65 Z434 65)⟩,⟨Z1388,Z5316,Z1388,Z1388⟩,⟨Z2237,(R Z6195 u82 82),Z2237,Z2237⟩,⟨Z3223,(R Z6981 u70 70),Z3223,Z3223⟩⟩,⟨⟨Z669,(R (R Z4785 u26 26) u90 90),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5526 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2512 49),(R Z6430 u44 44),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3433,(R Z7184 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4972 u26 26) u76 76) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1899 102),(R Z5820 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2778 u38 38),Z6659,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3666,Z7336,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R Z7481 u44 44),(R u65 Z21 65)⟩,⟨Z948,(R Z5030 u76 76),Z948,Z948⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5865 u112 112),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R Z2880 u52 52),(R Z6721 u70 70),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z249,(R Z4058 u76 76),Z7639,Z249⟩,⟨(R Z1153 u24 24),Z5195,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,(R (R Z6081 u44 44) u70 70),Z2146,Z2146⟩,⟨(R u124 Z3116 124),(R Z6876 u44 44),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z492,Z4440,(R Z7803 u44 44),Z492⟩,⟨Z1468,Z5367,Z1468,Z1468⟩,⟨Z2343,Z6260,Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R (R Z7030 u44 44) u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4856 u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1657 u88 88),(R (R (R Z5568 u26 26) u90 90) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),Z6536,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7227 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R (R Z7511 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z984,(R (R Z5059 u26 26) u90 90),Z984,Z984⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4178 u120 120),Z7663,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R (R Z5230 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2173,Z6127,Z2173,Z2173⟩,⟨Z3175,(R Z6928 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4657 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5424 u26 26) u90 90),Z1499,Z1499⟩,⟨(R Z2370 u38 38),(R (R Z6362 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3273 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4917 u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5634 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6583 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R Z7267 u44 44) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,(R (R Z7529 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1053,(R (R Z5108 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u36 Z2048 36),Z6008,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u124 Z3002 124),(R (R Z6793 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z386,(R (R Z4315 u26 26) u90 90),(R Z7692 u44 44),Z386⟩,⟨Z1355,(R Z5289 u120 120),Z1355,Z1355⟩,⟨Z2204,Z6163,Z2204,Z2204⟩,⟨Z3211,(R (R (R Z6955 u24 24) u70 70) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1535,(R (R Z5503 u112 112) u120 120),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6394 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,(R Z7140 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4948 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1831 36),Z5731,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2738 113),Z6628,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R Z7289 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z179,Z3882,(R (R Z7551 u24 24) u88 88),Z179⟩,⟨Z1084,(R Z5168 u112 112),Z1084,Z1084⟩,⟨Z2116,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z6822,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4398 u26 26) u90 90),(R Z7736 u44 44),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5328 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u124 Z2271 124),(R Z6200 u82 82),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3227,(R Z7003 u70 70),Z3227,Z3227⟩⟩,⟨⟨Z679,(R (R Z4799 u26 26) u90 90),Z679,Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5531 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6456,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7195 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),Z5831,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6672,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3683,Z7393,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R Z7495 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z952,(R Z5035 u76 76),Z952,Z952⟩,⟨Z1977,(R Z5956 u70 70),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6725 u70 70),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7647 u44 44),(R Z269 u38 38)⟩,⟨Z1171,Z5202,Z1171,Z1171⟩,⟨Z2156,(R Z6096 u70 70),Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z6894 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4460 u120 120),(R Z7823 u44 44),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,(R Z5394 u120 120),Z1479,Z1479⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z7046 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4885 u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6547,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7234 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R (R Z7515 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u116 Z1005 116),(R Z5069 u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2025,Z5992,Z2025,Z2025⟩,⟨(R u113 Z2956 113),(R Z6762 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4258 u26 26) u90 90),Z7669,(R u79 Z340 79)⟩,⟨Z1280,Z5239,Z1280,Z1280⟩,⟨Z2177,Z6135,Z2177,Z2177⟩,⟨Z3191,(R Z6936 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z567,Z4676,Z567,Z567⟩,⟨Z1504,(R (R Z5430 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2381,(R (R Z6370 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7108,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,(R Z5659 u112 112),Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6598,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7272 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R Z7535 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1063,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1063,Z1063⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6015,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R Z3016 u90 90),(R (R Z6797 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4369 u26 26) u90 90),(R Z7700 u44 44),(R (R Z402 u70 70) u88 88)⟩,⟨Z1367,(R Z5299 u112 112),Z1367,Z1367⟩,⟨Z2218,(R Z6176 u82 82),Z2218,Z2218⟩,⟨Z3215,(R Z6971 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),Z4757,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1542,(R (R Z5514 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6399 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3394,Z7159,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z764 15),(R Z4955 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5739 u112 112),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u113 Z2745 113),(R Z6635 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R (R Z7308 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3978,(R (R Z7556 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1094,(R Z5175 u120 120),Z1094,Z1094⟩,⟨Z2128,(R Z6056 u70 70),Z2128,Z2128⟩,⟨(R u124 Z3101 124),Z6828,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4404 u26 26) u90 90),Z7758,(R u65 Z452 65)⟩,⟨Z1402,(R (R Z5334 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2318,(R Z6208 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R (R Z7011 u44 44) u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,(R (R Z4814 u26 26) u90 90),Z691,Z691⟩,⟨Z1606,(R (R Z5537 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6464,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4987 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1951 102),(R Z5840 u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2801 u120 120),(R Z6683 u44 44),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3701,(R (R Z7402 u24 24) u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7502 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z965,(R (R Z5043 u76 76) u112 112),Z965,Z965⟩,⟨Z2001,(R Z5962 u82 82),Z2001,Z2001⟩,⟨(R u49 Z2917 49),Z6733,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4128,Z7652,(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),(R Z5218 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2165,(R Z6104 u82 82),Z2165,Z2165⟩,⟨(R u127 Z3152 127),(R (R Z6910 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4522,(R Z7836 u44 44),Z512⟩,⟨Z1483,(R Z5405 u120 120),Z1483,Z1483⟩,⟨Z2354,Z6304,Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4898 u112 112) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6555,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R (R Z7252 u44 44) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R (R Z7520 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1023,(R Z5085 u120 120),Z1023,Z1023⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R Z2986 u60 60),Z6770,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z346 79),Z4266,Z7674,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),Z5251,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2182,Z6143,Z2182,Z2182⟩,⟨Z3197,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4694 u112 112),Z579,Z579⟩,⟨Z1514,Z5456,Z1514,Z1514⟩,⟨(R u102 Z2391 102),(R (R Z6376 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3323,Z7114,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4933 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z5694 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩,⟨Z3613,(R (R Z7278 u44 44) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R (R Z7541 u24 24) u44 44) u88 88),Z139⟩,⟨Z1071,(R Z5135 u120 120),Z1071,Z1071⟩,⟨Z2105,Z6026,Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R (R Z4374 u26 26) u90 90),Z7712,Z406⟩,⟨Z1376,(R Z5309 u112 112),Z1376,Z1376⟩,⟨Z2225,(R Z6184 u82 82),Z2225,Z2225⟩,⟨Z3219,(R Z6976 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4770 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1549 u90 90),(R (R Z5520 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2478,Z6412,Z2478,Z2478⟩,⟨Z3412,Z7169,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),(R (R Z5747 u112 112) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2757,Z6652,Z2757,Z2757⟩,⟨Z3656,(R (R (R Z7315 u24 24) u44 44) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4000,(R (R Z7562 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1111,(R Z5183 u112 112),Z1111,Z1111⟩,⟨Z2134,(R Z6067 u70 70),Z2134,Z2134⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6843 u44 44),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z463,(R (R (R Z4408 u26 26) u90 90) u112 112),Z7765,Z463⟩,⟨(R u124 Z1427 124),(R (R Z5339 u26 26) u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2328,(R (R Z6215 u44 44) u82 82),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R Z7020 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,(R (R Z4820 u26 26) u90 90),Z695,Z695⟩,⟨Z1629,(R (R Z5559 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6486,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4998 u76 76) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1956 102),(R (R Z5847 u112 112) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2824 63),Z6695,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3716,(R (R Z7407 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7437,(R u1 Z18 1)⟩,⟨Z937,(R (R Z5009 u76 76) u120 120),Z937,Z937⟩,⟨(R u102 Z1967 102),(R (R Z5857 u112 112) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4034 u112 112),Z7633,(R u65 Z238 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5191 u120 120),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2143,(R Z6077 u70 70),Z2143,Z2143⟩,⟨(R u124 Z3113 124),Z6865,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4418 u26 26) u90 90),(R Z7789 u44 44),(R Z483 u26 26)⟩,⟨Z1452,(R Z5360 u120 120),Z1452,Z1452⟩,⟨Z2340,(R Z6232 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z7026 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R Z4845 u112 112),Z710,Z710⟩,⟨(R Z1654 u88 88),(R (R Z5565 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2540 113),Z6503,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3769,(R (R (R Z7507 u24 24) u44 44) u88 88),Z35⟩,⟨Z972,(R (R (R Z5051 u76 76) u112 112) u120 120),Z972,Z972⟩,⟨Z2009,(R (R Z5976 u24 24) u88 88),Z2009,Z2009⟩,⟨(R u113 Z2940 113),Z6742,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4144,Z7659,(R u15 Z309 15)⟩,⟨Z1248,(R (R Z5227 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2170,Z6120,Z2170,Z2170⟩,⟨(R u127 Z3164 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4634 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R (R Z5419 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2364,(R (R Z6350 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4910 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1755 102),(R Z5604 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6579,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3559,(R Z7261 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R (R Z7525 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1048,(R (R Z5103 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2039,Z6004,Z2039,Z2039⟩,⟨(R (R Z2991 u26 26) u60 60),Z6785,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4302 u120 120),Z7683,(R Z377 u24 24)⟩,⟨Z1349,(R Z5265 u120 120),Z1349,Z1349⟩,⟨Z2188,(R Z6151 u44 44),Z2188,Z2188⟩,⟨Z3208,(R (R (R Z6952 u24 24) u70 70) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R Z4726 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1529,(R Z5491 u120 120),Z1529,Z1529⟩,⟨Z2401,(R (R Z6386 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3372,(R Z7132 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),(R Z4944 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1819 36),Z5725,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2731 113),Z6615,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R (R Z7285 u44 44) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3879,(R (R (R Z7547 u24 24) u44 44) u88 88),(R u36 Z160 36)⟩,⟨Z1081,Z5147,Z1081,Z1081⟩,⟨Z2112,(R (R Z6036 u70 70) u82 82),Z2112,Z2112⟩,⟨(R u127 Z3056 127),Z6809,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u26 26) u90 90),(R Z7723 u44 44),(R u65 Z437 65)⟩,⟨Z1389,Z5319,Z1389,Z1389⟩,⟨Z2238,(R Z6196 u82 82),Z2238,Z2238⟩,⟨Z3224,(R Z6985 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z671,Z4788,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5527 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6431 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R Z7186 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z811,(R (R (R Z4973 u26 26) u76 76) u90 90),Z811,Z811⟩,⟨(R u102 Z1900 102),(R Z5824 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),Z6667,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3668,(R Z7338 u44 44),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R (R Z7489 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z949,(R Z5031 u76 76),Z949,Z949⟩,⟨(R u102 (R Z1974 u70 70) 102),(R (R Z5870 u112 112) u120 120),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6722 u70 70),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z258,(R (R (R Z4065 u26 26) u76 76) u90 90),Z7642,Z258⟩,⟨(R Z1154 u24 24),Z5197,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R (R Z6083 u44 44) u70 70),Z2153,Z2153⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z6884 u70 70) u82 82),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z503,(R Z4454 u112 112),(R Z7808 u44 44),Z503⟩,⟨Z1470,(R Z5369 u112 112),Z1470,Z1470⟩,⟨Z2344,Z6267,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z7032 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4878,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6539,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7229 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R (R Z7512 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R (R Z993 u24 24) u52 52),Z5062,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6751 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4198 u26 26) u90 90),Z7665,(R u79 Z331 79)⟩,⟨Z1273,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1273,Z1273⟩,⟨Z2174,Z6130,Z2174,Z2174⟩,⟨Z3177,(R Z6931 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4658 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5426 u26 26) u90 90),Z1500,Z1500⟩,⟨(R Z2373 u38 38),(R (R Z6363 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3274 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4918 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R Z5635 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2633 113),(R Z6584 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3582,(R Z7268 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R (R Z7530 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1057,(R (R Z5109 u26 26) u90 90),Z1057,Z1057⟩,⟨(R u36 Z2049 36),(R Z6010 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u124 Z3003 124),(R (R Z6794 u24 24) u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z397,(R (R Z4316 u26 26) u90 90),Z7693,Z397⟩,⟨Z1356,(R Z5294 u112 112),Z1356,Z1356⟩,⟨(R Z2212 u44 44),Z6164,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3212,(R (R (R Z6957 u24 24) u70 70) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),(R Z4744 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z5509 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6395 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R Z7153 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4949 u76 76) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5732,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u113 Z2739 113),Z6631,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7292 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3885,(R (R (R Z7552 u24 24) u44 44) u88 88),(R Z188 u76 76)⟩,⟨Z1085,Z5171,Z1085,Z1085⟩,⟨Z2119,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2119,Z2119⟩,⟨(R u127 Z3063 127),(R Z6824 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4399 u26 26) u90 90),(R Z7749 u44 44),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5329 u26 26) u90 90),Z1394,Z1394⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6203 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3228,(R (R Z7004 u44 44) u70 70),Z3228,Z3228⟩⟩,⟨⟨Z688,(R Z4809 u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5534 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6458,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R (R Z7197 u44 44) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5832 u112 112) u120 120),Z1911,Z1911⟩,⟨Z2797,(R Z6674 u44 44),Z2797,Z2797⟩,⟨Z3684,(R (R Z7399 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R (R Z7497 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5038 u76 76) u112 112),Z960,Z960⟩,⟨Z1978,Z5958,Z1978,Z1978⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6727 u70 70),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4078 u76 76),Z7648,(R Z270 u38 38)⟩,⟨Z1174,(R Z5204 u112 112),Z1174,Z1174⟩,⟨(R Z2159 u44 44),(R Z6100 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z6896 u44 44) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4482,(R Z7826 u44 44),(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,(R Z5399 u112 112),Z1480,Z1480⟩,⟨Z2349,(R (R Z6294 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3256 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4890 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5576 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6548,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3522,(R Z7236 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R (R Z7516 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u116 Z1006 116),Z5072,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2027,Z5994,Z2027,Z2027⟩,⟨(R u113 Z2958 113),Z6764,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4259 u26 26) u90 90),Z7671,(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5240,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2178,Z6136,Z2178,Z2178⟩,⟨Z3194,(R Z6939 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z568,(R Z4678 u112 112),Z568,Z568⟩,⟨Z1508,Z5435,Z1508,Z1508⟩,⟨(R u102 Z2382 102),(R (R Z6371 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3317,Z7111,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z4926 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R Z5660 u120 120),Z1791,Z1791⟩,⟨(R u124 (R u116 Z2682 116) 124),Z6600,(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3594,(R (R Z7273 u44 44) u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R (R Z7537 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5114 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨Z3018,(R (R Z6798 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4370 u26 26) u90 90),Z7703,(R (R Z403 u70 70) u88 88)⟩,⟨Z1369,(R Z5303 u112 112),Z1369,Z1369⟩,⟨Z2219,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2219,Z2219⟩,⟨Z3216,(R Z6972 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z647 79),(R Z4764 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1546,(R (R Z5516 u26 26) u90 90),Z1546,Z1546⟩,⟨(R Z2475 u44 44),(R (R Z6400 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3395,Z7162,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),(R Z4958 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z5740 u120 120),Z1871,Z1871⟩,⟨Z2750,(R Z6636 u44 44),Z2750,Z2750⟩,⟨Z3642,(R (R Z7309 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3986,(R (R (R Z7557 u24 24) u44 44) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨Z2130,(R Z6059 u70 70),Z2130,Z2130⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z6834 u44 44),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z455,(R (R (R Z4405 u26 26) u90 90) u112 112),(R Z7759 u44 44),Z455⟩,⟨Z1411,(R (R Z5335 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2319,(R Z6211 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R Z7016 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,(R (R Z4815 u26 26) u90 90),Z692,Z692⟩,⟨Z1625,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2531 113),Z6468,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z877,(R (R Z4988 u76 76) u120 120),Z877,Z877⟩,⟨(R u102 Z1952 102),(R Z5843 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2806,(R Z6684 u44 44),Z2806,Z2806⟩,⟨Z3703,(R (R Z7403 u24 24) u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7503 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z966,(R (R Z5044 u76 76) u120 120),Z966,Z966⟩,⟨Z2002,(R Z5963 u82 82),Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R (R Z4133 u26 26) u90 90),Z7653,Z300⟩,⟨(R Z1180 u88 88),Z5221,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2166,Z6108,Z2166,Z2166⟩,⟨(R u127 Z3153 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4538 u112 112),Z7839,(R u15 Z513 15)⟩,⟨Z1491,(R Z5408 u112 112),Z1491,Z1491⟩,⟨Z2355,Z6311,Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4900 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6563,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z7255 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R (R Z7521 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5088 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u36 Z2035 36),Z5999,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6774 u44 44),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z353,Z4268,Z7677,Z353⟩,⟨Z1287,(R Z5254 u112 112),Z1287,Z1287⟩,⟨Z2183,Z6144,Z2183,Z2183⟩,⟨Z3198,(R (R (R Z6948 u24 24) u70 70) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z586,(R Z4696 u112 112),Z586,Z586⟩,⟨Z1515,Z5457,Z1515,Z1515⟩,⟨(R u102 Z2392 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R Z4936 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R Z5699 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7279 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7542 u24 24) u88 88),Z141⟩,⟨Z1072,Z5137,Z1072,Z1072⟩,⟨Z2107,Z6028,Z2107,Z2107⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6802 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4376 u26 26) u90 90),(R Z7713 u44 44),(R u1 Z414 1)⟩,⟨Z1381,(R Z5311 u120 120),Z1381,Z1381⟩,⟨Z2229,(R Z6186 u82 82),Z2229,Z2229⟩,⟨Z3220,(R (R Z6977 u44 44) u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z658 79),Z4777,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1550,(R (R Z5521 u26 26) u90 90),Z1550,Z1550⟩,⟨(R Z2479 u44 44),Z6416,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3417,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z5749 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R Z6654 u44 44),Z2764,Z2764⟩,⟨Z3660,(R (R Z7316 u24 24) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4002,(R (R Z7563 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5184 u120 120),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2135,(R Z6071 u70 70),Z2135,Z2135⟩,⟨(R u124 Z3109 124),(R Z6851 u44 44),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z466,(R (R (R Z4409 u26 26) u90 90) u120 120),Z7768,Z466⟩,⟨(R u124 Z1429 124),Z5344,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2329,(R Z6219 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z7021 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z703,(R (R Z4821 u26 26) u90 90),Z703,Z703⟩,⟨(R Z1630 u24 24),(R (R Z5560 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),Z6488,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z889 u26 26),(R Z5004 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1958 102),(R Z5849 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z6712,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,(R (R Z7409 u24 24) u88 88),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34366 ok34366)
