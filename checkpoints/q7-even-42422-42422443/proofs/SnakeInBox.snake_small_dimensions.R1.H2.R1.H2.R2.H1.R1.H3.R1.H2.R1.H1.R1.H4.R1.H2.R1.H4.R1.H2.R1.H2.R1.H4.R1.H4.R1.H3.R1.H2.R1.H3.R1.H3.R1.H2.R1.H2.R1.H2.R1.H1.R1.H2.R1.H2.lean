import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314860) (lf 7969876246530466807864) (lf 57349)) (node (lf 12349391012) (lf 1135012667535654956) (lf 12349391012) (lf 12349391012)) (node (lf 131405532717255) (lf 972882532805312532) (lf 131405532717255) (lf 131405532717255)) (node (lf 8658034745) (lf 846766893925957644) (lf 8658034745) (lf 8658034745))) (node (node (lf 24740957888523) (lf 136350381572180) (lf 24740957888523) (lf 24740957888523)) (node (lf 837769598262853778) (lf 1135012667535654964) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564384969) (lf 1004423674591936554) (lf 14564384969) (lf 14564384969)) (node (lf 1958079) (lf 1062968266563715084) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 8855301925681393827856) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 8855365002464456196160) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 1004421478253002834) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 990873288862040084) (lf 3457325) (lf 3457325))) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 122606686879752) (lf 614467) (lf 614467)) (node (lf 16980517101) (lf 945849385739436040) (lf 16980517101) (lf 16980517101)) (node (lf 3211625) (lf 8707628905994274553894) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597579) (lf 864786796906020910) (lf 882808888037507132) (lf 1597579)) (node (lf 33538124898341) (lf 136347495596076) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618214931) (lf 1004410480049553444) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 972868784883023884) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 9297861653864642740240) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 1080981565829988404) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 1062972119552196658) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018097) (lf 6272640663966070390804) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 963849490866536464) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 1080977173689270350) (lf 33539064504365) (lf 33539064504365)) (node (lf 129757741613220) (lf 81365202731016) (lf 129757741613220) (lf 129757741613220)) (node (lf 3522875) (lf 7748398213060121411620) (lf 3522875) (lf 3522875))) (node (node (lf 4362346525) (lf 1116978477548601372) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 122610042732552) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 891813885987192840) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342709) (lf 6789203553321033809962) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13221798021) (lf 138546787147828) (lf 7969939303522319876164) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 6863008546213539004462) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 860285396503117862) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067180253) (lf 882803388063301644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422724115) (lf 783705505637187600) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 109963377279030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 105015977771068) (lf 8389369885) (lf 8389369885)) (node (lf 3227913) (lf 7231925398996240449556) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 819740897712635932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 981897974504915022) (lf 106115557187741) (lf 106115557187741)) (node (lf 1621361843598311524) (lf 801722100888010760) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211591) (lf 8117396144929766834212) (lf 3211591) (lf 3211591))) (node (node (lf 1351843) (lf 102258474123308) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 105015306240012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126035163082014898) (lf 1062957271447273480) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 89620667195420) (lf 882798992432857130) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 1188959098322862084) (lf 981890282822516800) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1581201) (lf 109963377033268) (lf 1581201) (lf 1581201)) (node (lf 12618104419557713690646) (lf 105014501376038) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1007727) (lf 990895278289027084) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931262867980292) (lf 900819990696345616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 8855364999165921312826) (lf 12953526455) (lf 12953526455)) (node (lf 843811) (lf 1004413780866187334) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 7453331363877431509012) (lf 3359007) (lf 3359007))) (node (node (lf 121508719763613) (lf 109961632186396) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 1135043453861691476) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 909817289648668680) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 891802893152731172) (lf 3490135) (lf 3490135))) (node (node (lf 56628540203047) (lf 1116992771199516716) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 12818645004) (lf 13893197963) (lf 13893197963)) (node (lf 8121147447) (lf 747678904554258444) (lf 8121147447) (lf 8121147447)) (node (lf 1080953530431176720) (lf 7231970451485188653106) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 155655) (lf 105564055535660) (lf 8707755016679445807160) (lf 155655)) (node (lf 58826892337163) (lf 119860189937708) (lf 58826892337163) (lf 58826892337163)) (node (lf 1071978770998051014) (lf 122605479460884) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66527500640313) (lf 945846087204503564) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887652990688889487364) (lf 1135039058432458864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 136352864600116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 1062972119015325738) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 6125057704176870785044) (lf 8658067569) (lf 8658067569))) (node (node (lf 14563860629) (lf 109960827142160) (lf 14563860629) (lf 14563860629)) (node (lf 102816351084699) (lf 1080969471202066496) (lf 102816351084699) (lf 102816351084699)) (node (lf 860261) (lf 1062972121699680338) (lf 860261) (lf 860261)) (node (lf 3506479) (lf 6567788577942053109796) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 981894680399265820) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 105015708942344) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 828760191729549320) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 8707664934791293583398) (lf 3342697) (lf 3342697)))) (node (node (node (lf 872488965) (lf 1080959579020197934) (lf 8707755018878469062716) (lf 872488965)) (node (lf 59927477723179) (lf 1135024762163740716) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 909832139095752740) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 801734195516096524) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 864770297587662864) (lf 13892706439) (lf 13892706439)) (node (lf 4094074917) (lf 1117012562409111604) (lf 4094074917) (lf 4094074917)) (node (lf 9224371956933029675162) (lf 1004411580903374904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 1134986279256752144) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 119860189937748) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 101158827950088) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 8707628904894762926116) (lf 3440961) (lf 3440961))) (node (node (lf 532513) (lf 8855419025868775440412) (lf 532513) (lf 532513)) (node (lf 12027736550504384708614) (lf 12818645000) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17248952557) (lf 990893079265738760) (lf 17248952557) (lf 17248952557)) (node (lf 3187075) (lf 7969822195638356869162) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 1135007172595253302) (lf 8117540277710028996676) (lf 2617319431)) (node (lf 11745452175) (lf 109962840408110) (lf 11745452175) (lf 11745452175)) (node (lf 6241853525) (lf 1004406082137194534) (lf 6241853525) (lf 6241853525)) (node (lf 141304224653501) (lf 1062947375842476044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 819734300642934800) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9298086854736732602422) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 891820491177246788) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195149) (lf 801722104512135188) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 927827290380140572) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565801365660) (lf 8855401038958056620110) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315742795) (lf 891794094777597960) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 7305757420083579682852) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 5637570604) (lf 1351717) (lf 1351717)) (node (lf 118760746303684) (lf 122608163454988) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389599317) (lf 108858631045128) (lf 8389599317) (lf 8389599317)) (node (lf 119857706909763) (lf 8117540263416377835562) (lf 119857706909763) (lf 119857706909763)))) (node (node (node (lf 1138699) (lf 113263120769102) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 864793387331960884) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 1004403883382341674) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105591) (lf 972885277557686284) (lf 2105591) (lf 2105591))) (node (node (lf 10182981059645553156100) (lf 9150404794865009737744) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622839) (lf 8855419042361449857082) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 108864469794886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 8707709960891962720276) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939732) (lf 1116978477548339228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 9298276025712291807322) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930605) (lf 90166933094408) (lf 68727060930605) (lf 68727060930605)) (node (lf 3318163) (lf 7969939285930133831716) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192639614982) (lf 102260219002924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906463941) (lf 1004392886789505044) (lf 15906463941) (lf 15906463941)) (node (lf 16712130775) (lf 846758097832804364) (lf 16712130775) (lf 16712130775)) (node (lf 89620667007004) (lf 8707709977384637136946) (lf 89620667007004) (lf 89620667007004))))) (node (node (node (node (lf 1138821) (lf 119857706909740) (lf 8117540271112959230008) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 113255335444524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925775) (lf 860280998322323492) (lf 925775) (lf 925775)) (node (lf 136905708208312) (lf 1062939679260966924) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1171471) (lf 702640710196887568) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 1080977167783411764) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696388745191374922) (lf 1004410480989077554) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056889) (lf 6936714443421567451156) (lf 1056889) (lf 1056889))) (node (node (lf 14564139157) (lf 1117002668415320080) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150620029082) (lf 9150548936441364922432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 122610042863704) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 7969741127546529169444) (lf 3506487) (lf 3506487))) (node (node (lf 1826971) (lf 927827290783072284) (lf 1826971) (lf 1826971)) (node (lf 1459212463387459588) (lf 122608700391432) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175194343) (lf 909824986230177800) (lf 16175194343) (lf 16175194343)) (node (lf 3309933) (lf 7231970444888118886438) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1409392645) (lf 102265520603188) (lf 7969939299124273365052) (lf 1409392645)) (node (lf 59926403915789) (lf 1117024657037197356) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 1004421475165995044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250171) (lf 891806189405683724) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973581) (lf 981863889644126224) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1135043453861691444) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1062972119954849848) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 6789167512429386874900) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 9298122862643030704144) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 1080981571735781462) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 111055640559624) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 7305712384087305895972) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 9298239962830412316700) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 105013292728332) (lf 127008023060679) (lf 127008023060679)) (node (lf 942131) (lf 891816085010481160) (lf 942131) (lf 942131)) (node (lf 3416479) (lf 7305757423382114566186) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 102265520816186) (lf 1062958370959196230) (lf 4765048839)) (node (lf 96218744414351) (lf 1080959575597416494) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820693) (lf 1004411579695415334) (lf 6241820693) (lf 6241820693)) (node (lf 1153060609606910140) (lf 972878680487821324) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013723795) (lf 927820693310439440) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 945863686705791044) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7305739396888977145876) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280084) (lf 1080949679992438812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 9298239990318203011150) (lf 138551150198940) (lf 138551150198940)) (node (lf 7181262891) (lf 81370839941128) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 846766896878944292) (lf 3342667) (lf 3342667))) (node (node (lf 10773348927599370608674) (lf 136347495333932) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 58829979639883) (lf 108864469516300) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389435445) (lf 990907372917112840) (lf 8389435445) (lf 8389435445)) (node (lf 819744752043212816) (lf 1062942977796407338) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 2885902347) (lf 131954818703472) (lf 2885902347) (lf 2885902347)) (node (lf 32439150206995) (lf 1135009369000722484) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798002144061472918) (lf 1004410480452206634) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 909835981346619404) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 8855274904083629555728) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 927851487286640704) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 882786897804951572) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 900822190524940316) (lf 270363) (lf 270363)) (node (lf 12953559225) (lf 122608834625599) (lf 12953559225) (lf 12953559225)) (node (lf 13429788193594314407980) (lf 945847186716147720) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3490145) (lf 8117540260117842952228) (lf 3490145) (lf 3490145))) (node (node (lf 12282290311) (lf 1135009369000722476) (lf 12282290311) (lf 12282290311)) (node (lf 14765605060) (lf 1004400583371014164) (lf 14765605060) (lf 14765605060)) (node (lf 16577781975) (lf 972858889278226444) (lf 16577781975) (lf 16577781975)) (node (lf 864780749122306076) (lf 1062947375842918450) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 1204359) (lf 138549404860460) (lf 1062950674377801784) (lf 1204359)) (node (lf 1053944579064422562) (lf 1135020364117164076) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 184725470298128) (lf 1004403882979688484) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615707) (lf 846767993437601804) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 702640712344371216) (lf 5301985295) (lf 5301985295)) (node (lf 3557187605) (lf 119852807913524) (lf 3557187605) (lf 3557187605)) (node (lf 121510733439179) (lf 972882534818578482) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056833) (lf 7969732111551181389844) (lf 1056833) (lf 1056833))) (node (node (lf 972878685320429716) (lf 8043708236831480463376) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738222026805) (lf 9298276011418640646208) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 122610311299164) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 6789167521225479897124) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 9150512887853136592924) (lf 1564815) (lf 1564815)) (node (lf 15369576645) (lf 122609103093768) (lf 15369576645) (lf 15369576645)) (node (lf 16040943791) (lf 97863514603528) (lf 16040943791) (lf 16040943791)) (node (lf 3178869) (lf 8707709970787567370278) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630683653) (lf 131952334995508) (lf 8707836083671761879100) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 95663149187118) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5973385299) (lf 122606553202724) (lf 5973385299) (lf 5973385299)) (node (lf 8389501021) (lf 93465468026892) (lf 8389501021) (lf 8389501021))) (node (node (lf 10738606222) (lf 783705503489703952) (lf 10738606222) (lf 10738606222)) (node (lf 65424633258023) (lf 864791189650931766) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1004418178241675324) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 765693307493105684) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 1117024662405972080) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720617126) (lf 129749619933192) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260741) (lf 8707664933691781955620) (lf 3260741) (lf 3260741))) (node (node (lf 303139) (lf 837765192095219756) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 105014500835340) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880243) (lf 990895278289027080) (lf 16577880243) (lf 16577880243)) (node (lf 3383707) (lf 8117414162626811232298) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 1135009371618508858) (lf 1062968266563846232) (lf 13355901063)) (node (lf 1581231) (lf 9150666020136072118318) (lf 1581231) (lf 1581231)) (node (lf 48934106587159) (lf 972882534013272102) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060608667254972) (lf 882808885621522444) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14161436819) (lf 1080943082922737680) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 8043645209526441345082) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 107764958167108) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 828743702276407316) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186389) (lf 8855220867485170778140) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 1117012562409111636) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 828752495148040200) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 8117450188125295378468) (lf 3342675) (lf 3342675))) (node (node (lf 15369281669) (lf 109963377033260) (lf 15369281669) (lf 15369281669)) (node (lf 12175328519691862294538) (lf 122609640030220) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724918085474065219636) (lf 1062968266563715080) (lf 13724918085474065219636) (lf 13724918085474065219636)) (node (lf 109964250185744) (lf 7969822200036403380274) (lf 109964250185744) (lf 109964250185744)))) (node (node (node (lf 11476885643) (lf 1135020366734786638) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 963875879145439284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882133) (lf 1004418177033715754) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023663) (lf 115455700910092) (lf 2023663) (lf 2023663))) (node (node (lf 1499287) (lf 7600923328666862616592) (lf 1499287) (lf 1499287)) (node (lf 67623924949035) (lf 1080973874617516096) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 111063493050442) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 8117513229723985657876) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 900825489059872796) (lf 221199) (lf 221199)) (node (lf 17248559289) (lf 122605478772744) (lf 17248559289) (lf 17248559289)) (node (lf 16175177963) (lf 828755793682972680) (lf 16175177963) (lf 16175177963)) (node (lf 3195235) (lf 1062939679261524004) (lf 3195235) (lf 3195235))) (node (node (lf 1368229) (lf 963875879145439276) (lf 1368229) (lf 1368229)) (node (lf 15839494340) (lf 1004411578487455764) (lf 15839494340) (lf 15839494340)) (node (lf 2039929) (lf 747687700647411724) (lf 2039929) (lf 2039929)) (node (lf 1134996726765027356) (lf 8117414170323392626744) (lf 1134996726765027356) (lf 1134996726765027356)))))) (node (node (node (node (node (lf 90117) (lf 100060054863916) (lf 8117450199120411656248) (lf 90117)) (node (lf 1400875) (lf 113263120072748) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1004421474092253204) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121032793) (lf 882795691481792524) (lf 8121032793) (lf 8121032793))) (node (node (lf 24740957921293) (lf 138549404860500) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 113263120072756) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711885015) (lf 105014769811498) (lf 16711885015) (lf 16711885015)) (node (lf 9445859000902036996286) (lf 120953259130892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 9150449830861283524624) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 9150512907644345892928) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 1004423677276291154) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8707854076080038838292) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 9298023790048298139676) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 105014769303560) (lf 680003) (lf 680003)) (node (lf 16980484325) (lf 990885382684229640) (lf 16980484325) (lf 16980484325)) (node (lf 3228009) (lf 6789203551122010554406) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1335443) (lf 927837191689322542) (lf 8707746011679214305340) (lf 1335443)) (node (lf 24741897609229) (lf 138546787287084) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026183699) (lf 891802890870972452) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599027) (lf 990883183660941324) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 783705503087034384) (lf 11745222795) (lf 11745222795)) (node (lf 3825639461) (lf 1117010363385823284) (lf 3825639461) (lf 3825639461)) (node (lf 120410684874907) (lf 1004406083345154104) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 6567788569145960087572) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378251) (lf 981863889644453904) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504349) (lf 1117005970708299854) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 90162369495048) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7969759141945038684196) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 1134992876326518812) (lf 270365) (lf 270365)) (node (lf 56630687883271) (lf 120952453586952) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 909828284765110280) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 6936777505910978658346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 107763146588293) (lf 837769597188259894) (lf 8117513256112264724548) (lf 107763146588293)) (node (lf 11142328850567594852366) (lf 7084369475098456277038) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704933445) (lf 1004400584578973734) (lf 5704933445) (lf 5704933445)) (node (lf 139105067180221) (lf 972875381952888844) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5570207763) (lf 8043564121643404345360) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1080973873946427446) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 122608163815484) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 7305712375291212873748) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 837755296490553372) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 1080977167783460942) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361844068098150) (lf 828743699054886920) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227975) (lf 828752498369429540) (lf 3227975) (lf 3227975))) (node (node (lf 1368227) (lf 105557411659820) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 122607492284428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389599347) (lf 909835981346619400) (lf 8389599347) (lf 8389599347)) (node (lf 10939293740) (lf 8707746001783609655338) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 145136138895364) (lf 1080969474624847936) (lf 145136138895364) (lf 145136138895364)) (node (lf 1974465) (lf 100061195714612) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 122606687420454) (lf 119311441748167) (lf 119311441748167)) (node (lf 974959) (lf 103361072824332) (lf 974959) (lf 974959))) (node (node (lf 10182981046450943836164) (lf 819734302656217104) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 9150512904345811009594) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 1004418178912763974) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 7969840197942238478356) (lf 3408159) (lf 3408159))) (node (node (lf 121508719730837) (lf 927827290380206108) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 9150666042126304673878) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 945846087204503560) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 8707755005684329529380) (lf 3359067) (lf 3359067))) (node (node (lf 56628003266567) (lf 1135007169977434156) (lf 56628003266567) (lf 56628003266567)) (node (lf 14698504331) (lf 14966128652) (lf 14698504331) (lf 14698504331)) (node (lf 7986667575) (lf 765693303332175884) (lf 7986667575) (lf 7986667575)) (node (lf 1116982327450206224) (lf 7969840214434912895026) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 155659) (lf 113260637044780) (lf 7969903268128231079992) (lf 155659)) (node (lf 58827831894059) (lf 131954818023468) (lf 58827831894059) (lf 58827831894059)) (node (lf 999912930287337614) (lf 1062972117538930708) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445145505848) (lf 972867685371379724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9887652997286160605194) (lf 1135043456478969976) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339638579237) (lf 138551887888436) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 860288695843356722) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 6272631656766815633428) (lf 1056893) (lf 1056893))) (node (node (lf 14564139159) (lf 963880281084444688) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109979) (lf 1116998268757901376) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 990910678095855704) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 6936723459416915230756) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 1080973872201596956) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 122607894986760) (lf 1728707) (lf 1728707)) (node (lf 7449960495) (lf 846774590507466760) (lf 7449960495) (lf 7449960495)) (node (lf 3178861) (lf 6936804525309719674918) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409359877) (lf 1116988376039227438) (lf 8117477222917199183932) (lf 1409359877)) (node (lf 59926403964941) (lf 1080983764853276716) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092909203) (lf 1004413778584485924) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 828755793682972684) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 109960826814480) (lf 13892968591) (lf 13892968591)) (node (lf 4094074901) (lf 1135026961187029044) (lf 4094074901) (lf 4094074901)) (node (lf 9224371956933029609626) (lf 1004413779926663224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 7748380189865518874644) (lf 3187075) (lf 3187075))) (node (node (lf 3959644171) (lf 8043744265628499492880) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 131954818023508) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 103358119641096) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 6789203550022498926628) (lf 3473729) (lf 3473729))) (node (node (lf 1319069) (lf 9150566931048665137180) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 14966128648) (lf 118211393167559) (lf 118211393167559)) (node (lf 140753663541484) (lf 101162049536008) (lf 140753663541484) (lf 140753663541484)) (node (lf 3219847) (lf 828755796904312874) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 864793393975787578) (lf 8707836088069808390212) (lf 4764803079)) (node (lf 16040452267) (lf 1080973873409556526) (lf 16040452267) (lf 16040452267)) (node (lf 5973385285) (lf 882810541465698342) (lf 5973385285) (lf 5973385285)) (node (lf 141304224522429) (lf 846777889042399244) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403094675) (lf 837748699420852240) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1080963973643927606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 1004411581708681284) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 8707664924895688933396) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 85767544471580) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351550138) (lf 9150548944137946316878) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315742763) (lf 909808493555515400) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 7453331372673524531236) (lf 3195211) (lf 3195211))) (node (node (lf 29140078338053) (lf 117653515960364) (lf 29140078338053) (lf 29140078338053)) (node (lf 14497161414) (lf 107764957872140) (lf 14497161414) (lf 14497161414)) (node (lf 8389599285) (lf 945866977925742600) (lf 8389599285) (lf 8389599285)) (node (lf 734172510832263184) (lf 8707836073776157229098) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 2885787659) (lf 113263121031246) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 102260219002932) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 860290894329774122) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105583) (lf 990899676335603724) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 900822189719633936) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 9150666026733141884986) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 122608834904134) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 7748515297854340235284) (lf 3195173) (lf 3195173))) (node (node (lf 990895282853224602) (lf 1134992876326256668) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788228421268288241696) (lf 9298276037806919712880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792429613) (lf 1062939679260966920) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375457) (lf 8117513238520078680100) (lf 3375457) (lf 3375457))) (node (node (lf 12282355879) (lf 981886979388424236) (lf 12282355879) (lf 12282355879)) (node (lf 15906611403) (lf 860278798225293332) (lf 15906611403) (lf 15906611403)) (node (lf 16712130743) (lf 882786895388639244) (lf 16712130743) (lf 16712130743)) (node (lf 783715955829489692) (lf 8707773027779420438578) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1204357) (lf 131952334995500) (lf 972878681561825336) (lf 1204357)) (node (lf 102816082649227) (lf 981897974504865836) (lf 102816082649227) (lf 102816082649227)) (node (lf 647185) (lf 1004396186398179364) (lf 647185) (lf 647185)) (node (lf 1153058410315055288) (lf 765703198936973324) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3154255887) (lf 7084252365015470014480) (lf 3154255887) (lf 3154255887)) (node (lf 4094074931) (lf 1117005965339246644) (lf 4094074931) (lf 4094074931)) (node (lf 12765561280206010400794) (lf 1004411580500721714) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8658034753) (lf 7231862348601457147924) (lf 8658034753) (lf 8658034753))) (node (node (lf 14564139169) (lf 1135017066924834832) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150619963546) (lf 8855419045659984740416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 1062968272133914712) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 747687705076613156) (lf 3522871) (lf 3522871))) (node (node (lf 1237135) (lf 7896134290838605381660) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 108864469516296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 945853783786012680) (lf 16175194319) (lf 16175194319)) (node (lf 3342701) (lf 7748479278952925855782) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483134469) (lf 105564055535668) (lf 8117513251714218213436) (lf 2483134469)) (node (lf 59927477723149) (lf 1135039055815114796) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 990896932388569124) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846119099) (lf 945849385739436044) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140957193) (lf 1080943082922672144) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 8855274924974350483510) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 882810542942093372) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 6936741465019331723284) (lf 3252619) (lf 3252619))) (node (node (lf 12550643867) (lf 8855419019271705673744) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 1117010368754810966) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 115454223941640) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 7969795170742057713700) (lf 3178821) (lf 3178821))) (node (node (lf 1581217) (lf 9298275991627431346204) (lf 1581217) (lf 1581217)) (node (lf 118210990497927) (lf 122605478772748) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255332435) (lf 909830483788398600) (lf 8255332435) (lf 8255332435)) (node (lf 3506557) (lf 7453331375972059414570) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208351879) (lf 981886984287633466) (lf 1062960569982451786) (lf 11208351879)) (node (lf 131403384971431) (lf 1116988373153251374) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704818709) (lf 1004413778718703654) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609606779068) (lf 990893079265738764) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161207443) (lf 79170474770448) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9298276005921082507318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1004418178778546244) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 7748461254658811691028) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 1116978477548273692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551351550108) (lf 1080981565829988436) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040960235) (lf 747687700647411720) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 8707709969688055742500) (lf 3211601) (lf 3211601))) (node (node (lf 10773348923200854310916) (lf 138546787024940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033081278475) (lf 122608834625548) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389304373) (lf 115455700910088) (lf 8389304373) (lf 8389304373)) (node (lf 837759150552727568) (lf 6936804531906789441586) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 5033517067) (lf 113260637093966) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 109964048203828) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 891817740988891178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 1062958370958917644) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 9150422809263519252496) (lf 5838921751) (lf 5838921751)) (node (lf 2039993) (lf 109964048367680) (lf 2039993) (lf 2039993)) (node (lf 1876131) (lf 972888583004946506) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 8707745989688981749780) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 8855274910680699322396) (lf 270359) (lf 270359)) (node (lf 141300197728441) (lf 12817891336) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788191944845590572) (lf 990883183660941320) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3514795) (lf 972867686445547556) (lf 3514795) (lf 3514795))) (node (node (lf 15503646887) (lf 109964048203820) (lf 15503646887) (lf 15503646887)) (node (lf 15839346884) (lf 1004403881905946644) (lf 15839346884) (lf 15839346884)) (node (lf 16577781943) (lf 990873288056143884) (lf 16577781943) (lf 16577781943)) (node (lf 927831143905607708) (lf 7231970454783723536440) (lf 927831143905607708) (lf 927831143905607708))))) (node (node (node (node (lf 1335431) (lf 95668450787374) (lf 7748515319844572790844) (lf 1335431)) (node (lf 1053937981793255562) (lf 117653516222508) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 860290893927120932) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 882796790993436684) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 8043483056850111528976) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286629) (lf 131948912214068) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 1004423675128807474) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050873) (lf 8117306064141126238228) (lf 17249050873) (lf 17249050873))) (node (node (lf 118759605059732) (lf 8855364976076177129488) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738222026797) (lf 113263120121934) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676933) (lf 1062972122370768988) (lf 15906676933) (lf 15906676933)) (node (lf 3440955) (lf 6936741473815424745508) (lf 3440955) (lf 3440955))) (node (node (lf 1826959) (lf 963856087936303132) (lf 1826959) (lf 1826959)) (node (lf 13490495621) (lf 115461539381256) (lf 13490495621) (lf 13490495621)) (node (lf 16040911055) (lf 1062947375842476040) (lf 16040911055) (lf 16040911055)) (node (lf 3195253) (lf 7748515307749944885286) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630814725) (lf 136350381572148) (lf 990895279094595644) (lf 4630814725)) (node (lf 1433647) (lf 1080959575597154350) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1062954526426628132) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389500989) (lf 1062942977795899404) (lf 8389500989) (lf 8389500989))) (node (node (lf 1204243) (lf 6862972500923845558288) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 972882535489667132) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 8707628896098669903892) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 1135039060915486832) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 738671705165299720) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 6936804524210208047140) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 109962840096812) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 122606686879756) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846315731) (lf 103361072824328) (lf 16846315731) (lf 16846315731)) (node (lf 3408255) (lf 846770195413827626) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13356032135) (lf 109964049014848) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 9298239972726016966702) (lf 1433745) (lf 1433745)) (node (lf 12618104419557713788998) (lf 1004421475300212774) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1056891) (lf 891816085010481164) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 1116971880478572560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 9298023806540972556346) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 122608700686404) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 8707691946493453205524) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 819740897712701468) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 1135026961187029076) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 846766893925957640) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 882795693897973796) (lf 3359063) (lf 3359063))) (node (node (lf 125355399856260) (lf 927841584031383596) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 118760074313740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936099872574701620) (lf 120953259130888) (lf 13724936099872574701620) (lf 13724936099872574701620)) (node (lf 927831143100301328) (lf 8117396152626348228658) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 13624369291) (lf 119857706909780) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 981890277923356724) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901719) (lf 972882534281707562) (lf 8120901719) (lf 8120901719)) (node (lf 2023647) (lf 1062964968028782604) (lf 2023647) (lf 2023647))) (node (node (lf 1761431) (lf 864770298930003984) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 1117002671636545600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 122609103339594) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 945837292588253204) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 7600923335263932383260) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 105014366601224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980484331) (lf 846770192460890120) (lf 16980484331) (lf 16980484331)) (node (lf 3309923) (lf 6789167522324991524902) (lf 3309923) (lf 3309923))) (node (node (lf 12416508069) (lf 981890277923356716) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 1004413777510744084) (lf 1695823) (lf 1695823)) (node (lf 8121147497) (lf 765702099425329164) (lf 8121147497) (lf 8121147497)) (node (lf 95668450738220) (lf 846777891995222072) (lf 95668450738220) (lf 95668450738220)))))) (node (node (node (node (node (lf 548869) (lf 102265520603180) (lf 8707746009480191049784) (lf 548869)) (node (lf 32438747504683) (lf 13422460972) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 1004423673115541524) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121032761) (lf 891802890870751244) (lf 8121032761) (lf 8121032761))) (node (node (lf 24740957888517) (lf 1135026963804553306) (lf 24740957888517) (lf 24740957888517)) (node (lf 1089971177395601554) (lf 13422460980) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 122606955855914) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 1062970465587003404) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 9298023783451228373008) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 9298086860234290741312) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 115461539561554) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 1062930883168501780) (lf 3408175) (lf 3408175))) (node (node (lf 1319055) (lf 927851484870721564) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 122606955347976) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416036) (lf 93465468026888) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260777) (lf 6936777503711955402790) (lf 3260777) (lf 3260777)))) (node (node (node (lf 7158066364012550996100) (lf 95668451049518) (lf 8117459208518689669180) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 1080981565829988396) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 891817740586237988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 91266444738572) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 79168327221264) (lf 13892706443) (lf 13892706443)) (node (lf 3825639445) (lf 1135024762163740724) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029675210) (lf 882810542673657912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952513) (lf 6789149498030877360148) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959660571) (lf 1080943082922999824) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 1135020369217814606) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 93461307031560) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 8117333094534983532580) (lf 3375425) (lf 3375425))) (node (node (lf 4362346513) (lf 8855401011470265925660) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 120959097602056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584194665) (lf 945857082320945160) (lf 7584194665) (lf 7584194665)) (node (lf 3449251) (lf 6936804527508742930474) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 864791194952532022) (lf 945863680867319876) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 9297978763947629002798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 1004403883113906214) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067049149) (lf 990889780730806284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3422773267) (lf 9150368766067990708240) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 1117002670965456950) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 1062954528037240892) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 7969795161945964691476) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 864776894657429532) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 1117005965339295822) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068098148) (lf 846758097832804360) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293511) (lf 8707691955289546227748) (lf 3293511) (lf 3293511))) (node (node (lf 1400995) (lf 13422198828) (lf 1400995) (lf 1400995)) (node (lf 119310502125765) (lf 122607894986764) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121114709) (lf 945864778902454280) (lf 8121114709) (lf 8121114709)) (node (lf 102265520676922) (lf 8707755008982864412714) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 145136608681990) (lf 1116998271643877440) (lf 145136608681990) (lf 145136608681990)) (node (lf 1974417) (lf 1080963973643681844) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 1062954526560845862) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889000144529899582) (lf 1062952873400696844) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10182981059645083369476) (lf 8043600150440423374864) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 1080966172667183162) (lf 136902151184567) (lf 136902151184567)) (node (lf 876611) (lf 1004421477447696454) (lf 876611) (lf 876611)) (node (lf 3440927) (lf 8117414150532183326740) (lf 3440927) (lf 3440927))) (node (node (lf 846764701413228692) (lf 85767544537116) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 9150666044325327929434) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234301610) (lf 972867685371379720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 909817291662245924) (lf 3391835) (lf 3391835))) (node (node (lf 56628540137479) (lf 864793387331960876) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 129755190755340) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 801722100888010764) (lf 16712130803) (lf 16712130803)) (node (lf 1116999919636250640) (lf 8117414167024857743410) (lf 1116999919636250640) (lf 1116999919636250640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939433004) (lf 7969939296925250109496) (lf 77978150488493595035746308)) (node (lf 58827026554891) (lf 136352864600108) (lf 58827026554891) (lf 58827026554891)) (node (lf 1071978770998050958) (lf 860278799299035172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140754200477912) (lf 990882084149297164) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 9887652997285959254020) (lf 702640709660016656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825639475) (lf 113255335444532) (lf 3825639475) (lf 3825639475)) (node (lf 67626206978123) (lf 1004403883919212594) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067521) (lf 6567779561946705330196) (lf 8658067521) (lf 8658067521))) (node (node (lf 12416458901) (lf 981894679593959440) (lf 12416458901) (lf 12416458901)) (node (lf 7010609527555859234970) (lf 1135012667535818816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 1004423677678944344) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 7231871364596804927524) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 1117002669220626460) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 105015977410568) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 882803388063301640) (lf 7449731119) (lf 7449731119)) (node (lf 3195245) (lf 7969822193439333613606) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483101701) (lf 1135002774548742190) (lf 909830485801779260) (lf 2483101701)) (node (lf 33538124849165) (lf 1117012562409111596) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361344659) (lf 1004418176631062564) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315707) (lf 846770192460890124) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 927820693310373904) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557072917) (lf 1117024657037197364) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956382669815962) (lf 1004418177973239864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 8707610881700160389140) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 8855401004873196158992) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977645) (lf 136352864600148) (lf 35738221977645) (lf 35738221977645)) (node (lf 6912794663) (lf 107756703023112) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 6936777502612443775012) (lf 3506497) (lf 3506497))) (node (node (lf 10805813393) (lf 9298140883638609985564) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 129755190755336) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 1062950674377408520) (lf 1990771) (lf 1990771)) (node (lf 3375485) (lf 8707691958588081111082) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764852231) (lf 109963646361658) (lf 1062957271447568452) (lf 4764852231)) (node (lf 11745419407) (lf 927837186387722286) (lf 11745419407) (lf 11745419407)) (node (lf 5973385237) (lf 1004410480183771174) (lf 5973385237) (lf 5973385237)) (node (lf 139104127525053) (lf 882806686598234124) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013707411) (lf 864770297587728400) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1116992771199762486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 909834889686761540) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293453) (lf 6936804515414115024916) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 963856087935975452) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 8855419053356566134862) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449960523) (lf 945837291111350280) (lf 7449960523) (lf 7449960523)) (node (lf 3244363) (lf 7969840206738331500580) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 119852807651372) (lf 55528894341157) (lf 55528894341157)) (node (lf 14497161412) (lf 122608700391436) (lf 14497161412) (lf 14497161412)) (node (lf 8120999989) (lf 990902974870536200) (lf 8120999989) (lf 8120999989)) (node (lf 89619861700624) (lf 990885383489945642) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 5033271307) (lf 13423108180) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1080966172666970164) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 1004406082405629994) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105567) (lf 107759119400972) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 837748701165731856) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 9298239979323086733370) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 1062958376529264710) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941))) (node (node (lf 990895282651873428) (lf 8855256896282189807644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705601568) (lf 122605479125012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314408036) (lf 828753594659684360) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408225) (lf 945846088681275428) (lf 3408225) (lf 3408225))) (node (node (lf 11745419399) (lf 1080966172666970156) (lf 11745419399) (lf 11745419399)) (node (lf 15906611397) (lf 1004393986301149204) (lf 15906611397) (lf 15906611397)) (node (lf 16577880279) (lf 891794094777597964) (lf 16577880279) (lf 16577880279)) (node (lf 89620667072540) (lf 8117540267814424346674) (lf 89620667072540) (lf 89620667072540))))) (node (node (node (node (lf 1335429) (lf 136350381572140) (lf 8707836081472738623544) (lf 1335429)) (node (lf 129205167022219) (lf 1080977167783411756) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583948817) (lf 860285396368900132) (lf 7583948817) (lf 7583948817)) (node (lf 140754200232120) (lf 801731996492808204) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3154239499) (lf 900805697044971536) (lf 3154239499) (lf 3154239499)) (node (lf 29140480991253) (lf 1135020364117164084) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388745191374874) (lf 1004413779524010034) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056881) (lf 7305649324896429572116) (lf 1056881) (lf 1056881))) (node (node (lf 101165808402580) (lf 927820693713305616) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227823600260169882) (lf 9150666030031676768320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827461) (lf 1062972122102333528) (lf 827461) (lf 827461)) (node (lf 3326265) (lf 8707610890496253411364) (lf 3326265) (lf 3326265))) (node (node (lf 1564823) (lf 8043708243428550230044) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 122608834625544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194287) (lf 972875381952888840) (lf 16175194287) (lf 16175194287)) (node (lf 3285391) (lf 8117414160427787976742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 113260637044788) (lf 8117540273311982485564) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 1135043453861691436) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1089990970752647314) (lf 1004423674189283364) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298289549712696230074) (lf 972870983906312204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214731789) (lf 1116971880478507024) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796951) (lf 9150422830154240180278) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241869853) (lf 1004410481660166204) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 7231889370199221420052) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 9150566924451595370512) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 1080983770759037018) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 120952453169160) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 8117369123332002562084) (lf 3195205) (lf 3195205))) (node (node (lf 12953329809) (lf 95661001654316) (lf 12953329809) (lf 12953329809)) (node (lf 127007083520135) (lf 105014366601228) (lf 127007083520135) (lf 127007083520135)) (node (lf 7718199347) (lf 945859281344233480) (lf 7718199347) (lf 7718199347)) (node (lf 3539325) (lf 7748479281151949111338) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355835527) (lf 1080966176089964602) (lf 8117540285406610391122) (lf 13355835527)) (node (lf 131403384971407) (lf 1135002771931168814) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 945860936248999974) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 101162049536012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013756563) (lf 963849490866274320) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 900825491073138746) (lf 1515577) (lf 1515577)) (node (lf 761945) (lf 1004421477313478724) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 7969822183543728963604) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663780156267462668) (lf 1134992876326191132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1135024762163740756) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 765702099425329160) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 7748515306650433257508) (lf 3162451) (lf 3162451))) (node (node (lf 10773348927598900822020) (lf 837769590141796396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175256455500754599946) (lf 111063492804620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936103172049240148) (lf 990910671452045320) (lf 13724936103172049240148) (lf 13724936103172049240148)) (node (lf 864780748316999696) (lf 7231952437086679138354) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11476787339) (lf 1080977167783411747) (lf 11476787339) (lf 11476787339)) (node (lf 63225878470707) (lf 927847081589604404) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 1004411579963850794) (lf 1777753) (lf 1777753)) (node (lf 2056415) (lf 111057654333452) (lf 2056415) (lf 2056415))) (node (node (lf 1237139) (lf 9297996761853464100880) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 963880284305670208) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004421477716131914) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 8707754996888236507156) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 9150422815860589019164) (lf 270351) (lf 270351)) (node (lf 12953559201) (lf 14965374984) (lf 12953559201) (lf 12953559201)) (node (lf 13429788193594314358828) (lf 1062940778772611080) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3539297) (lf 8707836070477622345764) (lf 3539297) (lf 3539297))) (node (node (lf 127005875298439) (lf 927847081589604396) (lf 127005875298439) (lf 127005875298439)) (node (lf 15839494346) (lf 882810540257738772) (lf 15839494346) (lf 15839494346)) (node (lf 16577650871) (lf 81370839941132) (lf 16577650871) (lf 16577650871)) (node (lf 981874339434151964) (lf 7453331383668640809016) (lf 981874339434151964) (lf 981874339434151964))))) (node (node (node (node (lf 1204363) (lf 819750800632234030) (lf 7969876248729490063420) (lf 1204363)) (node (lf 1053944578863022218) (lf 119852807913516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 1004406082002976804) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332411) (lf 891803990382395404) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956871) (lf 8855139796094808195088) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 136347495596084) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 105015306682418) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 738671709728833556) (lf 17249050865) (lf 17249050865))) (node (node (lf 118759605141654) (lf 9150512881256066826256) (lf 118759605141654) (lf 118759605141654)) (node (lf 35738222026781) (lf 963883583377424462) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 129755190755432) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 7231889378995314442276) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627507527822) (lf 981870486714220572) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 122609640030216) (lf 15369543813) (lf 15369543813)) (node (lf 16040911023) (lf 846777889042399240) (lf 16040911023) (lf 16040911023)) (node (lf 3277173) (lf 8707836071577133973542) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11074183301) (lf 136352529055796) (lf 8707854098070271393852) (lf 11074183301)) (node (lf 25841409253391) (lf 1116988373152989230) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 1062972118612672548) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389369917) (lf 828760191729549324) (lf 8389369917) (lf 8389369917))) (node (node (lf 1543675923) (lf 7084333429808762830864) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 9298023804341949300790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 1004421476776607804) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 6789203541226405904404) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 9298275985030361579536) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 1135043458961997944) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044900) (lf 747678904554258440) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 7231952429390097743908) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 1080959575597105196) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 105014769303564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315699) (lf 1062952873400696840) (lf 16846315699) (lf 16846315699)) (node (lf 3506559) (lf 8707709972986590625834) (lf 3506559) (lf 3506559)))) (node (node (node (lf 891803995751956615) (lf 927847087293972544) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1974447) (lf 837769590141796404) (lf 1974447) (lf 1974447)) (node (lf 12617969311018801217558) (lf 990896932522786854) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1056887) (lf 945859281344233484) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 1134986279256490000) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 109963645714490) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 1062957277017636932) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 7231970434992514236436) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 837755296490618908) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 1117024657037197396) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 882795691481792520) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 8707745998485074772004) (lf 3408215) (lf 3408215))) (node (node (lf 1368103) (lf 100061195714604) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 122610042732556) (lf 14698537163) (lf 14698537163)) (node (lf 2023543) (lf 129749620686856) (lf 2023543) (lf 2023543)) (node (lf 89619862028304) (lf 828760194950823986) (lf 89619862028304) (lf 89619862028304)))) (node (node (node (lf 13624500363) (lf 131952334995540) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 1080969471201902644) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901717) (lf 1004421475568648234) (lf 8120901717) (lf 8120901717)) (node (lf 2023615) (lf 990910671452045324) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 7896071233846752313360) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1135017070146060352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 1062972121162809418) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 8117540251321749930004) (lf 3309867) (lf 3309867))) (node (node (lf 516111) (lf 864776895999770652) (lf 516111) (lf 516111)) (node (lf 565315) (lf 122606552645640) (lf 565315) (lf 565315)) (node (lf 139104396091621) (lf 891806189405683720) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342691) (lf 6936741474914936373286) (lf 3342691) (lf 3342691))) (node (node (lf 1515687) (lf 1080969471201902636) (lf 1515687) (lf 1515687)) (node (lf 5302214727) (lf 945860935041040404) (lf 5302214727) (lf 5302214727)) (node (lf 8121147449) (lf 801730896981164044) (lf 8121147449) (lf 8121147449)) (node (lf 10939170860) (lf 8707709980683172020280) (lf 10939170860) (lf 10939170860)))))) (node (node (node (node (node (lf 90119) (lf 102259078152236) (lf 7969885253729721565240) (lf 90119)) (node (lf 25841543503883) (lf 117661166649388) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532684431) (lf 105013293416468) (lf 131405532684431) (lf 131405532684431)) (node (lf 8120901689) (lf 909817289648668684) (lf 8120901689) (lf 8120901689))) (node (node (lf 9887580933094851559428) (lf 1117024659922944112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376418857106) (lf 131954818023476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006221000) (lf 1062954526829281322) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067577) (lf 129749620686860) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416376981) (lf 927851484065415184) (lf 12416376981) (lf 12416376981)) (node (lf 138001394393259) (lf 981890277923520576) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 122609640210514) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 6272640672762163413028) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 109961632448540) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 105015306240008) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1062942977795899400) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 7231925408891845099558) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1089541) (lf 963865988708352046) (lf 891816087292264508) (lf 1089541)) (node (lf 33538124898317) (lf 1117010363385823276) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 1004411579561197604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 1062940778772611084) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 819734300642869264) (lf 11745222791) (lf 11745222791)) (node (lf 33538661720085) (lf 1080983764853276724) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 1004410481391730744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1157563659344281792) (lf 6936723450620822208532) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6107144219) (lf 1116971880478834704) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 117661166649428) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 97859890413576) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 765702103586127908) (lf 3408193) (lf 3408193))) (node (node (lf 270353) (lf 9150548916650155622428) (lf 270353) (lf 270353)) (node (lf 12027736546106338197510) (lf 122610311200776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194349) (lf 972878680487821320) (lf 16175194349) (lf 16175194349)) (node (lf 3539321) (lf 7231952432688632627242) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1543577607) (lf 1116992774085738550) (lf 8707809066472044118084) (lf 1543577607)) (node (lf 11745452199) (lf 8855274920576303972398) (lf 11745452199) (lf 11745452199)) (node (lf 5704933397) (lf 860290894061338662) (lf 5704933397) (lf 5704933397)) (node (lf 141304224653533) (lf 97863514603532) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570453523) (lf 9297942718657935556624) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 927841584434233398) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 1062972120223285308) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 8117369114535909539860) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 109961632120860) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 1135020364117213262) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 882786895388639240) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 7231970443788607258660) (lf 3342663) (lf 3342663))) (node (node (lf 1466531) (lf 113254932578348) (lf 1466531) (lf 1466531)) (node (lf 13490503876) (lf 105015977410572) (lf 13490503876) (lf 13490503876)) (node (lf 8389550133) (lf 990900775847247880) (lf 8389550133) (lf 8389550133)) (node (lf 113260637044803) (lf 909820590197129258) (lf 113260637044803) (lf 113260637044803)))) (node (node (node (lf 145136608681988) (lf 1135012670153392192) (lf 145136608681988) (lf 145136608681988)) (node (lf 16174817425) (lf 1135007169977434164) (lf 16174817425) (lf 16174817425)) (node (lf 119311441649815) (lf 1062972118746890278) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105595) (lf 945863679390810124) (lf 2105595) (lf 2105595))) (node (node (lf 83418980840616371454885892) (lf 8855256889685120040976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515703) (lf 8855401027962940342330) (lf 1515703) (lf 1515703)) (node (lf 876579) (lf 1004423676470984774) (lf 876579) (lf 876579)) (node (lf 3490079) (lf 846758100785922068) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489084564) (lf 1080949679992504348) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 9298239996915272777818) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1941613) (lf 990882084149297160) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 8707773020082839044132) (lf 3490139) (lf 3490139))) (node (node (lf 10847144907794593103878) (lf 109963645501484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832722117) (lf 129757338238988) (lf 14832722117) (lf 14832722117)) (node (lf 16712130791) (lf 828743699054886924) (lf 16712130791) (lf 16712130791)) (node (lf 1134996725959720976) (lf 846774593460338738) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1106053) (lf 117658683621420) (lf 8117513249515194957880) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 138551887888428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 1004393987374891044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140754200477880) (lf 90166933094412) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9887652997286160605188) (lf 6420169578360718196752) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538661834789) (lf 981897974504865844) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072694859) (lf 882810542271004722) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034801) (lf 6789140490831622602772) (lf 8658034801) (lf 8658034801))) (node (node (lf 14563942549) (lf 1080973871396290576) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029098) (lf 8855401031261475225664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 893029) (lf 118760074444888) (lf 893029) (lf 893029)) (node (lf 3424567) (lf 7748380198661611896868) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 1135017067730141212) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139394) (lf 107764957872136) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175194347) (lf 891810587452260360) (lf 16175194347) (lf 16175194347)) (node (lf 3244397) (lf 8707691956389057855526) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 100066497314868) (lf 8707773033276978577468) (lf 4630585349)) (node (lf 59927477723173) (lf 1135026961187029036) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 972882533879054372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250203) (lf 882798990016725004) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 79170474704912) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 1135039055815114804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 122607895380024) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 6567806583544469602324) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 9150548910053085855760) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 138551887888468) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 108856348868616) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 7231925407792333471780) (lf 3522881) (lf 3522881))) (node (node (lf 12953329821) (lf 9150666010240467468316) (lf 12953329821) (lf 12953329821)) (node (lf 113812943986823) (lf 129757338238984) (lf 113812943986823) (lf 113812943986823)) (node (lf 942163) (lf 882808885621522440) (lf 942163) (lf 942163)) (node (lf 3391869) (lf 7231970447087142141994) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764917767) (lf 927843788759089210) (lf 8707773038774536716358) (lf 4764917767)) (node (lf 16040452263) (lf 9150512897748741242926) (lf 16040452263) (lf 16040452263)) (node (lf 6241820741) (lf 891817740720455718) (lf 6241820741) (lf 6241820741)) (node (lf 1153060609606910172) (lf 891813885987192844) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161191059) (lf 109960826880016) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9150548930943806783542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 1004413780731969604) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 7231952420594004721684) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 981870486713892892) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 9150666037728258162766) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8255266891) (lf 990873288056143880) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 8117414159328276348964) (lf 3293515) (lf 3293515))) (node (node (lf 10773132750418740527108) (lf 131948911951916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 108856349286412) (lf 1663051) (lf 1663051)) (node (lf 8120868917) (lf 111057654333448) (lf 8120868917) (lf 8120868917)) (node (lf 89619861766160) (lf 8707854088174666743850) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 5033287691) (lf 131954818441328) (lf 5033287691) (lf 5033287691)) (node (lf 30240126951443) (lf 1116994970222805044) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798002144061571222) (lf 882810541734133802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105535) (lf 1062957271447273484) (lf 2105535) (lf 2105535))) (node (node (lf 85771907383428) (lf 8043618164838932889616) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 9298276008120105762874) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 1062972120894373958) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 8117450179329202356244) (lf 3260709) (lf 3260709))) (node (node (lf 990895282853224596) (lf 7084387479601361141788) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11806492703664705568800) (lf 122606687084582) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429734148749317144620) (lf 846767993437601800) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440993) (lf 8707809048879858073636) (lf 3440993) (lf 3440993))) (node (node (lf 15503581351) (lf 1116994970222805036) (lf 15503581351) (lf 15503581351)) (node (lf 129757137682628) (lf 1004396185324437524) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880247) (lf 945837291111350284) (lf 16577880247) (lf 16577880247)) (node (lf 837759151358033948) (lf 8707836078174203740210) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 1138823) (lf 136352529055788) (lf 8707854095871248138296) (lf 1138823)) (node (lf 837765199679471754) (lf 1117005965339246636) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925713) (lf 1004400584444756004) (lf 925713) (lf 925713)) (node (lf 2056315) (lf 828753594659684364) (lf 2056315) (lf 2056315))) (node (node (lf 3154239495) (lf 7600761199080276983824) (lf 3154239495) (lf 3154239495)) (node (lf 3557187621) (lf 117653516222516) (lf 3557187621) (lf 3557187621)) (node (lf 12765696388745191309338) (lf 1004418177570586674) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8657969217) (lf 7748371182666264117268) (lf 8657969217) (lf 8657969217))) (node (node (lf 118757994446996) (lf 7896134284241535614992) (lf 118757994446996) (lf 118757994446996)) (node (lf 1548349) (lf 9298239982621621616704) (lf 1548349) (lf 1548349)) (node (lf 827429) (lf 120959097700444) (lf 827429) (lf 827429)) (node (lf 3359035) (lf 6567806592340562624548) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 8855364982673246896156) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 111063492804616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 990889780730806280) (lf 16040943823) (lf 16040943823)) (node (lf 3482023) (lf 846767996390572070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 119857706909748) (lf 972880880585080892) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 864786790262145070) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8929206034056095482002) (lf 105014367158308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 990885382684229644) (lf 2072701) (lf 2072701))) (node (node (lf 2214731785) (lf 1134986279256424464) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 900825490804703286) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 1004411581171810364) (lf 68725718605909) (lf 68725718605909)) (node (lf 3318163) (lf 7969759133148945661972) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 9298140877041540218896) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1135026966287581274) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 6979420168) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 801730900605157412) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 819750793317302316) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 122606552645644) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880275) (lf 972880879511109640) (lf 16577880275) (lf 16577880275)) (node (lf 3359103) (lf 7969840210036866383914) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208417415) (lf 1116994973108994106) (lf 8707836095766389784658) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 9150548926545760272430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 1004418176765280294) (lf 48934106587207) (lf 48934106587207)) (node (lf 1139548160517701820) (lf 1062950674377408524) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161240211) (lf 981863889644191760) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 864793388674187322) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337443753328672) (lf 1004423676336767044) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 900815593455075356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1080983764853276756) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 801730896981164040) (lf 15906726091) (lf 15906726091)) (node (lf 3227987) (lf 7969876235535350530084) (lf 3227987) (lf 3227987))) (node (node (lf 88255274414894044026257412) (lf 864791188308672556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094792527882) (lf 122609103093772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936103172049240116) (lf 118754235842568) (lf 13724936103172049240116) (lf 13724936103172049240116)) (node (lf 109962102702096) (lf 7305739413381651562546) (lf 109962102702096) (lf 109962102702096)))) (node (node (node (lf 13624270987) (lf 1080977171206242382) (lf 13624270987) (lf 13624270987)) (node (lf 63225878437907) (lf 105558753935412) (lf 63225878437907) (lf 63225878437907)) (node (lf 5973401685) (lf 909832139498405930) (lf 5973401685) (lf 5973401685)) (node (lf 2056383) (lf 972892974139195404) (lf 2056383) (lf 2056383))) (node (node (lf 1237127) (lf 900825488254566416) (lf 1237127) (lf 1237127)) (node (lf 33539064487979) (lf 981894682815184960) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 7969939277134040809492) (lf 3211559) (lf 3211559))) (node (node (lf 221207) (lf 9297996768450533867548) (lf 221207) (lf 221207)) (node (lf 17248559293) (lf 105013292728328) (lf 17248559293) (lf 17248559293)) (node (lf 139104396091627) (lf 801734195516096520) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 8707854084876131860516) (lf 3162467) (lf 3162467))) (node (node (lf 8486322024707295297670) (lf 105558753935404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682628) (lf 1004410478975811604) (lf 129757137682628) (lf 129757137682628)) (node (lf 9150697582724241866934) (lf 1062930883167813644) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 1080953531236483100) (lf 7969840217733447778360) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 1335435) (lf 837765199141748782) (lf 8117450201319434911804) (lf 1335435)) (node (lf 8633913991695749628042) (lf 131948912214060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834460741651) (lf 882810541331480612) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255266875) (lf 945847186716147724) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745239183) (lf 9150287701274697891856) (lf 11745239183) (lf 11745239183)) (node (lf 4094107701) (lf 138546787287092) (lf 4094107701) (lf 4094107701)) (node (lf 138003542139083) (lf 122607492726834) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050817) (lf 8707601874500905631764) (lf 17249050817) (lf 17249050817))) (node (node (lf 118759605141652) (lf 9298086833846011674640) (lf 118759605141652) (lf 118759605141652)) (node (lf 68723839311931) (lf 981897981886939214) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369543845) (lf 129757338239080) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 7305676355290286866468) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 1080949679992766492) (lf 2214830097) (lf 2214830097)) (node (lf 1026930679425286276) (lf 118760074313736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040714415) (lf 882806686598234120) (lf 16040714415) (lf 16040714415)) (node (lf 3309941) (lf 1062940778773151782) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221666949) (lf 138549404860468) (lf 1062952873401057340) (lf 13221666949)) (node (lf 61026049810471) (lf 1135002771930906670) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820755) (lf 860280998456541222) (lf 6241820755) (lf 6241820755)) (node (lf 114852675792889672121417788) (lf 846774590507466764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1812111379) (lf 900815592649768976) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 927851486615552054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820701) (lf 1004423675799896124) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 6936777493816350752788) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 85765396987932) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 963883575726997582) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621357445551800420) (lf 765693303332175880) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162439) (lf 7969822192339821985828) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 100059182432300) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 122606955347980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16309182643) (lf 945863679390810120) (lf 16309182643) (lf 16309182643)) (node (lf 3539327) (lf 7748515309948968140842) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1188959098322862084) (lf 105564055699520) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174817455) (lf 864791188308672564) (lf 16174817455) (lf 16174817455)) (node (lf 12618104419557713788950) (lf 1004423674323501094) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007735) (lf 972880879511109644) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 7084369458605781860368) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732695606) (lf 1080973874214862906) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942183) (lf 1062972120760156228) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 7305757411287486660628) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682645) (lf 864776894657495068) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 1135039055815114836) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 891802890870751240) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 7453376408669798318116) (lf 3424599) (lf 3424599))) (node (node (lf 30239724199943) (lf 1080963973643681836) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772278987) (lf 122610311200780) (lf 15772278987) (lf 15772278987)) (node (lf 8121147479) (lf 738671705165299724) (lf 8121147479) (lf 8121147479)) (node (lf 981874338628845584) (lf 8707691962986127622194) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 909820593553129611) (lf 136347495596067) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 133603213631667) (lf 1116998268757737524) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762043081) (lf 990896932791222314) (lf 136903762043081) (lf 136903762043081)) (node (lf 1958111) (lf 118754235842572) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 8043645186436697161744) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 927847081992372288) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 972892981051457618) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 8707836061681529323540) (lf 3391789) (lf 3391789))) (node (node (lf 10551816850932691550222) (lf 8855301932278463594524) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 581699) (lf 105014500835336) (lf 581699) (lf 581699)) (node (lf 16175177957) (lf 909820588183601160) (lf 16175177957) (lf 16175177957)) (node (lf 3178857) (lf 765703203097755686) (lf 3178857) (lf 3178857))) (node (node (lf 1515685) (lf 1116998268757737516) (lf 1515685) (lf 1515685)) (node (lf 5302214671) (lf 1004418175557320724) (lf 5302214671) (lf 5302214671)) (node (lf 8658034793) (lf 828752495148040204) (lf 8658034793) (lf 8658034793)) (node (lf 4496719916) (lf 7748515317645549535288) (lf 4496719916) (lf 4496719916)))))))
set_option maxRecDepth 524288 in
private def p31961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c8559117a146039236ac7690da944561be814b21621acc889c73d0daf1c8c36b511188a2111c6e8463589ea13dc31a510f89da13bc31a510d8ce619d41d58408a217037c0a8510988fa135a883c69f0ca944162c4835b0126090a881c37d0a220e4a880c06b21dd43fe287863b0ae543f6289854b037a01ac870820f21321ba287dc38709a613441e1508b8b62113406085db211609ea385c7a90e1543e60d890f7814202e208fc50f1eb9046e08d8183023d43d606c843685830d6416050ed805e0e4c02f90eb8a761cd2859c3552165439e0178392a1cb0e1c02a80ab0785438e39287038f721c0a869c187033202e2863c76d0db71ec436d50c58366430e07d811ca18318943118502a177049c24b440d89a602ac20650b58e5a1dc63b98770a16706a41b7478f81f206cc171811c8f03188409682fa8df70d7c31886f58b1e1a0a35fc4cf06be18cc341416f8b7e0364142416d82da06040b746b789d2439c2b946b38532114c06080e68d5f14340ea46aba0ca185603085c38dd614ee3d586be8043404c29d8021040113c602580628043369c29d8f3f216614142e1851b202a42d483286ed0d661b2c278900b00423ea403990ed1ca100866d390b30b86146c80a84f1201613cc276824704360e6401045c39b4e14ec79f81b92166141427984ef20021bec6d39001216613c480583810a0a1bc435b873b072514ee6d3851f200242cc278900b0702141428e901507261cdc359878f0a92170c29d856c8b8714146d390b309e2402c28e90150a3e40041c083930e661aac3bb87350d5e1e0486081bb0a5643942e185408c23185433486108a77430c28e90151b4e147c80090b309e2402c1c0850507261ccc35587770dea13cc27781f921763e3429d804903d2439415885b121c60a147ec50c38376430285dc5051b4e42cc278900b0702147c80083930e6a1abc3c090c30a8142ce017802d21a64002278c50509e20df485950b98d3a193a278c50509e242ce800851f0a363cfc80a83e72022394431c82310b4a429683285711dab435437644f18a0a431c39a87370e761abc35986b70f021e3c37884f120223b5428e90150c72169484d856c9dab141427984ef1e7e06e437dc1d5055a0aa414b8e511daa3fdc7ec81d3019a0a1c17f8fa889e342cc86387350d5e1d4c39986ab0eaa0e342788489093242948068ed50b5e109c05d83eb098e148401e80ee89e31bec6d384f109da0f941f583fb202a394405985a5083142ce229844f08863b54808900d019e42e237dc50521ea40048598da71ca200a403e8fa92176141439d86b70de21bec80a851d20ca3cfa37dc7330d561ddc37d90f520020df4728807d1f5242ec0de8069003a152c87590c51fb143d66d38e51005201f47d490bb00d2141428f8f3f20ca43ce37686b30d9643ba878c6390ae543be01490ed81660222875c4f309de084417a8286a17313c42778443217143a627490e78f161ea43bb40218a920082872c3810a9213a2871c5af0b62403406c8fd8a1c306e4019823103ad437e2a4856ea1bb152c115856ea1b70c140ce50d9872615cc86bc73721ab1e8c3c750d38a3e3cfa868c5a50a7d433e0d581b3069143360d8811ca1971cec35b90c98de24192863c505072543162b381bf0a0a16c429084e9218714ac860c1f91f1942fe2fa8105059d42f627984ef05fe0a1a85dc22b0446405428e8f3ea173403424c8434a16f1cdc359878f211316942b740218a36405428f8f3f216a404c28284eb00d20e042d280210ade42241eb50b584623942010c021002e0fec1fe83bf200d074e01a81bd044614640e950b386fa0e4c0178da6a163145401c8453072d42be2de8633050d42b622380c301cd42ae28b82ad03ad42a62fa810508dd429e0d1817f09ae1b843dc876aa14b122424c900d070616bc0618426a1471bbc369c7950da515d631384a88ae315d426d8570a1430434083819ca13f15242b9509b89ba14fa064c0cb01920672845c70b0f521e623a2d09b0de919662948745212910362cf840c8caf195c3338658800b0014001908aa13b134c2065087a10e1bea3a4c7a90e911cfe355873ea1371ea43bf50998f521bea3a2c7450a821adc3c350978e821d2a38ac0fb03391aee35d8714a12b001400090938a520e9a848c541211f1abc3c0508d8a82137c2ea47418d5e1d02845c54907ad1d5e3a687a30ead0e7e1c2839e8dfb0f5c3a786fca1131d24843c7a90f151bde3d586f6a10b0334077474f8d6e1d3a841c7a90de9076e0e081daa10314ac2a0507f819e03ba081c0ff0206009283ec10101fa009283dc0f701ea009283cc627026a12a283bc4cf07ba10320bec17d02f2186c17e863f15b31c5c3dc87ac86db0d541b64ad7819a0a124fdc1c304a2085a4f5c9fb065a0c644f584b113d127ee56b8ad9064212c44fd4ad989622b6256bc9f706422b5a83ac92708f62482839c183031605aa838c1ab01f20472837c66f0cda056c0af819ca0db06140c6816aa0d70aa47a050658372074a831c1c309ee09fc0fb5061a0c6419483050699c7e0a5c7005063853e418a833c66f0cce04cc1885065851a0a8c7965061a0c2418e14982a91e55418679d82971fa5417e02980570339417617380f90235416e82d905d005200b46ef505da0b634ec0198d20a0b700ac01880371a45) (ReplayFast.packedGroup 6 0x6140c98116a37f03e416851bd955218cc8d847118dba1c428ddc68d06d946e609a84aaa36f14dc1e051b5831a02e28d9c1270976186424b51b187ba12aa8d7c41711b646660d89198a35b0f74206417d8c3618fc0be87ad0e06090a8d5c3dd235304fc31984aaa34f06848d2c69706d9468e33082fca343161c121519f8d320db28ced0c702a5466e06e8116a333104487b8a92a32f02848c65195824a054a8c9c627095546462c68244a31f186424a516d8ebe117a8adc193023944ce26b863f22471e743b651158e761b92884c3f907e60f7426650f1a1e22a8a880c135155143f603a807d213943c623b8a9ca1db05fc3bd50e78b26103a3cfc5150f3d43662c985aaa1770eac23850ab8c3242ea849c68b0982135a846c0d90b7e0a1a11bc6ff046d422e007801901dd1efe25c916c8f7b0df486c47bb8a1242320b9c5df02e51ee60df908a8f6f0df487647b1805a1aaa3d7c69122111eae28790f08f5300bc89146f58c4a1bd237ec0730df91e960e1915a8f470d6c8994797837242aa1cbc37d072d1dce11890fc8ed30df4873476780724452398c22b22011ace1bf90928d5f06e4357436f80721aca0e7c1b9039d0d561aa836e84870d6c1214211837a0842107c1bd041d0f6e1c083da874b0dfc1d243a986fe0ea20f4c1bb03d1079e0dd81e6848b0d6c12243d787020f5a15fc359057d0af61ac82bc84830d6c12041d5837207520e8c1b903a1075e0dc81d684f706fc13d436b86aa0daa1b4c35506d10d9e1aa836687270df41c9438f86fa0e3a212c38308490e9e1bf83a68e5f1cc439747218e621c82389c7310e2505fe3b9817e8dbb1dcc36e47238ee61d9a006c72300191bce39186f28d9f1c8c36746c58e461b1235ac7690d691b363b486cc8e0f1e5c38347018f2e1c02386c7a50e191d7e3d2875e8f3b1ec43d747658f621d9238cc7b10e311bfe3d886fe8ef31ee43bc46b98f721ae23b1c7b90ec51d6e3dc875a8e2f1ee438b47958f2a1e723a6c7a30e991b2e3d186ca8ea71eac3a947778f521dda354c7a90d511d563d487548ccb1efc332477d8f7619923bdc7bd0cc91de63db866489d31de427447778eee13a2373c77d09d11b963bd84e882ff1b9c0bf46e18dca05fa35cc6e102fd003635c800c8d6b1ad400646b18d620032356c6ad00191aa6354800c85f70d5c17d42fd86ae0bf21eac38107a90f661c083d8884f0e0c213517f838a45fa8bcc1a922f1458e1af91628aeb133c2ba513d86ba44f2890c4d1224144fe1af913ea2970e2c8a550b38d3242ca88dc551223543d62df90f4a1630df485850e18a264382857c1c7215d1e061ab8780a0f3132483c425786c6095a10bc1c5042d086e0e2821a8433071410c44a5899e12921f2c38907c92b5e0e38ad68817134c205440989a61022207c4d3081d0b361b082cc85a30d8416842d386c20b4a217c38b085d0c561af8314861f0d7c187430d86be0c320fbc1c303ed08760e2821c93f701d44fd4281838e0a02142c1c7050910de1c5843688630e2c21843c1870e0f02239c4d108e511c6268847088df134423742cb86c20b2a167c361059d0a260e382888507071c1414287838e0a1a10fc1c5043d0f0e1c383c2877f0e1c1df43bb870e0eea1dec387077910d61c5843488d71344235446d89a211b21bdc35d06f546362c99076895b133c25644a9899e12a2253c4cf094d12ae26784aaa2fb0e1c8be517b85d645ea8b8c48122e145261c59148a257071489550a989a242a20b7c1c702dd42fe1b090bea317385c7c7822b1ef51b8e371817ea31312f48aa518782b206728c2c0c322251d863b987608e1f1e94387518380a606723cfc5d9072a1cec3cf51818182444a8bfc24900ea086a29ac5350c1d45f602d85370785028e05380a300490e561be8394a2f70d842f580f9059d45e634c84d6a2ef28c42088a169f37163c2d54eed9dda10e4226844b1dd53bb67cd844708863bb27cdcef708a64102219c38b08653aae8bb8eab08a63e6a8bbc44708863aa28bac33322e712fc8aa517181f6455a8b7c447208541162298447208905ce3489169083a1d8c3b287b90f621dac3ae8173221145b60929169083a1d8c3b287b90f621b643ae815102e705cc22f516b8d2211f425f915d03461dd40a886df8e621b7a8aac1a922a945a6096862122cf107424a5165836204528b1c629061d458626884868b1f16442c78502a2bf0d8407c82caa2bb068c25f84d6a2b7091c10c51598cd219c4327511386fa00e40729113072910ce2df8432a2af13442f883b108e110ce06c8432a2ab1a6426b90b506d9454e093841d09250c461af8310a2a306040c58114a29f06240cb8114a29b45140d5818b02d1452e0678434a293133c268842ea28f14d4298868284f306fc13c5145835604528a1ca27083a28b28a0c38b019e10ca89fc62906211bd634e86f4a27b1a7c1bd513b871610ca89cc5290096150489bc063226b1e1c361c7690d8544ce0498244a26306b41a284cb22590c4e1af8312a25f0d7c3148312a25b04cc0b5512b8ac601f410e51298a161502893c59d0b32140a1c8c37d072144960de806b0421448e2858394a24303ec23746fd8702154437e911aa23f00d41cb511d8302062c08b511b837a01cc10843978a220e5a39dc7690e7544660c0818b023942ae0618037055a)) (q (ReplayFast.packedGroup 6 0x44ac4748b6583d6095a3f2d1eb126a1f942658629068a04cc89f8655220e19ac481840f075624bc87a8491124e0cb4258841d206527465a7920d149e24748f592450156491c2c484170122132c49a89d111e60d1483649d1840a188409682430e0a1c6417e832113a12d3e9068a4f123a47ac265924512722d940d38b4f015629648368345068e2bac9268b14969f4834527891d23d62d9449c84cb248a498c09783f907ea0f845ae8b4f096249941d583c516c611dc41ec83d1ba944c607985e323da1ca25a7c1a714b22b8c9088aeb249a2c540d78347227a441c170862309220a0c92a4a4fa3ca293a571c21b0b2e48ca097c12f149f2d3c906891d035a45dc20884cb226202e412d8ae3012241b41308a4f040a0c5c5818589233e090a5a7d20d123a06b45188b4f099644c412d8aeb01722964102809120da09849018317162a467e38181a90e4a467a48ec91d1272104c5a7491d882e104448e52658b3e02ac2075245a48a28c2931c911082e2ce2558c0f31561496e18d91c7840a471a097d20d24b610341f5812f24c30d14910525f816641d2097c583081a0f842ab83eb07d20e24055859f06c6134c8958257038607f40f781ed03d607e4860850324be192434185b90b6e4984097926302ce060c06d526382ba0322930c02501da010a92fc16d13a249768cc9060a4b748348f2925984d2495e0d7834705da44f292aca3114b22bac56882050642494e1368fa2a4a30bf4924d24906d9493e0d4924d840a0c6c310812d233e492e17e92498e321c9a923c4171189491620b88b4a487236c1c952418ab2086a906c265241948fe8718242a4230d14908523d8352467a906c69d04ba098c91e8903116a23140d490ab123a02642c084cb0b5619cc32a8317068a467c479920d0e4948f62c0841304c6097434e923f2482491491e92430c520d142658654a48b43645815243a1b22b8a920d0d9149d48fe86c8a16a47b024c0d3869d063608148cf87250e06090c2c385aaa3d713148f5523b9222104c591523985ae23a291ac1110401472609384b922150f8e1f1813f23920c4a918c18d22fe0c4a54ec62115392a8e0928621096a0bf45518152a3ab475409c8280a41f01240f451d582de475414151e38ac208728ebc6190c7d47562de84a8a35f09b43c05199819a0a02880c0fb08e105f6102817c953b08148828a9d05f92ac62f182c087c70f8c09e84aa955b0f74333866b155312ac0c6909c8dbf1b7c0a94aa38dba1c7a54ec7190e092a4e07d90ba9513049c24a4a7f831a12aa4b4c0890d9e1cf246dc5411077423c39a44919076124446d483ba46220ec558483d816639f241dc9d1107620f4248c969035a124451e906d017120f64e888db107a2ac434e91e2907b236c4b48a89030a06bc41e8a7e95132a2446d483d93a2069c8cf872d0e461dc42098a930b26463484e8aa9096620f48bc4a8992d2124451e910114df39840598db893a346bc556483b93a20cd4907449192d2132c558849114de46645568267107529be248896923aa132c558883b94fe0cd44e8449192d2132c558868b098e2aa430c8a9d095e28f48eb8a7f035245541b691f308ee1cb42b38aa315121c8c26880fb035610e424a8491024204b41e78a6f06be067491a88db013602740b2883b07e548d620b8413155a2a4c2c983ab081148a689184d692d325a491a8a93082248a291bc333243148d687c8968a467158c84e51b18c4e46c24b4c96911b648c620b8413155a2a4c855c69d23c125a655888db12d2475c53f81a123761cb43918771082e104c2609179155a42ac544522f875e102a916c6db02a548ae2c085aaa453099455651c98436085c2b191c8a44f14740ed52258ebe1dba911c3af081d48860d5912ca43f195490ec6730b55486e176837aa4330db40a986dd0e59485e8ee8394a42b03ec23951e7824a479a909c12f026200928f3c32b23cd4846099912ea41f098c53f520d840a1c0c901520b811a15cc904c6cf0f25481e2f68682a40b16e434152038b1a090a900c03d03b547fe2a091fda11e1baa318c6310625440651e84af096644040b551fb8d521ba40eb51bb866e46ea8fcc67904ad47de2ba816f227d47d609291e78c360bf28ecc559043128f68f3826514791c562688714a37b1a348f94a3d91b6479c8ec8317034e104c5448a9304c629fc8cf872d0e4a1c8c38b91bd1562132c51e51bda3ce098c8ec8637069604cc8fb91bd23ce164c1318a7f062e12cc8fa51f7a3ce164c1318a7f062e12bc8fad155153a20f423b840907562a8a8f9c36d23e318fc3ce8726a38703b48e14a3da3b227441a28a6f23ce0c5c8f58aa904ba18840968a3d23df081417e51ed8ebe11828f3d1e7155947ae31391e9826a46c28f3d1d9082e104446d8a9323cb06b487b478da11e1e328ecd1d9235e2ab4132869d11b6478e2098a9323c3160486c51df83aa4776379873ca3b7064c08a51d986a6475e13091d584c6236c20b8aaca3a718cc25651d18bc603cc23051cf81f20b3a8e6c3cf07e9472e2778284a39304fc25547b58db61b8a36fc6df0f69471e096862105f9471671a82311f95468e38187172346090a41ec3cf07ba2aa430c849108722a7241dc83d10760e6c8e1c0eb004943c613e82caa1572a4c2c990ab08120eac87850ab879e0f748558aa8a383) (ReplayFast.packedGroup 6 0x2f941f48bd507fa01cc97052ef80c2332689a853e83a733240e992db96e62dfc96886b304462e0a0e9c6b319922dfc96892b519d214340e992daa56b2f2c1118c6e99934bb43598ce90a1a2dfc94e92b520ca1bc4361873b25b613c466452b5a5da1acc674850d20ca4bb43598ce90a1a1bc439d8393171d3056304854083a71cf43798b7f25a24bb43598ce90a1a072494e92b50d5e31cc60a822503a54bb6359802d00662dca972c3cb073d43ce1fe83a699d32ea45f090f31a3a4b9426d8ce8a5cb2f8497790f31a3a1acc5d4802d03922dfc97692e51906154467c83e9182a33640eb91dd25b54bbe3598b7f04464b446414ce996fe4a74674804b0d66072426c92cf07d233e41fe806d25be0e9a976d0f31a3a2f843598ba9005a41945bf929d19d21ba437887490e764b6c66c83e919f20ff403683d6a5b71acc0168392a1e72f843598ba904624b6c67c806d21e61acc1188513005a419296dc6b317c208c42898ba9005a4acc641906500d643ca84bc6cd21dd42562a5854919064acc67c46b38d664b6c5bd8029176900161fe8005212e42523c1c74d0f054bae975802f00522f2a975cb8f006a2dca93dc6810cde49ea359cb7f03f21aca974cbbd25662f52612c5290a7d1ace3598bb5187630dc5bf929d184a4b9460892e78456152c97152e5a5a22dfa971c5070a52169429f878d0add1ace5bf86b325b64b4460852db83f22dfa359cb7f03f21aca614cb7300962f42359d2db16fe4a7461b8c25183e2ed41f4806b18520ff42a883d70e961d04359804b16f54b862a886b325bf425c1eb52dd801e0e7a96dcb7f25b607e461b52db8a162dfc94e83930e6a423c39e86c50e661cfc0fc8c2516f61056025852908292fae5f581d4a59300ec96452d989f6087a96bc06b00da31bc9598ccca5ab0a8c0ea52d3805e4aba968c35f06c20d8c94cc2192532085a967d2cf0a1a142c60f52cf99b2146461b52cd82c60d3a965c0c70d514b260178b7aa58b114c8c04c8b8c0a1242619c0372499305696292c9258a4a746458c25182a2dec017804b0526306c941864d1866113c957839499174b1414b82a303fa322a964cc1f052e323a963c44522254b161af836106c64b0e141828109ee4b0600c81f6a57f170c83252bd80d6022295dd08f0a7d4ae63799064a56f4abc1c944158d66018420a853ea56b00b4294804b06c60d7439e87350d8a423c030853f015e168c13441d383a62f92959c35f06c64ac62b1807d043d4abe39e86c500c54ab68fe853ea557152c3bb52a98aa20f5a953c6e903a947fe28691ff0d5d4a9628b92a3852e07522e1c5c300c54a862e19064a53f1ad4378529d86c20d8c94dc53700b607da94cc4f5002e07da94bc6f303a907462b787930de6074294ac6e90de21bb43a486cd21aa0f5c04484150add4a4e03692918de21b34046528f81660182946c06d21dd4a2e301844d0bb144960a1834e98cb0d7c1b08c5981b216fc1444c4b8dba1c22623c1cf1883312c0444c3f832a061c08a4c0d86be0d8c8ec4b7f987e2dfc6068195030e07fc08a4c3f96fe303401e8c3f244e319261fcc3f06c20d7c8cc8c410cee19bc1ae856718b2311c32882930c762a044b58c61863a29c262ccc3f06be0d741a44c3f86c20d7c8cc8c4116fe303401e86770cde0d8c1ae81db09da147410c8c65187e31640b1864f069531662b3867706be19bc6238651052618ec17b8a7098ab01ac0464c4f85ee152c8924c4b8d961bb25bfcc5518820a5c630850d16fe312c01d86af17d71bc45dcc73b07252dfe5bf8bb918ca2fac630850d0d0219bc01686af0de21bac361908f18ba018c0258c4f078a31642d585a508fa2a6a62ec5a50a892ee65bf8677031e0fb41f48c5d1772434c25580b311ae12c4469528982ca0524943c95f12ba0c7c4b5528386be0d741a552818c061242938c0e521461aba5f5cc6125022dfc01686af0de21b5463082f30922180c62c811117d649c4072845118ba0fb494152858a52012c1d4528398ca3184340866f0b56169454352818392080293fd0a303a949f62949128a4f716ac93cc36306ba09a293bc463228131561af8361050205bc8cc80bb18aa2fac22382ad006e145c88b81d4a4eb1b5407252738f2a1bba938c35f06c202ec060828118812c8659084170822241a590c90f08262c821c7c03b21960e3a937c4f7077e49b62158472a40b16f4902526b8c3618fa934c1852139499e35486d101c949560d6816aa4a700b428b82a3249b018c2e181d4a48f0124017806321d60e42919c13f0c6612a2911c09b013a0092906c51b0b0947d619f820523e947b626081528e371c3c38d477d8e321df28cfc6f30dcd2c8e59c841116454676208898aa2ef068c09384b5220f467426b4aa383462a8a6f8c14d029e37c26eacdd5145e12d44aa4dd5896613044a74b4f820a11ca069c0d701a60672527c35f0266067251ec0a90b26488a4e8c133062523a65a28413124d1f962098b028c4b1a542b48619096618fa097d20d025e293c9319245123a47ac5a789d1082e24d43f28625068e28f46ea89028c4b2d3c20b8a4f025e48349319245123a27443f288f323d624d426584910642375448181af227a441c12c82e10c46189492388e90506086410292529bab23cc190869503520db49268725118a1c5c2cf840d235e))) (q (q (ReplayFast.packedGroup 6 0x13541fe8d11078a33aa074cc09029611443b38cdb0a361ef461c8517055a49fc074476788a2052c3b390b1193e1cf45a486d71a0e030c07147bd8082076a3d5c22b0f550e4626884cf0722341c26987bd07ca007421847bd8722341c27d914887230e445f14445899e268c25a8b5a87234d8c642844518120e4468f822b0f7a34649b28639087e288a9b2c44518120e443de86750cda193a3dec44518120e4468f9363190a08ac2a583830f7a058c9b286370a1e0f9c2b98cdb0f22110c39d911ea6cb133c26647bd9a3e330c3de9363190a08ac035854b099e13341f3814319b600d404686cf0f2643fa3decd1f26c63214115854b0c6e0f9c66d80350a221ef29b1c4cf09a64d8603e856307c90e4626784d30aae0fa41f583e519b6346403e8035087a32141c8873d0de64d849a18c390a3241929b0c223247f4d0c61c4445818600c491f8d1f07d20fac66d8d19088a052c07193298da61ce41c8523fa47e4b4466d80dd033606240c88bab07ce34640b380b9088202cc44c52d18062030c1c1844525a2447a91fc14b1a32050c22393610292330c0a58d1907ce336c91f90b105321cf464f86cf17561cc49948c84a6c3133c9afc637099948fe26884cf00721454858873d0e721b5c3ca80e50bb602ec06185ad086e341a901c2ff06952d2626884cf269d2c7617f834892630264901492ba47e2c745a4867f0cda16ac2c084d309a2133c5f18bab016600a44958931096634641f683eb099a0f1c67d814322fa01b40438c630d92012402fc53b00bd4d7626884d3167e104c4904b1d89a613444858413163948fe1328b488b1b02642c6923ea6b7017c04393598d961b029abc6210efa46ba5a4c19b09a2062426993571692104c05c892ca6af066c268818909a6104420b80b9122d4d5602487b6a5434a840335345a68a2f8a9a9c4d1099e4d460678430a69f0e2c87a534d8c9a4d2e0b184cca6930ab40ea5345a68a142c1c9873d0d8a4d229a3d34717a54d2626884d316ea13c40318bd300924d1e8be8bbaa68b00ec01c8bb717664d0e28e9200a68316142ab83f0a67f268c4cec4b313394cf6319813f062547ce346861923e546de02d91b6a33b46744c2533b8d42184a99cc2e705a14cde41d853ea36b06048da528b8a124a2a99ac05103cd31de0368c769b0f088c6c35333a6660a5c14c8d3aa66735041568d56a663138c213532fa0ca4a56036854925294cb6143932b89f60872864c6cd21914ca617f912aa64f104c1ea50a58c724292992c6790b5543a68749088a6470aa411681d6a6430aac0a490aca63f189c252479784461e5a98ec24724814c6e2869064a5fb4bf413d531980da022298bc1130216067298ac54921114c4e6f093118a5601240f3530d80da4c32987c52900960e9a986c54907ad1ace29486b2a61718a432853098a56483a983c5290a814c1637b86aca60703ec2364b4f8bea2d3a980c03b03ad4bee019802d1a59445e28c803b03a909d613a911725f62fd297fc5170b62075413c92fd8e161ba297dcb9b191e03045da8295006e0d7c1ae834902860384967927ea22f2ed45d88b9b17820a542299116a5f31ae439252198342486288bc5190076445a8efc5190076477a88bc1d50182445a97ad27f01cd485e28c803b20c928de28c838e92b7485c0eb4275978e2ed45cd8187031e2f2c5e08bb102ca00ec28c828f25ea075c37486f10de61b5413a46e783a606ec1af83630dcd09d6060837d12b64bdc51b82f704ea2ef251bc35f08a629aa13ac1d303760d7c1b1835d04ea0c7451b86e783c2077c37386a90a8e01a410f52f78182038297ac221045e2ef46068be4a5e7152c2b952f1863e270a3d3c72f0f4d4bb608883cca5c3074c0dd86770cde0d841b1863b0ca228fc35b81e114cd4b6e3498354a5a31cf436b80e2a52f050c1a4495b86be0d841ae8a5d14be0c744ad4b9b97362ed41af8361251f0a0414180131a0b13bc0ed4b9b83924b3c94b90f3173631946038d0500764a3a94ec54b0add4a3e156928ea52f2e6c66c528f83aa111c0619116a24b4a5c3d050f386c20d7c8cc4b9b86be0d848cc8b9a9dab01240314ce988862ff630285d897372f2c6328b9b17fa110c6744ced83ba0802674c03b06fa074c5bb8049255e1ea25cdcbcb055a2e6a643c0c301c92e6e01d81d30d5e31946438b9b009230ca643c6f10e7611141ca4c7f846241923d5c54b0f5531de24583d898e700b483286e90de21bac39f86c3211e10525eac36306ba434c1344bd19daa15ba359c04b21e51aae2b792b90f25074e0e98bd525da1acc674850d20ca1bac84786ab16ff14a486846ab97aa1acc9768ce90a1a2dfc83286f10d9a1b0c94e8b9317a243bc059800700c1074e0e98bd525da1acc674850d16fe4a745f28ced0d562eb2614c6f10d864a3a0e9c1d307da2f5497686b319d214345bf835f06c60d7486992d1185209a42d1858120ca1bc437586cd211e31dc62a912518e531de3598ce90a1a2dfc94e8c2517a131ce95e8c5501662e940a78b8c98532f5497686b319d214345bf929d177a31cc5c186ab809602cc3554bd583a61acc5bf929d0cee1a040cc818f06c60d7496892db17aa088c1188c73190e0fb41f484ab18fe103c8698c7704d202cc1fe8581123212cc48f4bd596fe4b4467486b3253a2f445de8c29044a) (ReplayFast.packedGroup 6 0x2d34374870b0d521ddc13d85470aa20bd463887a5189a01245c847618a5614a43a7cc0f22fa309a246cb4907da039424693430a7b134c6108c2d1856142c01a844300da0e54508873d0d9e104c044448d87da0394286803320ca1bbc3ca86f10e762d24336867b091a183c1c9853c8b8b16bc1518ce88a7b143426884cf19a6329c2d782a30c0a450c2ec448d8a1a00cc83286f10e761b0c0fe839317223b54626442399e2333c5cc838308861ea21aac1a90d320d5485a9178874703a40728bfb0746108c5fb850b006a0e4c399873f07fa4c3c5bc442387020394601867f0cda134c1fe83ed181616ac28385490b4a4c3443a874b0e9e423c3728b430b8a14f21d1cbfb01d203945fc83a3091a2fdc21183ed1815108e26984d122fa2fb45bc804900521b845ff81bb00da0e0460185070a92108c3bf90d088471aa421187768e8302cc9aa43a387462fdc246c0e516f200d428584d309a22fe48be8bed00924ada1d1cb7901ca19fc0cd866d0312133c1f680b9181616ac05985a5126503a607284d10312064426983a3180a2fec0b3850901d22fdc01a844f072a1cf43628741091a2fe48be8bed1daa2de2246cc0517ee113c2848035072a1ccc3a4806d031206440b38475091a17fe1fe83d4891b300c2278509006a0e5439c87950e661cfc1c08b6d09a2133c245848d17fe0e2c87a8bf1037e16c448c85fb0bfe1ddc2a683d10ef61d844c9845b08be013c1d3499389a2134c25a899298071344269852b0a522fb48be8bf8923316c42ec828d052e2fcc0ff8be88e8330145fb844f01ca19b433d84cf18061834210c60308422d62074c0e50cda19ec0748c030c1a180c2248c9f084312d44d040e988422ffc245819b0312133c0748b790172341a074c19b0312133c26983c517f22de405c80e888430e14036838109a2133c87a8bf1229210c40df84f70176006487d8b7917f200a41fe804b0d5a1d0498743a38336062426784d307460fc49a98ceb1812321421083c5017232bc6718b9d07fa02cc48a84b1123132be1d1843f195d1086336867b08424582657c3a319d6122c6048caf190b4d4c336867b0c1a13542678d01087e3212604c3a307e233ac9a98cfb1811341e059890c981303943018d01087e302267dc5f926a60394268848702220f1426784d30c0a32b4654843f09160ff45a04ceb81ca33ec67586050c0632ac0888cf499f719b433d84210c1933ae9a98cf1087e066c0c484d3017223a2672c4d109a614ac2948c5322fa338266dc4d109a614ac2948cc3989a45f4665479ba1221e6a657c66d0cf6108464fc4cf16b1316e26884d318b645f46724c8589162d621d1c3a307e91086088860e87474d4c6818cf7033606242698c8519ae00fc28d839f084234341e280b90745108621c8420990b0e341f84c6389a2134c29585291873317c8be8ce68ecf15642c2442180da0e0426884d308421d9c6734421833613440c484cf09a645f462f80b9174e06ec024935d005202cc03089230d7a10843544c0989162f8e0cd8189099e134c5a084130172248a1d1cba70746339a5d5c03320c92d36286803303ad24ae0668286922f146498043a381660ff41d189148ecf115c1fe8b3e8e9b014429683a68dc3134426784312292006427b90fa8d631d3498643a389a2133c2698917083a2462026c04d0d510e463af86e081cb03941d18cdb0a22159c33f866d09a2133c2d587670d622d341c88d07071643d49a98431193e302405d829922250e464958421175603941d18cdb0a220e4467d854907021344269802f0ed21ccc3a483d707fa33ac8be8c63037601243544b4d8ece03941d18cdb0a220e4467d84d3000e0f4c5a184170f6e2eaa3b3c0e50746336c288839119f61524495845318124d4c683841d175600bc3b487330e7a1d2436283d9000e018a1d1c67f01ca159c33685ab0746341c4958767083a066c0c48b4d0822104c05c8924969b066c0c484d31686105c05c89148ecf0e8c68380e50ace0e4467d867f033619b40c4867b099e134c35884470872302468881110c1e45841e28ceb0b560ff45a6841701722462358c4d3099e2d0433f866d0b56107a1d1c39119f6134426784312292006427b90fb19d61d9c26784d1086200648a484f721f633ac9a98c09070a43d464f80c10b6206fc072850f072233ec2a4838112561d3c3a686e507462f8c03680310d611d9e1fe80e5261a2f8a072c0e517c51b4e28a9112883f10445ab40e981660ff448c40e5872233ec0368d1f01d2346407293531a0e107c1f68cdb08861d9c01a8515072a32143998caf02221b4c6884767a6a6341c1f68cdb08864d0c61c851700660e54019851726a6341c2d784cf0e7a1ce4379879503ae176c11686372696330a20fd3531a0e24ac267841f08421d9c0888caf15323216151923e8ecf133c336867b1a22183423d8b588da7134c268892b08ae33ac8be8c6303760e4467d83810d5201245d540e5981200c40728d07190a1b4c39c90b10ecd32160618c850062133c07193210286330c32684cc81cb321426884cf071643d42188c9f01760a641f680e519b61b4c39c90b0990b114c3b3c3ed19b503a668f80e9006200d4604876719b503a60748767190949fe1b88352990b0e4425783f08ecf0e4428d803f26a6341c1cf843f19f6122c26784d31682)) (q (ReplayFast.packedGroup 6 0x19b433d860d2502316a602c4d109a632a48be8c449807134426993468b8700b42e14bf7a1061af25f7c79117d700145db4bbf809215043a281e68ec3134426987608e8f1b143a34bbb805a01249264bb380762faa5d0d34517992e2e5df936317ad28660de850725551e4607480050f211eae06691cb24011e4690085050a3e07e45e68bbb16ea14f60248415a5a61da21c7ccfd09163422074c005176502261328584800b133c2698005011203a42ab83e907ca00441c7853d082a4d0c5be46b78826286220ac0b3082910f60a7808c882b134c1f480e509a214249a18c2107261ccc39e87350e7e1b14847841500c2309c024917d181d0e3e9138be881d30014072838f087a1adc9b18bef0a0e0f9c5fb803501d11ade21e800526c62fbc1c78c050f561e44366873116f110f61c78089000a10f407293631826152c115850721121e44366873116f910f6072838f0a0e00149b18bfb26a62e2c5d080e5000a0e3c5fd843d0d6e141c01a83930e6a423c3018c5c97174d4c2718c030b5e141c01a83930e6e43549b18c790456422235bd35326c61adc60185af171631e2601d3530b5e334a35bd3530a0e4d8c35b8ba198e2336c66981bd0456152c1c190e88d6f4d8c5c58c7d0d6e04443028c68971700d428380e98726152c115806b006a03a235bc5070d6d20ee41d91288d6f4d4c63c837d099e110c88f87390f2a175431b863b099a058c636443d97f60394283936317161adc6408c7106fa4d4c63c843d223e1ce43ca85af0c72175235bcbfb01ca4d4c2a581bd0a0e1adc1be8ba118c6340c22185af222a447a35bc54b045606f42838cd319b61adc66b4b8b97f60394283936326a62e2c6388cd319b6335c0de822b0a961ade1c186390b5e1ada5c5d363180618145c54c038a9608ac01a8bed8a0e42dc1c94ba186fa113c3d590d7223d2e2e0ff8c688847173c5af438f81ca14245f680e51816022461e838f07262fec66f438f987a1cd484784230a8207fc3028cb0811300140728089071e2e2a211c4d109a614ac294842297174d8c3678033175e236c614931a970b01243d8438f800a02241c780e50a964d8c367850d211200cc2868b8a871f00149b1808917de4d8c01986cf191203941c78c81170a14342d284c10ae22e2e3c986f318fd0e3e072850d26c64d4c63c83e718e2110c1c74b858066143426784d320ca1bc437686cd21aa023403483e50a8e42224c9c26903fa095a367c23104463222044c03301ca14340029363099e134c2ab83e907ca01a4044822317de31c41c9873d0d9e264c0a1808701662e124c9c4cf09a6155c1f28919803a004407740898066039428689190e7a0e4c0444919806624640724089899e0014269855707ca01a41f4803301ca14348648cdb006614340448417255a4192246c3fd0e9903a626780e88747141c86840e98e7a1cdc36790d5011a15cc0a1935e800b0e8c24680e9000a264c9a980e50cfe066c33684d10312133c2d580b917162e8467885a501662494499841d12592e860368507262a48248774b8b8a0e2e6498a878b0f221d24366930d08264c62002c029173200cc014803513262df45c8802701ca19fc0cd866d031219ec269851f03fe0e7c2d58b8b017200145ca83c51742184c304891c9327264c5f6c029175d264e5d788db19fa01b41c080e513261ccc39e86cf0de64c6c61e803d180602ec06686a9037e32824c9cbaf19fa039446d806d0702065c33d899321062fb461e803d03fe07e465882d118ce06ec98486a9056602ec6508d0505092fb646d806d070206e428686a920ca02ec37886cd180600fc1c98cde93271ba45f688db007a07fc0fc8cb118ce06ec60480bb019a1ad465086f9132530263638c0381de050c0464beda63630f246dc4d109a6012c024842399de45f463340e9891a03a41d180e50cda19ec21188db198e08b461e81ff1962183c14f8c8a91b74d4c6848bed033619b426881890cf6058c46d8bfb187a300c088860d1a2a2ebc05c843924bd236e68485af01ca337c28488db187a088c644839308861ce43ca8c0306e249fc1a4863705fe176c14b8ca0980732c4072866d0cf6183c30282a30921236e072850919be0e4c0fc8c67175e1e3602492d288470e8c9a980e50a0e08c43c68ce5185607fc65592010c0a147c46d84228f1b08cc118878c97f3268404189268f1b152424680e9074603945fc83f301ca169428384d1099e134c5fd8c1d184e058c8be84cd181e18dc295856d0f1a14fa5fdc03f0b892fe628383fd261a1d2c8478b7e97db00a40198b7d0a7a009c2e2c51f03b512361d180e907da123429e93430b89264e15993088b8b133c9a689930b8a4d4c61680e50a1230741c98739088616bc3ca8bed0bb20cec2ea4bed8c061814618811118312db6295853e8b8b08b44c980e50a120e4c39c879501ca17145b681630c9a49fa5b6c735211e13442698b6d24fa32dc8be8c490a5644a25b6c603022232f22e2c0e50a124d4c5b68cb90b8a328a5b6c4cf2699264e1f684cf13263084116934d1969264e0e489928a7b00d40148b90891b03a41d1848d01ca4d0c1f693530a792d362ac821c93274d0c610448da6a6123248cc50d2571123601980e50a1a123443ad0cb0725123601980e50a1a06e424683ed199e334c66d8c91070201b406385b5052e) (q (ReplayFast.packedGroup 6 0x316a4a1c943127e0c744e04943865e0c644a1537382c6193a885c1250646442a9b8c5530b094dbe0e181c705994db601686151a11165e2cd8596a6d70cf44a24479940e283423c8a04a6d307b402e536785e619ac33c84850c254d9623d89f887170e2c1c3846aa6bf071c1c585bf0a05205e40a88170a054d7614c8f32a6af040c238534d826a10d29a4c13502cd4d1e0d18892a68b13142555339883612b299ac07504354cc689d84aca6432cf459785cf15154c562e98490a603172c2e48a38a5ff1c643715229a45249aa97ec33121694bee09a84c7095546e626491b8a5eb0bfc10c52e5803a006405652dd820a0b4a969c0f308bd4ade1ac9356915b105c45642e585ca183a456c4111159431e86384d698db4adc63652b980964a143a3c74700c14ade14c82ad1e6d36666b482971b314ab634584bd09ad4aae260833721694a860c582d28d5b14ec35652818346465619391949e6312ac2528139227531b66368e9c98e331c4798527da2fa0f1a4f1c941066e278a938c33912fd49be29491fea1f7012c87d8c24a4db00b4950525f865e42d2926c13f026e10d291fc10505a148de01680331a7121d601d8874a3db14b499a511f81aa447a8f4cbf72621472e3b28726a37700cc86492bc8dbf049c36f91d6a36316c497e415781be05560aa817102ad4616092918181be45aa724c2971c914586156845312b52a46548841311b1237e46f82d911993cc674a82991e61454e262864ea29304fc18a50eba1d6019a580c52b26221d163a2853e8f4f104c580460b86d61e9c3055143a16a2c22211c5cb084544a609f813506a1447e1808286a22b1af40305113824e45aa4f0d11313c20b5c4ff511385b20b744eb50b5a2f242d467250fba26a018287ac9c91446172c51050e981a610da047c1eb05a1022e0f58d068007023c001808a942b104c50a50d18e7632f2129c2530b4127c68688331063227c2868c9e5064a2802865c5d30b9e28d285bc0d10509427e2d880c104f5424699b8392811b039c005808c83a3144c0e84cb58bda32d25fec50917f9422614b92fea0f3141c8444c33854230ca68fc1a323d90f8e31983e282e711ec0b947b985321ee24adc51912b5314625a8c5098ff00cc63f4785806e1e1268cc03507292dfe2838b7e9a23144484f4c4f8452313a686c4b922a5333e28c8cce841f08ac1074c7d820231f2684c02d2635341e07c93389a0b00ec97d4cfd8bda49b267dc1a1237533ae26291b099d3131c8f44ce786fa447a3d4c37d0f51339634c836899b703743c84cd7899e41e2667c03b0725332e0e381c5198f0d2c1a98cc382660c5265ec50b0ed1083e035854b041d32e601e8cb782c603ba65ac50109fe040c01283b308e132be06480ee99530f84052840a994317841604b1f921a104c58f4c9f826a12a2648c18b0306059a644c01901fe49ba2adc55b07c9321602a819c98fb07c41684c7981822dba63ac52b03cd31c614b82ad1d8531b614b82ad1d91319e902828698c7134c050819c8b2f165c2814c5d83461a6491b495b8076256a62dc66b0ce6193a62bc69b0c19314e0d7837a98a3049c6144c4983460542614c1a302a5302e2d88278980b0ab414c8c16972b12d44914b81896647ca5b7c03725e9246e0028bcc90ff30a40024785854207523b0cb4308262492370c2ff06a117ee245933118ed149e01584f087a316ac05983fd0b4a246a071c50901c50e46059808681c7038c628839103f21d3a071c6e1188a0e443a78791088e1b8462283870a4e0e443a787910ec22e040158b6f09a20e0c1e885f90c0617ec62d8487078a301407187a887a30e1c29384d309a245f4336867b07a20bcc30743d1808a15042698b45099e2d6443f8b81008a1dfc3c387850eee1cec3ca83d10f5217546298c0509660f9c62f474f89a2134c3a7439187222e52604c3450ca5301626884d319850e465c0802d180a0e442238c448ee74b741de43918ec21344267838b21ea10c48a48391003213dc14b845125fe114c87d8ce70562332c62881f707da300c11d824719de1dcc63a4c058ec20ab46024761818603043b08c450b7e0e42602cb81005a49c25b8d2ad03a91d8626884cf0176030c21b8c448a4f134426785af0b62311487a839088c300dc9a441fb888e1762022c52b0a522e040228475032e062408e8b7118ae0ab40ff8760808b14a42958c5b18163174294852b18b607ec66d802f16e22dbc29384d909be114c14c83950e661cf43aa86d70d8a0e445a48c45018601121c8c4d109a63122071c7330e7a1d5436b86c5008b109421380e3024e019c031819f008e01141c8846083f714a429581fb1812301262bc5290a562e52604cb7105460a9462b41fb98ba148c6218b710a5214ac15681fb0ec12dc6294852b0a46302462d8b7119b6310c62881fd1815310e26884d3078a0eea0fdc1fb18a12dc6631845318c614a429584d909a2134c5b8917d2302310c5a4918518892dc6631803909b2302c294852b072a1cf43798c5103aa07ec3b04b6f89a2134c5b8917d16dd318e294852b1812316c6058c5d822203a262bc7910ec1302623a8c08989b00fc97247378e6e43542b64c49992645f46214c4589a2134c62b917d19c530a606e914e9817453c295852901ba2e560028c02970313442698b9522fa2e02604c5290a56) (ReplayFast.packedGroup 6 0x512aa27c5e90c1d417e82f81f6a88f511c15682971d81513670682971c89512e29b83bea89317c423851e3860e478aa23ce9305323cbaa22d20505054c869909443a62a2a142e58b2ca62b172498a45b78b7616dc34154418bda1a0c2dd8472a87f10fc7aa4f6b88863daaa1ec2ad16dd50ee22784531d352b6656c82fca873067c19f808302a550de3148314a323069419a836c813302648c854358db61c9c1b354338bce1794281500da01a110c800543185d646faa17c3ab2176064c207542d8bd6022aa15c26924a302ac2cf9250a8531a6c327542787564992216cddf053237f2033c64d02cd019621684ac8003019c0008064a84b155c1f254238a661a0aa10d11d02cd507e1fa83f1283b146c1cf541b8a3e0e7a9dbc0ed01d60d8c051819d0262470a978c1c304ad4946206912b04ad428e02a83bca0e30b9c8384935834a0db2499c0f90229038601b81d521460382458c8b1081123be47789c513e60cc450748ef91de29cc19a8a8a91df0cb419d8afc91cb13ac27a858491630f0402a909c8e33270497889d28dbf067c19f80830dbd19962aa858485831ca4392870f0e2e4edc16042418c4e090449a941b11fe199c33882ef0c1d0906313941b11fe098c313941b11fe24cc176862711ae06cc34788c30b1218a447786170ce244f418b83471162226c102812505fa1c74332870711ca09040ee91be82eb0c6c10286970b121c64121817502f2494238cc7050e061c6439282fd02e24692a0dc3650ce6199c2d58268a83306e4024929fa53e073aa08c4bf096226a20b9c4b102e5094e2ae8252a7d714649f54c898bda3222970c02d0d5d31fe2898c7ea373189c8dc523f8bea48fa67ec0ff19f949d628792e09e3b030c93a4b339e3a504423b8b32a82f4e3490a541584623c62a09c69109ad311e0198c46a79b503c9e6541188fa3c76596847b164d38be717823104563c72717ce2f044a380aa07d411281d4f5e7bc93d71d0d50461198229045e37eaa07d3fd1c02089471653fd84624ff29fcc5a5279d21be208886ea7e73d4473182231f752c1e4be84b5160d38ce9fc8e3327e6089c2218e089c6708b411084431c6550362218e5c976714645d9540b888e399aa04cdf9044e3c1a9fcd3f9044208b471754078886114c74b51c58296039c00580869f9747147e55405a80a4ffa129c53104a5501678c822b1bfd500e505841114055006286804b0c294ffe7a28e5704463eb29fec22b04663c6a9edd3fd27b547168e28f230456382a9fec22b046235527e5cfcb1d02088c7ba53fb86aa27da954c07325513be6226844908723be29fccf1d044e380a9fbc22d0442384a9face5f1e9a088c7db4d25844234929f9cf1d08863c829f8c2271aa94fbe035814b010d4fb643e841110e54b1e50f841114213b4e76784431da5477606192c6922f245c8ee8ccea7d714442858f78a7d31434289851920994f9e22984471ffd36fe6df8d47088635326dfc453088e36fa2edc5b10bb54f962088afea7c716bc2ed53e19eaa111c74953df9656104458d5215a42a121a9e9c31d27a54f7601181c722c605029edcd25044a348a9ebc2231fa1361e69c8d871ad5471611291c48c2b00b430a81d4a1d741ec08e50578ed200bc875504ba0ae412c21c9046a0af112c22190569c3b012c0248e1c91bf16fc46f4c4780d6088c6234ad5a7ae25e44f9832715a94f6624090c2a7af4f5c199831d13cd4f5e4a3831b12e14f5623a83cca7a7049490c53d1822a046c07d8486a79f398c1188f50a79b39947de82231ea54f2e340867f2793034c21853c79df2110c7774c49824e12d46244af195e22be29aac51926a94f1628691ba90eb146443a53c38bc20afa9e0c1c303820802578c41115e14efe3af845ca77b46d467551bb844646ea9ddc2231ee14ee60c1819301714ce62ef845a9943282c199898a95df186409384bb092925d6577831f066e25d2577c9b3063a2bba390c12126711c4e0c5819300fe41ea332c3570bc20b6413686650e261c8465093b782ee0bea9dac41315e14df6482833d119942368468b4e80a301440f451e7a6fa479a8abd1570a054ece191832513054ae695c8c70957b2a0416c8abca73f0c4c4955239897e497a8c1c6810cfe4e7c8c181f69527120454948df81b210d2464c8c911be240a464d23905ba0b6c4645239a47212429d8c8cf0b96244a9d7c5cb0b9e24a29d6d3ad06620cdc44853ad91420cbc46e460b83420cbc30553ab875e0172914c4c124514ea629783c2a74f3a7c14c8f38a74b028420553a3852e3b2a305c6930c1530ce2898c32a74300b430a81cea73f015c9c1539d81821aa29cdc33d16314e6625a84bf16514e5e29783baa72b3b3414c8fd2a6af0e2c9ab497786320cbc1988976958b0b7456244ff819a13fc91153938a221eda9c8c32f066226ca27fc4ff05094e0e34086730cfe19ac9c150db8d0219fc9bd933521b54e3e007801101590c0606a830105014e3602a83bea717157410d538984da2ac29c3c3c7079a12041e1538580f206729c1d14703ed45b63b7841b22d94e0623d80f3214d4dfe4af85cf12f94df656c926aa18f03c416950a7896a049c8534d1f8982431c68f537b8aba08629bcc32f2391433607c82e7219910a621485c0a5fb12f497e525f85ba497a9bbc4f709f616829bac4cb0b02))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc337835d0522342c329863d05ef29c4540831b13a50a460f181e90a2e0d7c1b09199193216c414783170cee19bc1b183ed1a2619445ed863b14e200cc52086d71082299c51f82730dd21bcc3738c7a843f01b421e41e3843e30045ed81e31a260e340c3818f0f2e32ec0b28291029232646328eed05562592148c1e31a26087c3cb8cbb181a31ec17b82908f2f0d7c0c3818f06ba0d24033834a8523087c6008bdb06be061c0c78cbb02ca0a4210fc1e31a264d0c6178bdb12b632ec0f18d13043e303463d421f8a3200ec52086f10e761e5c68586e9213208b410f8c9903c6344c17b911b07d633ca4adc21f19320a5c01d851903c6344c1af835d181a31ec11181d70de21cec3cb8d0b0c9a256c22992cd1801256e0f18d13043e326414b8c0d18f6088c4ad4797889e346210fcc6519fe0e345cd835f06c20d8c8cc82830502300427d801d043e1e5c63d46d7989e0a3c84c86e921c10e560ca818703fe04720f1c35f06c6078c2218453089e33fc6008d0b18ca033c64c83950dae30bc5c78c7b256233cc13a8bda971f1b5c617803b03c6114c600844f1a16110c67f80cf18ca32641ca85b10a220df40e981bb0a9608940eb8b8f0dd11b5e5ed81e308a630042278d0b088633fc0678cb9197618ec6328c990a2208cc36b8cf3256631ec9799087189d1b5e0f184531802113c685844319fe033c65c8cbb0466159c6328c99072a16c41be854924e90e5614b8293072a30ba0f1c51106fa0d7c1b0836303c631ec9588cf30a922f6c01a8ce700da1ccc39e86d7179630045fa82990556326465d828309f64bd25fac54903a6079464c8c65190e33fa0f2c70b037616c406087770d5207946054bcb83a606ec8798c990b622e3a5cfc4fb08690e5665c8cba83c7078c64c85b10a222f2c1ca802f173d2f2e2a5851106fa074c0dd8733171f1ddc2958d0e83c7152c288838d06fa074c0dd90f318ca2e6c6008cff006a01ac67380c30b5e1ccc35490990eee078c1074ab584da3f4a52ec4d1240d11a623483c2948703240778109230d290628b932293ab1a3409384bb2431270618e91a7024a492a4dcc691270126de10b80752709126e24d842e84eb144c13a49b5a7ce3b4a403ce11044238ea401c3f1284a0fe23ffc2331bfd0e2e1c5846f033a033c9114275806608c4a354271838a4bc2137ce2f1f863d741118e6e83d307a460f826f13aa2f2c96b803304e22fd43ff8c8f055a09d23ffc1d306c20a5440387ff137d09c60f48c1f179600cc96b89d504de074c0dd835f06c2466464788070ffe200c4df827119b22e3c024930526111ffe0dd827304da077c3ff929e900f0d841b189b504da26da13bc195030e047213ac36106be3164668838303d2307c0e98b9b00664b5c0619419171d09be0f4826f04ea29045fa8c1f06be0ab44e0426f84ee07a460f81d303760d7c1b0836313aa26e440381df17964b5c01991991382323c13786a90dd24b3c83249d594822f2a13bc35f06c227545208b9b04ee323a520c1e9183e08c495a8c0d19b909de1b0835f03d2307c14b8a5c83d3074c66c852b1486323c0ff8ca505662e3c02481e90df229040dd836117964bac96b8ab504ee1ad41c08803199a08149598c6e84ef074c66c8a43191e07fc652827104ee18142848278956b074c66c8a43191e07fc65282b306be19bc1b0867d0c1e181455a4291852205244ae4a43997e07fc6524a4183fe074c33b835f0cde0d841b1835d194a290465f8c8f0566290c4db831b196630fc9a1834b26e60d2265fc1d306be0d8462c8b9b21e6334496b8bf50706030c2238031054a2e3c0dd804924cd290665281d3032a0d7c0c3836106c629041598c8f21e6045264dc51317a231fa640c35f06c20a0213cc52b056615043bf90830e1607a40048278986b482462a4a89951230d462fccdb03fe453a5efc1bd00d61aa25d3c04128352a265d38bdf0a2e2a2467b9363190230e605991ba92d325a43b44a898a2e2f7c0368381187200cc62f81b920ca1ba43548a89000930e626884d30092012c61c4c5f98be32041118bde98bf4d8c67b8cbf290e2f7c118806d1a36156415680371512340c28b81b9254e4d8c67b83810e161aa464d87a518be01245d34c9b85ea0bfc13d8c9aa24b145c89293e2a90f00145ef4cbf997e08b45ef4a89818603045444d038b6216bc544cc9b1692340a3b2c0c3088e16bc213465d89722a2232dc65d0cb6107422f84950ebb1d943ae51078346441aa3ac481224104f609e9474a90b03eca41c1ab022d51ce2049473213952061d59470a8fb04fc8e9843328f951fe09f947d8c660c42a3dc2f103660dea85dc5e908fe42eaa3cc59b076e103aa17c66b0cd250baa3bc3ab152619e4204547582720092a39c18d080612b2a38c46d08d6064c33c840ea3e347c41b5546f875a166c207546d8ce2199c3074a7f8812102c3398a7ea8d74a5487051d3827e474aa34c62b0c5e140aa33c59321395196050840ea8c700fc1cf47538b4e1a0a3a5c7530e9551862c9945f8d4216aaa2ec6a10bd21832a2dc6f10d860002842c03f210943fe11790fea8b30ab45d95157803244ea108c0b328a104a61c2839922ad01c684c8071042204a435454578c121512a2ac01903e20a02a29c54907b1514601480608b8b01042e250fd8b2643f4920544b80b6) (ReplayFast.packedGroup 6 0x1e8c15d817e85f71a3449a8cfb0f9501c63fe930b1012206418f82fb0fd24c8c67d87250e2e1cb436e81a10ffa01c440292cd1022472440642fba616206418f88090d1a4ecc40293db05aa0da439287170ffa01c630d87c300e20b9c40040718fd6071c0e081b7038607141368fa31e5a3e147f382fb1b16082c0ef8d09005a01c437453dba6461ff255ac2d715694ece0e381c5220d0c7e40481c7038a0c7c19b830d02661fa29d2c1c703860ba488d431f863e2022863c5dd218d4e1642c84b310a54e0614c8832a6eb177c3bc5373806a3152950c1c703860714187830d0ce24a829a4c7eb0386071410283291ef94c2e130826326924c2c41c534985da4c8e0e381c120c14c2e20b87ce85c3071c0e182e1059a0b2c334818306f54c163f780830fa54bce0d9913ca5e34bc4979880506721fba979c32106461fa2978c7fd10620c9c3f6522b87122032412c1c1038620723f5c7eb04b62094915841304ba1f82915c27104ba21da15cc2f9056e0ae4876521b897e20323fdccd923e61fea8c8c47d255945a693f8cc3a86e0d22415c68d232120a634e922a904f09b416048258fd609c4411c41708221f6a410c1c7038a330a18fc31f10090c7641087e9063a2012410c31b06661fba40dc80910ce0ca442547fb8fbe4b343e942718156167c138475d8eba45a23f5c8230fd61fec40d8821104e45d44124827904e20a440d92f104d1209e23a88271049208e97991e51045209e23e84771056517441351e58b021a749ba85aa904720a440d826908224794411482d844635ea40fcf4f052e3f9240ec2f30401206e40d9305105a172c41582ef10364c1441685cb1056486c40f81c7038213cc27e81c32236207413687fb04c620a42c285691fbe0a8c79c5305a60a495c3f55305a60a20ac90d881f038e07040e181c510360bb48af881d0ff60b641368f2b1f42088c71e5305838e070440d9305055a0a6415282f11e554c1640d81432436207c0e380230382070c00a80ef05e21b9c40e826d1d1a0a8c75e4fc38d123f0a90dc1c7038a4c14186830f0302199c90d530586864bce416881b0ba62092966c13f25994bc620890f9104516662cc8256a5d70e140d880ed244602e296ec27d0629499e23191b6a41704cc93383130b7a482a7cdc3850d423e6a39bc4dd0e6d4b5e1a28168964f105c469432596522b745978b27064a2b02821c44b0872410a966c1c7038a18cc18a52bb8342067c3ea52b5898218fa959d2b306620cbc4d152b3953e0cdc4b24871840a09b47d047d98d4218321c3c5e3070d0e2625f910a870b0e143ec8265071221c23ecc3850fb14926350860e8f0349243c04d87a7b6361a953c6730ca54a7e35186a104d14a5e2f582d0a5131a2c26b47b581261ed4a1c52878682314a93ac1b30d3e0d0c1bd526ba03e110c81951d78ce2194a56cc5670b5505c60b88ad8a2471ab40315049a7ee50221c3c41d25a50e161c28387078d21ae345833522f2448c8eb47d98fb2104c20b886b209221c2933c341220d492e1b893cca417199c14282e318a5481e186830f0302199c1bd4389870e0e2420893a510d5275619b89d498df112c637479785e61e5a8fdc343052146be28c8d18a34f020c90c518783221a0a8a7c2311e9939a66328e68a23717ac166510782660c323a8c0c301c10136037804c801b00343a883da98c306e4019806d23f525de63089769fb30a5c7ec50a78d16429a355c02d0a261aaa68fc68b1a3d14b63c68cbc80a314b4028508d8c1e421e338865082fb0ca40be5049870e0e2473b4fd3868e0a427e1c56924d53c760d78347227934966958d251a453b4e79a828d1e8111b607d848108d93b1682a8443209139de2c984089c77097410d4e2f85523cca68dc5bb085d344e23f945c9a1f06ac5274c61866e10f24bbc43d12ee3182685c1ab2691340e77482ad1ea533fe15482ab05263a3267bc6470c821a0a679c64311c9337625f910699b30c7c935407b80f60f92668c5530aaa1a0a666ce99052e3b1265fc417113532ee19988a09967199c2e04ca58d36184a24cc4990999285650a88b299330364854411fa7d24fac08f4c8f8dd6137495d4c878c0a3dca63dc69f261531be21c8ffe98cb112c2218e76989f1584188442b806a0e4a07fc387076203fc237842b0a0530be01a8c1f8a1614ac8484c158c063d0a605c43b1e3930062c993a897eb0284a334bdb81f617a4241846e9797104453a4b8f89960fe213cc5b1051a09e2538c5f525b920ee41d8cbc8e3706cc4994325864a09b48d7871b156129062958c14947f14dc0fe90bf03ed256e03e85630435210614b82a9055a3afa3cbc48502351b9e2f594308daf0c748d342918d4651ea147d08d217d078e5ed81e31a261b5c6178797006608c41478c7b00d64a4436b8c2f03c631fc689428f83c6344c36b8c2f046200cc28986e70f2e0a3c65d835f06c60d749588cf3069601b431b920a83c7078c0f482910a2e0a3c65d8c0d18f60d8c1ae92830b0209a45ed80af23751e5e1478cbb06be0d7494b46e786be0d8c2a5854918f64ac4679443da50e25dc9d9896e851f0a3c60082ab087a19dc18b866f0ca2194c0f183ed03d11b5e0f185c503d110f61478c01062e0d7c0c3818f06ba4a245ed428f83c607a414782918b8a30ba147c35f06c2466464c828f062e)) (q (ReplayFast.packedGroup 6 0x5d605781c7038a00348b188050fd60d6c11f823d02ea20040ef826110121a6415c8d8b26da3f9a0bac7eb047a0984062c1c703861fac1ad8809247a1cb40bf80f105ce0b2a04ac0850fd2068c0e381c5001a458c402812500e21fac10580950b4603140ba8e3f0b02326c7f441758fd608fc3e6809306b60be40ba880104e70ae434c820784c620220bac7eb06b6071c0e18a71101e098c4048699247a4e943929375102903162d1800d038638642c08c9b1f31021603881c7038a00348b187eb038208140408085044603143e993cd025605c620b88548257160400640c584ca071c0e2800d22c61fbc0e381c5001a458c06281c7038a00348b18855247a1cb420886dd109e31449de8852810b02043f58205040e0212062c261109502160e381c11e5a070c78581c5001a458c3f787c5036e4f347009305010602142c0885504c2212c91e872d08221b7442791b51ab633ac024945110a61af49ce8c488103071c0e2800d22c64bc2038c08100e2098413180958f9a105c4094081810201c40e381c5001a458c3f5809504ca20243e187e910260c744e08589018a1b5a04ac1c7038a00348b187eb10121fa43e6831d024a024c91e91a30e4902263f5823b04d1020603881c7038a00348b1880480e3071c0e2800d22c61fac2808023038206dc0e180810f8a0224425831d00e248f47be8fa31e3602bc39287031262213c13288550b12090c04b8095109a35ec01680610d7a1cfc354874d018e3ec47da83ab227502260e381c5001a458c13087d3082e098c42a408181120984095808101110316392861f0c3a1c0c1218097012a0312040c32704ca0034040886302e221849de841110b905c60e281c71f46049431082fd0e3e1b749c08c48810307141938e2d0102049400687eb247a493c39287030e2e0bf4330861f0c3a090c04b8171277a1f2406241718fd648f439287030486025c49887c7018904ae04481c7038a00348b192f1038a1fac13287f703863df42c487c104c21fc46bd923d02ea0124392861f0c3a03143818095048503160e281c11e36071c7d181c31efa06dc7dd8d7b0a56143401686e509d21ad437b8273241d02260e381c5001a458c03880890f96105c3fb92f1001a07040e28581279902260e381c5064e3e8c71680830faa0b843e8826d0f9d01c60e381c5001a458c3f5823b03820d9418e93cd0b0209a2006c7eb038e07040db81c5261601c43fc881b056e05c424b80890f6a1864383848905f608149a4861b0e4a3e8c78d8e2d0e061c5c019893123ea0bf43e087f302f20314095908907ba090c0ef8fb30b160032383c4c10fdd186626087f0892f13cc27e86190b0a09943f58071092e08140e2881b09e613f430c858502e212bc3fc930b0a02169c3fa8843096613544308fb7026a1c1a421c7f5038a070440d87eb00e2125c1028f1b09fa18647dd850d09e616142b381c71f461fe430d934902e212bc0db923d0e4a1c9c38b86ff24b60bf411c80c5025600cc14b908920da07540ef918d0dd21f2435447f5a61601c43f58497040a206c3fc81710f5a48f43928703126212f443947ad8faa104c42e4707a31a0f742048185094e49dc0b44497856e1fe424b81708c3301c440d81c1038a4f3224bc4bd10a105c603881c1038a503c038870726160adc24b884b02e2206c3fc81c10c321c767a782231cc11c1e98582b7092e212c0b8881b0ff207147dc8619898e214c0d491f2892f206c3fc80710fd6070427984fd038a08149a48f1b1f7218647de858507da168c7d785191f7614ac99b8cce82e30adc40d87f900e24c2c3f581c1038a125c3f887ef040a503c30d868d19b205c48de4497892e0adc40d87f900e24c2c3f587f51096081409291f50e3e1c7438b86dd0e0e1eb4a1c8fc30faa218c8cb88448feb01c43f587f919f61c9438b91f5056e206c0e381c101124c1483488308c3301c40e081c5281d125e98580710ff2206c15b88430fd61fc43fa87ef0c32081492d812d02ea1c7c38e87170fee1c8c3838725092e24c417d83cf17ea1fca421c2b710361fe4038930b0fd607040e2884310c2214c346820523ce4f4c1188f1a90870adc40d87f900e24c2c3f58619024e210c425820523ea1c7c38e87170dba1c8c38387ad2872125c7e187d5079e218c5fa884592622172421c12710361fe403881c1038a1a340d0921927fa47ca3dac4c10f690ade0448071056e1fe434681c7038a0c34187861702664b3440d81c105f6503c393879d0c7e4ad43dac4b30fe90ade0e381c5061a048409992a1259a206c3fc807126161fac1ad81c310c221143f884bb01121f5495d80830f6a386415b8e3e8113206c03881c109e613f40e280892799206e3fc80712616071c0e28335067e206c88387f08ff301c498581c7038a219c421831b0666216488387f8908701c43f581c70382071441f884310b208147d182971e35210e9e082d52616219c3f581c7038a0c3409987f903420d9c39292a110920c3c30b88430fce0d6c179888b0d2617843bc858904ca2222421c7eb00e24c2c0e288671086216418d820503823c6c0e38fa3052e20fa421d30b10ce06943f5809300e20d6c0e381c3038a0c349508133024221243fc83330106386471f82b3056e4be41b347a390864e9442b431f86322ad215dc7250e061cb41ad8093034a) (ReplayFast.packedGroup 6 0x1f7c0d481e08417199c34e82f883831f540d487d50f9a00540428593001a0c5c1b387250e2e07043f3834b259a0e243ef41e1802a02142c9838883831fac11d800d068a1f4c92d87df0482132432741b7801a021413183530d3a478400a41718efa37fa042c00d01120ddc1b88085250e0d1c27984fd0b0a05c434782370fd6071c0e081b7038613fc40088050f862064136820b0b8e17447958e3d1f063f7c0f0919f18fd02160068371046e05c40e087a30686021440293050f5a37fa3d1c00d06a20bd427984fd0b0a05c43ee84ff8f5a13fa042c68f0fd6071c0e08205100209b40428f2b0e0b0ab475e45cd8c4e454a11bc2b102e21f2c3f5823b001a14040e384f309fa070c27c81c504d24e941b888170d1e0b3416582050ce2062c18a87a282e31f2c28081c709e613f40e184f9038a0b540b882b122360b3416588870ce2062c18a87a3046e205a0b8c7cb02e220943f58501038e070427984fd09f20714423881704da08141518f16846f173400683170fd608143ed91050ace1c14151823682e305c43eec7eb001a08ec13488050686210c40c41718fd608ec13485cd001a13cc27e87db0b0a0d0c0b847db838e07040e282a3051a37f43ebcf1704563ce23e5c7cb0fa30b549e045c38b8634223e5c5cf101a1fac006823b04d20dc4347820506ee070427984fd0b961eb43e58dff09fe4c141a185848f970034943834710b11eb634781c704461df614b8e3c8d1f071c0e081c51f420a5c78c45cd801a0c5c3f5835b038e070c0e287e10b121eb441287e30d1e17343ef87cb0fa20b3416585dd0ce2062c18a87d30c4204b43e6877d23dd1f2e2e687df0fc220943f1868f0fd6162400683170476178495b87d304d20d0c2e587e68b9b20943f187ad0fd6071c0e081c3038a4b343e9915f0fa20b641368fa11f063cac2e68205170a36223d6c00d0fd608ec00f42fb8bd2184a00fc37104d1005600a801f10460bec13187ac8b1b163444185cb110116362e985cf1115007e00a8823003e0bee2098876803f007c00a87eb05f6024c00683170b1a0d143e5880b109e48f410287250e06468441447cb882600522c6c41310f2174c439401f802a007c20987f2803f07140e38365001a0d4c1a494370242007c27e92cd07ca16041fa84af001a0c5c2098699234e202a17dc015082620d200ac0151046098c3f0401585f61f5400a87e70fb6208c3f081a90f9a1f54346858d0fa64b3441087df0cce19cc1c4c4b30faa1a34006831706da1c9c3ce8ad90ff50bee3ea80150fce1f6c00683170fd61f2c95d87cd069e4b3417d87df0e4a12ec4ea881523e500563ee87db001a1fac00a8343068e1f343e787d30f9608141c48c4b126100563ed87ad0fae211400a87d2908b06a434c87cd0b1b003418b87eb040a16341b64015801a071c01181c5002a0d14a1b8181031603bc08b47d78f5a1f5c00683170a02008c23a8481227621142589154908b003418b87df19ae45cc3e548438ba6203240dc26306a52056381822b1261204e26381350359204602c8c848dbf12ec36f480f827e18cc919843306212026242933a8ff304fc8fb47f78f82059a3fac66724391fc609992d6835b06b40b347ef835645440b247c985323cb23e3c0a90049109e06184268f8b0a3ca25923e8a8b19e4335860e8a8703ac97544d98a8a13642a1452f8a5e508a3aec75d070d0e161c29468827b0e1409e47c1870a484a3bcc38528651c6e1c293b68e270e148754707870a1c4a2cbc3850b2d1bde1c292228dcb0e148e146d7870a449a2c7c3850b1d1ad61c290c08cbb0e1483e4575870a41ea081c385020500961c280248a070e14281434d8aea0d3230fc86f10d1187611282311c2518666fc822b1e0d182e25a8c5c8b173e041118e2689ff07040e2940489d312a4401449b896620da24bc0a110a111a60c79186847f068c11f443b8346347a1c4c1a3071110d62249042863b0d944bb42fd80b628fa053c0a726d108f6125823c85f3332c00642e3826e4b72170c53308d10ae62dd849a856f189c9a2427385c61c6a09cc50d0f09019609c806481470e1411d87eb0145099e01891c4847f1a2c914423d8aba436a103c2dd0c15077e0e384fe836b14c48c1417581524eaa0a8c1a126f104ae3f58831040a1ff2062c4cb07e902863f5887b10be493c4064071825a2a72006c7eb04760284006930b04d10036006869d025601c4265921e814301c400684cb236a495204bc26510250256050909c810b008c00a80ee810348f4871824480e3020404287e90346071c0e2800d22c6201409280710fd60d6c0e081c3012a3c2c796823f047a025c40986950572200417080c4812f071c0e2800d22c620140e08f2d05f21fac0e18f0b047a08fc04b8801040e1fac1ad81c703861a6491e872d0e4a05fc8638778812f1fac11e823f06b609ca04ac0850fd2068c0e381c5001a458c402812500e21fac00f81c3012a05d47c282f9012e099c0da88130b12486c7ca81510e12091404881df27ba20440e985010046070c40684351f26107438a880e83bf131400641518e461b743b886950346071c0e2800d22c6201409281c31f2a054426b84c5101a204421d865c812f1fa440487eb247a1c94381872d0dba02bc0d181c7038a00348b18805038609944098589048a025c6b7922b2741))) (q (q (ReplayFast.packedGroup 6 0x109c1e98c2b07d630f41f383971841132610680e917d2149c5be420d841a03a615680e884db1344269826c841b08dc1c1800509a2134c2f18c270e9e2fa422380c301ca2df428480e30056083439987a9184209b662183c509d61dca106c1bb0d5201a402281bb21061ddc3548c750cea083411d8c3d2482304a002c51f03222a240cb8189022e058c06e85c70d2e133c266863704da001448d844b17d613242d78b9d248e3112264c517199e1ce43ca85d508af180c07240058a3e0644544816301ba132401f80ef019a00145e1426d8a3e064454481970312045c0b185c70d2e132426884d3074219ec1f3803f01de033464b845704da10e459f467b874219b4268867b0c1a0f2459945c78b8e0ab461846cf846221d228fc7090a3e307415686ce8e13147c15482ab17d51a5e20d9353046d147e0ff839d8d2e0e7465182a905561c221cec697099e13442648c8d269e32b42d7838303222a2407280450a120e7428f875318321e442238bc50f0231a40de87a319620fac65585c50aa2329c3bb87331a311e8e34b8045099e13442648c8d269e32b42d78383143208ac2a5878b20f11e0617f81db0696004412c82168ea71a5c3a9451f8d2e147c60c8753855a13fa28fc697099e13442648c8d269e32b428f8ca708860644544864d19620e7407280450b5e0e0c5e28ce70e66286463482ff03b60044009932c8a3f1a5c27f82ad0b8a30621cec697099232340c88a890ea6193428f8c190a420ab41ce8bf30efb033465b451f83222a243268cb109da039402284cf09a24d3c65685af07061e4428f8ca721621ccc50c8c6905fe42f400e821c8ea7039434b84cf09a21324646934f195a1d4c3c8851d0a3e32c4653877d02864b445e2477d808a1a5c26784d1099232349a78cad0b5e0e0c858873314321b8463447538d2e064454484cf18320ab49a58bf28e131e4460c44c9853203a4002826b0992336c5f546cf800a2f2234bc697054a1e4234bc69705460a945f4469785461a3e06e8bea8bf70a6496242418e921d542fd4237899e134411b934f04822ffa2edc517052e176a2f1c5af0b62178c61646758a92152c61593631825178e5a48c168ba32284259889a888b266c23d89a086d7267c20b889884db32541fe8c928323064425786750cda134426784d30c9e178ca1283e9003a10c4136843f0ba109b63368675095e0644136864e83230644347836b08891a3e25884cf0c7f12fc25e89ac8bc706442f1863f0d1e0ff434b84b1097e133c4c4468f8d1e12e4367463f887e18fa367c4cf09a612fc4ca4697887e1a5a31fccf126a618fa34bc449089e18fc9a98d0119c60f14669468f899e134c25889948c7f114407445e383220dac136844486d7064426784c1133909b62c0826d096a0daa136c5810322134c4cf8411132106462578189032209b40b3438995fe104c47d4367951a104c46942b596b212cc5b0426d84da336c9a980dd0bc62f8c1b38005071212bc00282b507d22f5a2f1d35301ba001421f8bd88ba3113c66945c7800a2f7227fc005178909b613684cf0962273413684b1099e13fc2e385cf1459171e26784d3142619fc2088a2b0b02517a27fc26d096212f42678a2e84db133c50e84b304da288a160c47b16c109b61608317068e27dc2688a1b13921a641a289e90c4206a413689dd032e19ec27f82cf04d61e0227fc4d11436272434c8621035209b417389dc88af325c22b8c9289930a5c5e1449b944612cc50e441f897a12c4517438f924612f449b436b899e134c20f8b4085830644257818902d509b62f182d704da0b041b5436789360d9c9b186cf187a08ac6094367871e08c41b3449b97ce2edc5ec822509162e2a1c4c48b17b10d9e615848b18590be697f91ee856b06240c88167174203740024241855a30b211bcc0517d20a5c5f840e38092012c071420b88fa45720f0d0491efa38641118f0a8383178c96941b78b521d4a0bfd3a7055a4e8a095c5790afe140a078c57b0b061de2044c13f0c664cf4188895b010b05bc8e94015810a1f3c0448085002a1fac1ad800d038e070c0e280930ffa20fc0e0883306860d1c09588310fda04940cf8083036e38a41b8817f1c5603c415a82cb105d07060e08697215620e20e0c3650ffa003418b89350e5a1c9436e871703821fb41a48083259a314441b41c18ffa1fac00683451062496c8f58836836f1fac102800d062e1c2438f80a1848619848f74089811202143e74089810a022413184171071022631b8085002a003404480a1069e4b343da40a181424b3424d40a1836e18dc25e81c101424e120e0c4af0a02008c1ee813519d2082c25341b7897a21b2044c089010a00540f081c1098e0f74556813519d2129c30b8237002a003418b81a5036e46f211bc5010046216c105d10d227507064198837034a003418b91f30ace070486c41e1801a18dc1a941b78ace4362042c7d1010a06dc0e0c6a5041506de0428263010a005486c81b7010a00342c082f9069619c430b92cd0ace003418b81a703822184433868b096618fc3d9877109ae11d430688650b92217a0e0c567038222142e9887a8383069c006831706ce1c9c3ce872d0ee21a6404281c10c7e455423a87d911161ebc44141c1896212cc44141b7836e0214131820b03821604042820b0faa00343f3834b259a) (ReplayFast.packedGroup 6 0x216e42d85c68c1b1de43064a978a6a183c2f581f6949f15845274a8f8aca17ca544c633229111fe351847e89e713f4279858494e300141e14a5da53642fc8db4a4f860e0862521c4d3227528fe1f0909c945f085c10c801109da076a50ec6051cfd284e041896685cb1a8c1724a03800a0f024f4c01d015927561cb84d0939b4b0414248818c8a22024e0cf31085d26fe2f9820c936f3cac14c8e8e935b1204a4249a3800a0ef24ced2b92665266e22986fa932315544bbc62d0a0524c652e85f10a0521ae259886a8f5333343d4935c92370ec429c491597ee018a46dc92911a6172c493438f871e12c42598928914f06cc267489b86c614bc872488b843a21a627a88689113104448a4429870a10a2443c6051cd9221626980d381a644ea441cdeb088637ba440c64b041921fe72886031ca921ee9329360893312641f9487996c213044d04877897a26ca1dfc52f077d21ce1a483530c921f24a1b45f38be617bc281486f84761fac1b18213060a15d40ce486d870a12ae09e84aa90d313ec2fb48678bee0832432c5590a05218e106831508ae17da430d3af11a5217e182834890bb0c1403c8b4c90b70c140ce485984761fac1b186490af6160c269850290af190c324820c90ab2adc16c8afa90a701d40564847908e1814303903690a306ac0b2484fa732261a426c7790c1d212e041897890930424087819c908f3fec3018ff6908b1e2429f42798c0a142413c48438a721ad2420c51d0ecd20862428610902f208440b483f8c0a398a41cc1dd03a6115c163867b0a0520de34d8650905f06340c28168901720bc4058978905f0cd4199898e904712142fb481990320cd419989a290430cd465d4819961a0cfc4be481791260cfc4824815964e2a6a408c0c3287920361568ecc90170cfc57e48058a164242400c50b266e10aa3fdc0490a564bba3f9c6051c1d197e3e0819c88bb0334012445b8ede1dac3af876308b6117432f817709291fb623b87af244a4ce23f3c7e71c22141c70747e78a1a144c74347e38d361ad432747e191c2244416d88f68fbf27844df89c30fbb0b6c24847db9152229c16d88b48fab1f5445547d9870a1292046c0310daa1b3404641cfa522073a3eac41314051f4e33b84aa88c3145c23047d1806643243e647cf8ab24bd23e6c03326311f2e118854919351f2622b82848f872a9c2088a8e8f471e8c3e18e7304463f123e1c225046238c22afc55f07c91ed64708413157d1b469da88f684830e1425540e78186052c01882410da2039a3d9c22f0f5b08b4740413b827600923d4c2ad19991e8e7028f6304563c7a3d0cf251c1a08ac7bb479f950e1044541479b898212cc4c447918bf24c5237bc6f701711e060c291da8ee703ec0d584ff02291d4e42087c91d211d3e1e292668e9b028c12b4743848e256a30ac509052e1852399c05700a6067238dc50921011c2691f843286df114c994836e8df74f1c21f844f1dd51bd631483430ca51ac62c9909d081a4cd234bc07903390b962f582e48d1f06bc099834102c91a0e179811a88ff17a423f8612800b0014408452f800a14ba0dbc005036d19fe00294448cf700146684675800a343a336c00519ed17ee0028a428bc7001498b45c7800a26da1c5c005071516de00293c88b6b0014a20451f800a319a27fc0050e35134e00285b689a3001482f44cf800a32ba22bc00524090f4e0028a4e81a7001406943d1800a1bd21cbc005228d09b600286fa846f001485040c9800a0322106c0050d050676002819c82a30684197943502a106ee00285b721d1066e2068ae2832f001440883be832314243cd85d8828b00ac05993ee817f02fc0a280e6831313741eb40e58b4a4372071c4e307ad011624683fd0d621d0a002c005008a0b5443f8b74800b03940028bb301c606ec0c88a8907da0f9c13680e5008a00b4002851703aa1bc43619253177613c446d8c0304ea3382070c00901c1039602282d5032e062408a8c5f0d1d011662f8191151219fc0cd866d0312134c0dd804516fa2edc1068c2104da0f9c0728c271856115c61e80b907a1083662f804503760e5c072811117d20e341064045800a2ecc0dd83d3008a115c071cbcd0166039428680e2808b00140228bcd17ce09b40728bd325c247f45bf4045800a011466f826d01ca08dc6774045800a4384375908f01ca01141d143d3800a06445448b7507a62e441f38b9908ae09d45d7445783220fb454443d387a62dd4002845323be46ba1e9c1bb072e04445bc420d800a308428591dd185a2d241068c1681c7317c0028b911842038c30a41bb83760f4c66a8c5f186206445448bdd08ae0f9c67a4457800a0644544827507da34521e9cc5f186200145d941bb87a6065c0c4811718be2df428b800526a62e742d7843908ae17643d086f30376317c5be800503222a241f68b7521c22eba0ddcc5f16fa2e4401d81ba88af4d4c5ce8439099d09ee2da827a87a70f4c00284570921133e00284d1099311ec54b43d38bf200140cb818901ca01141e9919b17dd0f4e01691fe873b11ec2484397832e062427f80dd022908de0599400841b14542fd41bb800a1e7c5c840e980d2086a002c39d03fe0e74002811101d22df45f48237088e178c106839d03fa303c26481bb0056012c061838303222a2435e86c50e7e1d54354873d0e9a)) (q (ReplayFast.packedGroup 6 0x326a7bbc377149e0832790c69b11c9285e7908e0904563dba264c4c9092122d650b88b49eaf169426c4f558be60b4279cd31121a21be279ac59f0156095a796d46307e53cae106852f0bed3a0600b81410e6531662f982cc975f00bc01c8d428e131c2462c4b9996fa2ebc72b47ff8ffe3a045cc8f449e4b0ddc1ba8a4f25324dec4fd820d0592216a5c8cdff044e3c62144c0d105111ffe7408b910ffd339e1e78ce68dbf15a434486de942f104c50b4f2384964e2a78bc265119d3c1e0418c509dd70a8c14f8f4c901b203479d4e979e7e0aa47fb428781a20a1a629c6a318a53a067258f3b04623ff273ec89f082e26ba68acd1515fa0cf44bc4ac7967e2ac45634e67845a3a1a724d3cf207d127624e84a389460fc224fc3f907e6127c2af4e359cda3d6c118904c932f13ec4cb4c47988e3d1a68ac331065e263a59bc35515e51ece25884bd166d1eb63d68d150f6538ae0a5808c9c5340e42d290369c270d544544defa80e4f826aac50d16e314ac5b84b518872113474b491f96a2104420b891e908750a462d88429a3f39247084d199ed2111c74c4d158466453a403d40f100d343e21986fa9a0330042d5468d8552340218eca7714d62a7c4b2831d0c3613043464d0185263cba67bc4391ccd33d67ab84391ea933c6225843920351d4e67f875299df206451189f7066e252a623cfaf188e3962625cc4b07e5339e093849299c70eb41ef850293eb104c4fa4c9583163252670c40d22f901ee09a807a951f19e45474cab850e4ddc28f4b519276104c5a840d181a232aa4cdc2971fb91bee4cd84510df52fa606a80d117d20a0a66fc69b0c1d2e7e5cf83e495230d5453b42b98572036a468ca91082e10444684cdb951a104454d4cd98656335e19f83331501332e66588ae999b00ec6664cd58d3621324dfc361137d183634d860c829339f40a48efc99a70c2496c828899a312fc25e898e97e700d45f94ccd806600dc6f54ccb882e287a664c6790ce617042cb4cc38ec2105c1aa88fa932f13bc2c2489d932e104c44e4cbb8b2e103a65bc411160528464578413142132560c18164969300b495140e58a0e03924aec18522b501361bf804c89ff06ac27f494392ba250a195cb4906552576196895c86df00e41b740bf806202fa37ac5bd192918ae0d1909281fb03f487842e18d3e1bd2105c691041504ae65b812a814f03dc053405980b20b82032c62b00c932de1328014872f07741cb4969805e25a2630c38118c132d61a0920a93730d644dc4c9b8462326a658c1ab284132be8aa83889453163c29c49f9945227e2656c2a905263cd255fc2cf26de1972165cabf03860b2a4c0d39b13012b168a084ac90ab215416b8ac4995703540ce4ca7a632482486f4bf581f6440433e8bf48d1b06843464c8985023224141468d8d1a47c2652c4d30fb1266e4cd916f0df52a2e4b08a73066e2a2a192c3251509328e4f98a0d05ba271264cca0d13e60b6c4ec4c978bd23292498c931041931d61958c6898bb274c63a89c28e3327c438c432b98ba4dac500423f865608fa32ac69d0ca93256181828299270c0c28f4c8d940a11f45064c8592a60cdc51a4c75866e24fa5a6c629169931ae33986549453253419b8a2898bb0cc41978954944f114c223901a8d271a4c1b44a1b9436317423b8a269437286c5104c699386274c955893e98cf330c1a94c5fa77204524e5d23308662a221cbc1d3072d0e761ce89ca98bb11f450dc47b143528b64ff895314420544516426d89ea13ec2fb826c940714bc5014c4b8b5643642ad4315a36a0fd44ad831498930f2c5ee8116988b14243fd486d87620ecc4364c43827a129a3e9c18f0fa530f670682271e4918fe11682211c6d1106258863e81cf11040734c319fee3cfc1168e50985b062c03f865c92d72d244af833512d5305e6068c1698570c9c4af4c2780264cc24aec31b06662572610ce4b1e76088c7d24c1d862604dc3e4830e8e3b1c747dc4c19a7ea306471a82211c153066113822d1e45305e60d8bc7044631aa609c4c1130d303e3459132980b46d40d64c03850a331a538d1b521a643dc5384bff878e14bc9c34bf7a1fa490400b83c297eb16d4a24850297e700e46ef45f18be214e25f8c503123717c448d4bef9f924eec73e4beb9f4e39341118f3c97d30d7c0ce4be78a0e14ac571479b8f364e644c74be38cde1a042d54bdd80b203ec1e147458a561d14984448d891a08941178f7c97b314343fd458b8b163c525ebc66926492f4e27a83c2979b00ec60f4bc9844a08c471c4bc58a1a2f12114cbc91aaa08a46ad4bc9844a08bc6bd4bc5805a43ea403d3cd100e089c1168f28978708c41198f488f67382c3d98e5e976f012c9c94baf9c5608a472540738aa201ca246cf0704523c2a039c07307fa4b7c2464ba19af608ac6954b9da00a39341158fa68e970ff420cd30d0e9610623d6d0390f5a3dd25ccc22d1cad2e4611782311c952e2e707822b1e4d2df65be8233044e3eb25becffd04563e925bcd3ff16f208aca0a4b799bfe08947154b7581f617da21ec43d06660cfc1938ada969b1a743284b49865a0ce419d8982968315dc2be86b5137d2b8e664800095b3155c84e4abf8be60b3a55bc5f3239d2ad601f941c81ff32d407f8cfc953b326485f497784da25da238c67d032a11c2547c671151d) (q (ReplayFast.packedGroup 6 0xc2c14342d38cba0b4a711c2830ea5346e3138d1a9bd737ac227943e9c2702cc7004acf89a6450221acacf086937ae7b58f58993f42bc64f4cd9953e12cc54c4acf8892113c5674aab896212f45554caf89662ca2656c81521f2336a642c0fb08de16ee3348c84861f4cf446f830e886b10d4762430f861e0c342dd924c96cf105c5b34c99826a129a642c6710cf224c2625cad7050a03d408b4c3f87e21004401481f995a207a4b2d33d23a90a4e1498d56834329dc4b28a9f1532068495991f2985f0aac74e4c0f885e4ddc7e14be997d2300614193770cfd2fa61898c1d031a4ddc7d84be38c06383a5d7cbaf052638ba5d7cfe3052e3d325d0c6710cf219f44984b7d97d20a125a2cb5d08222d125aacb2b1617105c4844acf887e4102566c52f0a050b061608b54957b105c5af4ab9a70e0f84501c6e52289278e806856e93bb411477d84431de1019e4f180670d4227724f1c0670d42405a4eec60f0bcf17942f3812a90330e14256449982c64562033c9e313ba278c40c84990356454403387ee93c7126440c8a030d3a278c0b18c5b0b55278e4f188189407206424c869d0356046c8a88781187e1c54600848693c71a743fa865093af275c53182dd05ae2b3240cc81913ba278a4fcc0770dc9206640c83f893c712640d58819130b45440b34819903226144eed3430401261640c8263093206ac08d91510f0230fc38a8985090e0f1c08d8499228a30fc0d5878108ea24cc2b384af04ca0fac3f79467062e01640db86171192069c8aa8c0f13b72af458c49858932098c40c87ef062e046c8a280f5187e06ac8a887810e2a11d42578265098e0fac2189467136a32ba441c9851105206640c820104c612640d58265002a2f5c5f191bf13b6056c9008a6109d60f1c1e6800510921b94052938693b712643f78317228a03d45f181ab22a21e0438a811b08ea2f5c8df881904c612bc13284c7086223248aa89d71b7e02cc4c28dea93af298c55c82d916152616229940a903309741008263095e126413285a317c6401440c81630b4640147fd83f312b62eba40cc1ab002a1fbc0ad9201159e13ac9ec83c7079a00141e1907d1091202e07580ed02b6028c42444a1831a0664501449989321284131880b0b022f5c8df8a60902f104c4c2480b8b021a7486c83f90fea2f8c2628bff002e312a250c49904c6080412e84a08fc301242958fc88943168c7fd85810d3a0fe41f987f5200a12bc262895b18962ebc00e8cb90ca1126640d826304ca005424c857f0af227dc2d189db040220642508c990fc2202c05989d68943126413280150afe15e44fb826313b6080440c83cd078e11d424083a113ba205c250808312d5277624c8265002a15fc2bc89f704c6276c10088190b46275c05988c893af36ec6b78c2f1b5d206683a8a8b20ea15fc2d485a7079a0f1c23a84810742128421e835f1032115c219920113ba3caa250c4a113f228044a289d70c5648948e84819887a2064a3f84cd0882388a4eec43d103218cc26686fa93b709942d190051a2a3e2a4baccd912d5126624c83f88943321416d89e289332f5c8df83f30fea2df41318975193209744ad84cd093212845d0497584c60fcc5eb91bf0fea12bc5be8265079a11d4266849907ba128412e895b06a60c4c5d087db13ba25d450085c913fd25d68aa897505b6104c4ed4ba186a60c4c709843d1ef62e841158fbb1f5e14b47be4e13862610f47ee4b7d84ba098c2d18ffb04ca0fcc802895b06a63e2c5be88a9116e0cdc4464baf84ca168c08d8baf08ea384a848c4bd09622da2531c49114ee0b6c53145b581f616d275fc2a5051a3afa844c075109100e601c802f1a892c4635a8650959f4ec44884a21959e0b5c5884817902e1f6a02ec57500b927de2f991be93bb277451082db13ed417e82f8baca10312fc1aa4a6190aa298234bc0750d2d29862488a6105b629ca83ec0a50dc941ee99a885aa0f32a244ad91d2a0eb396470c8e630a5a34aa836c4651e55417e5e88b82a09310cc4da4a178886285a821c019015a034281bc43d0e31405e5eb860e9c8b44ec4da4e239c8a388c13c8e829097212c47b463d8c7618f480b4b25964a104c4894deb9bc237d42968dea90773b7441d8ee6929322342098948a037069c9444bd18a962f4268ad3ad26fa224a545cd1515153fee7fd8e54a0330a647ea500da1ae0e4a616c19318593f767ee940d1cb140168028ffb0166367c6178d6c9ff734a4726802f1ff6385a802cdab016639527fdc52b1caa20147264fab8c520d227d3c16318b53e3e12e895a975f3e3c1158bae9d7b0a4c1558ebc9ef740fc8118dbd0a5a3e625d7cfab1f4e2ebc7bd4f8fa03240147c78baf975e307a7c5cffb1b3a3fcc7c5802f183d30062d583c7000a300239bc3930e6e20124ccc89f082626627fbd00317663d027f3cf3b17663fca7eece591c32491c6954fc9a26e14fa637cc6f20192f462898bd103ad3f161568d429f87134c2174fb59f6a41d2797c28d1e5d3ef680e844320613cf67ea82971e792c6e484841316353ede28990a49697152c3554b3f88262cfc23e847716953ed623e8477125d2cfe474841308f62cfa264c49108fa13227d9cff310ea3cea740c0191d013ec606882849f5b28dc7f94eeb807e133a74bceeb1d2d3e8643783489f2706cc3894f818a96) (ReplayFast.packedGroup 6 0x1fce1af886283cb0a640f2471d870a2b1207fc4ef01fd190634e8b408883071c41c431d8ce6324a155c35d114d01ee03d83c507d20fb428d8897081205363b0891d0b9e2342069c9970cca1a9c433408b88824cfa03dc481002a01ec12c81b305da44f4472899701160fc42ab895b0b0a1474858820101f209cc0f8927d157245041ee80d3029a18fc7198e5c829b451c6ea90c920d5034e40a8ccb06d639f406983391841034e15187f2811701ec17681b3227a265c1bd866b0cce19a412c801507d6022c06984cd0902265c858851d2402076c8a88c2681a7265c33580150fde03b40758ad726862da483088d081170bb42408273237e473c8a080cd24fa51cc5b480ed099901ee240826906c6034c1f8807b0222044c17381ff03fa010c83e808b102a234477d83dd015616da045c363002a1d4c0b786fb0ec2167c05580d116d101ee045814d002a09a406983f10aae01ec240880b0b063ebc13482ab03f248040ed87810026095c89587f908621bec40a42ab892209a410082470e3a451a045c01504d2034c1f8855700f6022c7be880a829b034c1f88557063a0054134807b0476202c41d81f90b063ebc90091510f02095c895913f02de1bec4eb836b029a0aaa18ec26901163df4320407b835641cc18e816b03da05d403d42aba2a60aac76b483b84d20804830824702de259441d863f108237ac71982a3184121064eb8b07065a308241dc7df145a41ac2e78fac90171904405826908ea080487c82470922221c38e87df18e919064cb8641101721049a187808c8343e45f5431da29a41cc27f40d384d20d8c24083eb081a034c28e83c7063a191c3208bff001e076a18ec51d04d2210435386651135034e240826907d6103493e84af06c611d44058cc305aa044408982e720fa0f1c06986470c8213145ff889b002e006400285b7028220ec3a98309063920ee77d8a62863b22b43b08e331075034e1b1856711ca265c26690e5010a51fc06987531df60c72661c48104d20fac670480b84d20fac20684af06c611d440584cb0fde0b54661488985463fca3b0c761082e22227aad29b079530f68ec82e10ecd30b62cf8b69942a28fa4d5cb69136612cc4d54beb901a2b5c8304b91985a3d524c8c99113a128561d79044915b22b450a489d87e20f1420448879fce41b45d990d08e3b2e445d9888717d518fe31f8c3d0e39040e0c58193020517ce2f982ce912f3ebc9b844c3829e130c48f414f913a105c44b414da266053c0a68de69cbb39741c74897912e227272ec43f1cb932fea0884bf096232fa8b1d3f11ab5221e836822d110d2e463f98b911fcd073e01981ce90832104134515b8f8205aa41dcdef13ba3aac29582ad0b9e20ec6a2510783de095a4b7c33912860c844b74fada20e3eb40a782a91bfd023e047819316c9454e6dc901f1f2a3ce481d513793a6130449f4c7598ea44dc4b5514f83fa3cd413451499e46083256dc32d06420cec56d4e7d9cfa49145b4833921b63fe25b4c4c1096a2da28a3c9cf082e229289bccd718e9210628e81f910824dc412b51339d9a3fe40a58e4aa24f49c44fe511b881a09a2167cc2d059d44363e3909c99c33384100510792a2105c446506d8c0a40823f9c7f320da089c868506d8c0a3c9a336c6470c8241b43365105a05609a2880c2ed25e53bee6f78efb1b7d0356142828301aa44ba87cc20121e307ac1344c2b928629a461589c284ab095499a4a6394c62a42875c2e7126543a64958ad701f219d231fc63f0e3943860f5923ea1bf181438d50db85463d3a406c80d05460a7c1528e90901b203415482ab1d1d2e863348ba0944311dc510410183e204040ba4fad9f5a3cea86bc1a7268d43463028f50a0d741ac7fc50c99bd60a6c9354d339a5a110c69950c783ee080275fcebf27294306383811c84ef257413b90bd807a133a858c3c725360802857c0d105013a6685782a905563a624c0c981092139766da80b31cb940c621f8449206140ae872917d04ad12860c284a0a04b40948158fb900e63e522cdc3ad0b361022652c13100fd1f4e27b87d3194942be77182ad1e99428684e840b0b360f022dfc5bf01b242827bdcf7b150d429669182ad1a410c0637a830113a942863e38efd8b2e42723eccefd088e41520fac7d9094e07d409e50938bda448283ec5170a2a14247ad50759fba2342661ccc3123e172448e50458f8e103a820c2ad1db9318e1af8280947f00943e38a3e91f323e448049a398c6268a1b9c3730d4d363614b8d8c810b02141415017850216f418940ad80aa02b2806c47b1541017602e802495c3105c2098ae090f3224420b896690ef21e425f8876a00b02cc82b49e9a116133c4f480ee99c333841e34caf995e2cba7fdc559038a14dc94d8991137d3f8e8a0935109ee0902642c463086505960c6818502c911a6890867d19090c2e16182c5061611a40ce4981a722260247cc411082e23e27eec91f0b9624727e4c401078d1a2e348868b0d2a2daa7accf5904191f1e05287c69f63014c2074faf8cd64a9a2edcd050a2e075c93985da9f1719ac29c4f7d8cd2475a08bc707022d225e20888969ef7105c4674f6988863da2032c06505013dae083819c82bf057c0ad819c9eb30e5c2d0410380fe040a77dcbbb1d553b1635a86529c5f3d1c14b8fe08cbb16f44e8430b833a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28144ec8a070eba2822069c1b10172026c87b90d3236a042c0698209248231ec2e34209836202e404e811101a643dc86982d504ca08241a6875302de0efc06a84f70b724e1ca0b434d895e11d43cf8b4909020f1c9c38807275213dc33688e48413044406981b10172026c87b820912ca200a104c1b10172027487b91b504ca02bc186875318561e7c66d8481270e13dc47c8c4681a706c405c809b012243dc86991b50216044416a847504ca034c257820924824cd42e384ed09f615840448311050a004c1cf8481069a12443e1835512be29e44dc8a5e869b0d343bb847306720cb44bd8411224d11ce68193f909c90d36963847306aa0ce44be420982220b5423a8209077e44bc6008647100e0d3496343bf8d4e13340448c00869b12bc23a8b49098a1dda104c4af0ea62d241f6880681a706c405c809b01a649044ad83f481a706c405c809b21ee434c8da826501a6259416a82090d4e30045f486310abe48341fa420992ca09ac23a912f0cae0a04009941d090208241a68ac719b50d364f58994841318fc10440d3836243dc869811105aa11d4132834d0ea61e7c240839901a6201c634434da36a0c340d890f704ca195c3a983e91856464c3cf83c519b61f0c2589024840f081c176834906a618a40d880b9013a43dc86982f3077e12bc3258bff04ca0d321dfc20705da06c405c809b04b60b9c1df924107f10efe1a483530c5206c405c809b21ee46d4633816f09d1081e176834906a618a418b81b10172027404d809121ee434c8da825b05e60b9c103851b0c9a192492083e918ce464c0e3826b02de042c16a847504ca15ec1df848109ce26564ca899c958f12c43e14995a82212fc258841113292676583869906d21ca4387899d08222b1a4cecb5315622b2a273c26508e6139c2fb90b5179517de8aa8a7c89cf099427285cf216a32da272d0b515762c545878b13137225fa239d143216a4f921dfc487077e0c565d08472840f0bb41a981b10172027404d90f721a646d408881ff20b6096c17982e705aa11d413280af062a12bc2628207038e05bc58e834d078a0e6c01280bb037a08269638777169106f682d8d8716e206f43d180010a121394273804b21f61af429d86a90b4a1bac1048cd8869b11d48ce8af11646497c3cf420786a611d413280af18ce4cd412a84f509f622042ee85f708aa1204232919d15e22c8c3cf899d040d0c561a483530c5206c405c809b21ee46d408882d504ca02bc1fa831512b605bc1a683e50a8e13b427d8285002602ec1cf83c5037a4b1c3bb89c70822273a3bbc5cf145906f682d8d8716e21e8c000850906fe012c29490fb0d7a14ec2d286eb19b206f45ef87770b5e39ea66ccebb08c23ca266bc5150a12143c8264cd39ab60a4e15482928f4f0cac3d34c5d98ba251c19789f2998744d40004ad595aa44fc5454c5d865a0ce44bc4ad185ae0b745684be7a01a1242532c5a517cd1f763ee8a648f4f1e9c62e4c8b95ae13bc9008c7493cb0a9464544a5894a190c894494593ca0c8c4a245db852e176a5e9c2170432005c5e94c93a36e095c79a9396934746d486989a2976f2a2c649902720422edc6dd4c93951640fa4b7c96f185531ee1f9849f12b60c4a1a6d233069931d627b90c698c746dc10045d58a121752613c5090a1e3de260ecf67052e3faa317d2332256087431784a4979b3fb414b8f709793405c6254b8b8466383a5b8d3d717162f249eb4b19a3d200022eac6030ba92a963018f74873b0e745a4496b8cee194241dc19d01a220ea069d37111ca034a490c19301b61f1a48dc95b100d21be124886e916f14cc1e146b78b22246a316c6b7116d128e17983cd124218b40fe927905da01ec13483c70c92190c326852f0902044c085811121ca067442e8f350ec21bec25185b692430f3431688e505da24841a5835306be04cc13483c7090243942f149218c5a01ea216c42d08c2378247ccbb31bd64504a1d468d8d1a38ba3d3ccd712d51afe47c84170f4d18b62c082f3079a12041e383cd08ea09740ff826305aa4bb41738b19074216a42d385a306aa42cc394875f12422a9431684af02560eb42998b6706be1afc7e1838f0df62d1e2098b46954b299c8e88aa492430d54257857f0742005425984bd1242104c5b883ad02562f3432085cb16b12f361ee87d296e323a42e58a8c96332dc45408b0d0b9e2c625b8c3c70b52169c2d18c2716e218b627b8bf7179a0d7c3168457198e30725e6c34b102a1d4c22b81d303d2306c5e68cc096e30f1c09583ad16e1309e24885c914ed2dc698a838896cf0d2c7114b41a0fa2d023e4cc630f912b3633d8acc96930d544e1496386aa2332448c96308262242490c8e3124244c485949b3810626ca5a0cdef13ba2dc47554adb923e17243b0407fa232257403f4ac58cf63d6255cc2971fa92aae6b382971b2d298e6ca82971ac927c672182971c15214e42989f6914f0e5c0fb489b8bd60b3a443c6691f15214e2208ab684a3094442944c389861d8243ed06b053e436a433cee71d223acc6a28de90a1a30e2432d08b239e4e0a431c4b1097a2d9a320caab19b10d861b0864090834974406483b80f2334a18ec667063920e628b8b48902b2b6c4f840a9815248ba2aec34318f509562ae825488bb071c22e480b838a21923fcc01504ca21f204bc0970029) (ReplayFast.packedGroup 6 0x408a23cc4cb0cad10963348cb2884313b4900438b8ac2086a1b9c2971f0d0c3e6f482ad1c0105261878df102910c3e7718e5f029640d2161ccc309b10ae68208f4684b71924321857b1261090664a85c7192a0f4a0d8c2c3040e067206dc2b711ca090205cc94312de25146154023a1a6008a04ec1591ed5026e4eb84c908fa2882011c023036202e49dc809b013a036c9e08a0281b7008c0d890f701b6099412d861f0a85096e0118c0501b60bcc0efc4cb264106f633586730ca1036e06d8023090a1a0c07580ed0362209437b41ad85fe42ba06dc02301b64f042a181b118bd036e17682e704b607fc06d811125da008c07580ed0362099487b80b9236a1bdc04d84fd001a058c0d683e507ea13cc1a28497025e173c3f587c30ffa20c49278832835b00340e2802304ca4b341a5919307d204bc9f6847d1f96173c3fe40db804626b416a81b104ca02bc87b80b9277246d40d6809b013a05948e084af06e60c5c23a82b9078a204c265839b07da303c1a580db038e0bfc37b80bb037a2d2486581de81b7036c012858d0bee104441a42b9804606c405c8165013a46d40d693b921ee26b49c3804317fe13e437b86f50571008e8698022861b24fc7b48cf483bf286c9fd409f90ea3632011c09f004606c49dc811c81cb03340658c6680470bcc176809f219a008c0d8826521ee096c05c93b9236a07fc8e081df106e1594186803f156a518c077880709d6033c0cb930308f22b54072430d83be06c404f80b9236a433412d88372772159418681ff21ee0bb401182650f3e127c346844b27bd077e04f81b1017247048da825b05da4334011830f007e518c0ef8630861f027c17681b10172470404d91b504b643dc866802304ca0c3c1a9834911f2312c06685b926ee220443983f881cb2ebc71489ce8047027c17983cd0732096c0fe82ed084a06c405c809b013a027c8e083cd007e11748da93b90aca23e407780cf0046171405780e507da0fa4621849f08420e2c7be87a709aa36e481d8f951e9e3f9402486148843286c4b7863f27e640c4210449f9832127a072c1b101724ee48da809b013a027c8e083cd007e11742b285c50baa03922b2d335189e171a072c7a7013e06c405c91c1079a00fc07780cf0046026c04e845d236a4ee42e280af11f2201c87a849f09ca286c4b2838b08d2000433886790d82159486a83e7207639847dc80e5207917560778023013e06c489f85c7100e127c50d9171071619a4588449f975e127a212c09f036202e48e083cd007e03bc06780bb0136027422e83cb04b607f48da85c505e60bb416a8265062e49fc1a48c670c6e41e499a895b248213d41fa8a71095e11544be8425092211f46564425836243dc04f8425037206c487b8265015e267414b81cb0baa08c46938e1514ca391a2eacd9b183a347c7c48001070201b402486ac884b09940578995134610e42d784250eb21d543628799000217546cc49a39eda358c5328f0e933b28b42e792c6932b3de47b78aa508722d124bec265015e25f45a485f7132a268c82c85091339268e11885a51cfd26766ec8bbb1f3926567b985a51ee925f64f88a63000214ec375802912fa31fc9528fee92fb3dcc7888f750b4a31124b2c4391b69257e6328cf6927f112c67a484f8a5e0f02318c63118cd20de8e08c4b019a13ec99a8bc886e7192c1b947c589d6518a38ec06d28a518c6276933489cf4c5486589d289cb12fc25e895488e7070c02d8024877f4cf42ae84cc861f4cd44ad80d3a48213b4796409f81a64ee48b280dd036202e404f809d013643dc8da847504ca0c3c0e29335042e256c92084f509da13ec2b08f2d090a12049c3871d007e11741fa8311095e133418b855d22aa0efc23985cf26fe444c53d44739606104458a43bf95fe1044584430f88e606c405c809d0136034c9dc916521ee46d423a8261268608041878485090249f401f845d18ce23e48308c2b093e1394248430f81a606c49dc91650172027423993430402098404f90d3236a0994187946d152e0efc34d917b132e0d4c9cf430f84c211cc0d880b9013e027406993b922ca43dc8da8265090e4d0c100944b0c62322c1638b4f0f8a0c3c1a9864909cd18c6633895e88e7034c23a8473090206c405c809d01364ee48b290f7236a098431885c5240213ac9c34631840249f401f845d18ce23e44039061093f30ac4e4893f22e6270a239c26103624ee44278483134602e404e809b01a6459487b91b5015e11cc0fc8ba7007a127c22e920118ce141441b8ad5176e1d7482b863088e706c49dc8483134643dc2fc8265015e11cca01484f836202e404f809d0136034c9dc916521ee434c8da826504c2213c5d3920107f20fcc27683e5098a4c82427c4870402213c3e28c890692257e830879e909f512c243884f11f2322c8318b4f22960c3c2e6835291f3319c186484f8cd2199c33586a7242a0c4c83f88810eef00fc1fc413b8212071406488490276171a3aecd6f1b3a09e46c5466d9c3609e472046319f223f8413c8ff28abf08cc6ad44e983ba074c499915109a1139e0ee81d30cf619243218857049e3d62272cc210c0a4fca239cb711b0e1e8c2848cc3260d0efe54b8f2109a10d363d3913722aa270a143c84f166d081e03c830926560a1a069c2e705da0bcc0ff825b03fa081c069420993ce)) (q (ReplayFast.packedGroup 6 0x1b2461b4af1839208b460b8cc4958f18149834aab8f8e102a552c47b2825257e2d280b3194d1136228844c90f737a477389a31d4d0906895895b28fe21ea0b2c165048119de9bd86628abf348c2af8d6a8707008c7bd4189809606220dfc6f1006e0ab460540ff89f603fa0ccc383037d05e60cc81788b7f06344af44b9805e3b52052c4b90149006e00d85be8853140421442c58cf20b122bac38d0ae909460298250863b19dc18e4aa38ab245fa54cc1a90046435a39bc5070e6d0b3e9b782ce83eb070c0fa4a15815e2cfa331c35d1eed03fe28080fe8577198c15d45bf801e28520e3c1c70b7d10a627b842895070bcc41045b5801a2c42238c59322e212041d58a93285e11c42da812b17ad1b4e15286d28f3f2a0c3cf84131e2d2a5e34b821a94f700340d5915a94f30bcc3084a71807e41fa467c8cf138929ae21f8d4c94d331d41424a67a44e0802532c559181a41ea344c205064e2a8a113c807182e2ed41138c1082fb1a240be45a19c1e3c9c11393f28aa7154c2d0491b92360fca272c09509ca13045114a5f83561fda516c31702da33ba514c4af07e91a46348869915f5288620b8af8919f233c0418960940f1d8425e891e889b11343ec47b78a161eda501c2470f9d27de28d87bc831301b401480b3031244524f5c2d5023525a652091351da91ede3db800712d1278e90490dc93a314342d2909b1935270e01184a2810b13341f3806582de02148e98064937351340598aaa934702cc62244298bda10a24d0c18d030a059a4ced2690fed26361a4835106ba215a4b2d0bf088248fa1d3c16d012906263a4873f00960ff40c483a690a346dc79a90a31925113e2bf8a29025506fe0df92ca859b45f41664443889e403c2219002889f113c21f8ffe9057425468e463d8c7a3fe431c8ffc902b124453382db15011c661af8181031a04cc85e468f83e627da194d11d10a10bde40a832905ed05a688e8168865318dc38c8329066a29a20bcc07502f1034e17980d30c21165601180150e2509562048255081504ee123820081a7034c0d5813b07a61214241813306be178c648868f0b2a08ec26385b7131a07e45d3882b13ba3aac4418dbf01662c62415c13301a6008c0d5813b07a621441a28c91199620ac4b2498d8046318c9328b208b2b1a842ca85e68d1f04cc06981ab02761a3c1af85e3090a008c134929f131a26561008ba700cd263629a84e892fb008c590413b92fa034e242813306be008c00a80eb01da212405187c7131a131c069813a90072e9c100413b890a120c076813306be212407580a3004600543e38803022251b44e840d3821206ac9b0813b0d2e034a4c6c485090603b4099835f109203ac0518023002a1f1c910880382c6507c03b895b13960f9440184ed28c525ae82384471de522be01188ae905712bc4b5882a92fb0bcc3c0482b890a11d401189091656406c3ba872f1056098c579496b890a008c585496596be105c494495f8316063c42d4955852e36224a9cbe31c150c2e22b830a92a32544118822f1c3125467cc822d1c4d253e019822325791b862d28f428d8f00cc1188c4118fd136e370880c88b72034248417d8b1215a40be42c58cd20b143e4421f88ee1074258845b22f107ee2d781fa83af08b401983fd00da087c36386cd0e921bc41eb84db03ad16ee8db92650ac911ae2dd846a929b0bf48db494ba8b604e24a4c517005a4b524a3c023128b09a41b88200928730f413446c981664d5202fc05f0d9125062868c72927f17ac66f4915809224549884921804609a2488c0b30e624d64a28448f83fe123a446c51113c5213e498884e9103195c0af906f12d521ce34e85aa907b06ac2db4837881242741e291c088df452c23748358cd2421a15cc2a905710876024821c906728142e78a0c906307b4134482d84d2093410048259392234c51c8a99153601c45354813a4124dca3fec03325262eaa0bcd1e304aa08320a9cfd304d102c60bc80b102a51fa64af8e688f873c2c14b8f848f3330640a446df93422d8436f8b588eb3181c60a47578cea0d2a37bc7a7108d0c2e1858b7c829305b40a480948deb05bc91991d4814b049c8b340958046223404a841712a1025613280a5128e252437a80948bcf183c2f385aa814b008c4a485930ded025604a80a50eae1bde4a8841700462232052c3e707d2252c05283c528ca223420b895128be20a437b8952814b252c011888d082e2544a2f895308fa20f204ac7e9012a4274204888d030a02941d081a7082e251c4a883ab0eae25341cd83c5129620a423b895525121dbc3af91d112820b9c389475784ca251c4a483cd128e12144a9894b0b2620a437bc5c912a91bd625785930fd21bd41c2c3dd07e22aa42cd839907091bd64a784b112951ab61aa8af88d1b0a04141801d265519468f191488c63378c6fb82251bbd15d66668bf286af19ac63542f986ae024c17c421d805a4afa0e2c1c50aea087230fc0ed01d6071401287c1211104ee08480ed01d606ac0e2821d002e01d427f813a843b087410d80a30ce918562e283f8891f07e403344379222020c4c6442789a624c421b43db8a9e123c213875707b5176e14c909e8bab132c0b6458d87da225a2b2d29b1f6207da2b0ca0b082e22aa2a1c18d124113f622785da89f3349424fd163045a20b224bcf991e72) (ReplayFast.packedGroup 6 0x2d723a3d30f00961d1a4e8c9511bf126de4fa88a884830904403498d849e09a24c3c6571f56193a144cef905111f66318822b04623a2a2cec59d04d11c164db82970e0916762ce9106889b44445358d4e851311343ec843f1ded01160228288846f011411b4697808a1a5a41ec0451079213e022884e88d701142354977808a3c92328c0450ca1096e022825a82cb01140b24427808a109a180c045060106c602281b0861701141854971808a2b1230fc0450c3d0276022809c840f01141034965808a3baa0d6c0450359258602290bc92af0114857494f808a2b3241dc045107524c60228ace82bf01140af4917808a27a2442c0451f8521ee0228f2a90cf0114521485b808a3a02068c04501a1215e0228caa9093011442b4845808a24c2415c04510b5204e0228bfe8f7b011442447b7808a2752399c0450e6506ee02281ba832f01140cb4005808a0012297c0450a5d06de02281b68cff011433f467b808a19ea2fdc0450bf5178e02285e28b8f01142e345b7808a16da28fc0450a3d134e02284d289a3011426844cf808a133a38ac0450e29115e022845687a301141e840c9808a0322106c04504190676022819c8f1b201c4564759808a2212305c1270c151b9e4848a050106261a045c08b096a12fc2608b5a8d930114655801d208519f633e8a0a8d03279c04189708cfb020c4c5466f917e020c4ab407192122cac56e8b2900e2292227ec2f319bd0b96172829109f90baea36942885cb0bac49f82e50cbf0d4c31cc0d3069515ce01190f089fb17ac37382eb0046492487843958ce225da1bec0450356197a13ec01304fa2afa1b1cce31df9095694d90a922f90846932895b04a907ee77382111d2207ec7748de906bf27448fe8c7e84233b9c0fd8ee906ba3b746a2835f06c60f1476f804b16fe1e1c36182111bd10d8e0fd8ee90b4a07fc7668d450a0e3b8ca2b87870d8600040598de886bf0d745d38edc86bb351401781fb1dd2440c1ae8e9103f21e34753435d83f63ba43678de884eb089494e41fb9a8a37a477381fb1d2209d476e81f90a5a3a9a13ac1fb0b8a3a420fdc1c910ce008c55181fb0a360fa477081891dbe09d43b383ed1f5e3b9484e8b210ec20f142248ee284eb2a8c01485a30b52169ca33887b22fa091c29b81fd044f259494d41fb83923b743648ea7176607f440641e398ba2714539833312c1074e0228a96832b008c484418f8eb2321c79f40af953a11ca022c37d0089018e377879503f501160ca8517008a2ea401680631a3a20ac0c780af20c9063e1188be0815f145c37690d50de21b3405785730c72345c1f38be1251a33e2031cc0d00c6320c8dd8be080c702cc5f04045832a063c0318b73008a2ddc15684610de21b340f181d31759078e01980af181a2e0c1f6822318aa052c5d24045808a02bc8798b87052e074ca0e8bac83a700cc1af83630ace1694118827520be4ac45cb4063832a145c01681d3009214ac011806324f21b142d18844832b2ed461b81d3031e2dec0ca8c3b030f00a40c34195808a5074057418f83a6009c5ea85a3031e2ed41138b7a831f2f5405786810cde16ac1f48027015e00fc2d181950cde1a042d58c0d031d06560e98bb1180e268c5bb418f8a2e009c0e9818f032a0a5406081d50dd6423c5b681d317c22ea467c8c830092088c630419583a62f045c389a31939063e0098c80830f16944d1404583a60d7c3408187031e19f41ae804521a6078c3db8c0d177a49e42d18be106fa2ed4016850d16da1e243798d090d5e08845e3898d0696065432690f302cd0df63db89f7015d078e869927921a6074c05781dd24f6146c0f18045016600a40e9804900c21b0436590d324f6168c0ff8c0d016600a40e9837d17b2253c641437d8052074c113c9a3186d078e3de8200808b434c93d80af008a2dcc86983c503c62ea46068b8324f2168c11387890de60df41ca8b7a86fb14341118baa844f074c5b684d90a1a18245bd81ff171101165b9835f06c6089c9588c0d03a62e4c5cb80451759089e5c98b8303a601cc5cb8ba9044e4b9c5d6422787d202ba0f4c5110456204c94e419597820a5c5da40af89fa245c1be8227015e07a45bd8b77032a1b3c5d64195832a061c1b18a651706088c8b044fd922e0df411380af03d206541af8681030e19f41b190f316f62e1c5788bad14ca26349418b8302c618dc11184fd17492bc6113837d16f6245c36781e8922f089c5b947b7804649ea31dc50b2485089e1be81d3259e089c5cd8bb517820a5c5dd4227804607a405782270c76074c0ee8363128918ee0e9802f0b46307a113caff03a502be057856706fa303431d81e9044e2ed45e38bbd0552088448b422783d2074c364822701661edc61b463b815e30345d4837d03d24b245c68b7b1706088498d86f10e7610ac5b945b180462322113caf1044d02be057837d891e2f52057c0af06fa16c45788c3a8b6308cc1188c1a86fb2ed45e3822f17c902be0e980af0a5607a41be8b0317362ed401d931b0dd21bb45e38bc117ca435431d85b11a2228649744b0383d200d40578b0318764c6c378873b0857142c2154b0383d20d7c1b18b030a8e152c10c86cf18212c0e0f4803517da02be0f48cc11a3a20ac28880af186e00ec11790650dda435487f40af83d2074c2478ba924f20124057939295ff))) (q (q (ReplayFast.packedGroup 6 0xd72081c3ed020525565608af305ae2a123eec4170fb922168af85ef12551f763ee8abb14fa0b6458a47dd95a21f72436ce8504463f3a433c28d1bf9216e9c7891690172c0c6828d5d0052380a2bbc69b1485054e00a857702a51f661f883f30c8e13322f3c6a10bcd1be64c383528063333470180311d25144620989c686b30d5457e40a18e061c5c050418383060d62057d23f015e4d5a017c02f0a222ee437c47918ac2509c45645a18d36513c8db44e789ce43d2110d3f30b4208841168e38874f0374257814b074d1cee2048aab019a3322230c80d1ef50b3e54782ce88b7211c308845a80c7018c23046b79c9219ec7338f788cf708bc5c54553807a046a269c0230ac111be14892f326410b36151860524dd070e1308259038614c42a941c384b207f40fc82cd0386146c8588b2083872c8412c82cd253607f478e81c30d3e11bc1a1864d0c860dd41cb88a710b615ec281873b0fa511be0fe92f2859b07f40f881f30af6154c166864325e50b360e1869f041a26fc163851b059a0f1c59043b3a62a23721d8ccc922190b4e08182c185e64c82081c10302220f2a081c023094600fc28d83e9002a0f14160886d07660ec41698d130bd21d9c4cb810308dd0b4e16985a90d6d0b4e2518bfb007e146c00a82d309f619ec2fa8ad70ab2155420f8a7b011618fc40f90f509221e444e9441f86e2331a169c5850a06169c269909285830b04405857904ba041c08681d28583202c2d38023094616a449883c517f600fc1f4801505aa098c1698c9901d641c41798b690f920b0420f8a1b179a0e72160c2c117de3ed44dc84c885830e3c32087d913e2112416085cb11d11f660598a630fb23662405c0230946146c3b388e526e20bb48a791048fb3112430188e886c3169c1b0464787da1f641e6864d0c8e15ec0068583109a160422087d9804619341f5858125e610aa39dc3e9078d1106011807a8857446c590418385aa0a8c76940218042369a06dc377088100868098021202a10ac7c681f91ca20d7c79f402188563e3472880b30e760f341e580211f524f140fc8f3e80430fa429b80211016156402d81c3048e4c7455187a5253601e483182cd059642fc87e909d03060fb406d93cb19911cee72880b3005210ac7c681f91e7e143439d8fa90e8604ec011900b11561d1c61890070f9e297239dcc391ca110ae67687d90e7640540248e51005202cc03680610d821b14365873d010e10ac800886707da4042433c14b2686142a3ecd00b00921f64728802901660184362873d08560fa480047d9a02a1cee0ee82010a560e8c3c3873b197a1714800479992aa356232ec3dd28ed18c63ec86311d3e088c75d40d781ae4d32142c2810cba0a1237bc20d0606147a185c30b10191ade1bc86a689cb08945e840078462001a227c80d0dee12421dac6711e610b4e2d385a9094607fc2bc83e907da0e6c28d801503fa13948d483530fa6140c35b8f310ce2113c1e283b5188604f47f1843310ce1e6400e82d30f2e2d9c26444e586a613922e8c88509a62fc2272c7a7094607fc1f685d109ca3d3c7dc903b1cc229bc9e245d1894607fc1f6808b0c7d126e31f84f90166174220fc41f093528a69b08a28961f0c0c1a74b0b890644ea30ec61d0b152c1e61a929c8a17379c6a1850b1db127de20689428a1702cc2858ecf160e3b6c28d89f71d1e08042868b0f178a3b4461c8b0b1d6209742d385a91ff64762587c5a3161727dc747850d0a163b3c5838edb0a3630e47588023027647643b3826907da0b824fbc50b1d9e2c1c4fb8eda960f02cc01485a506be141c74787fb160d142e2858de6960f07e4752450b9db2350c285900490471204411468f8046005427584f50d1d2c0e01a802f0076348a299c5330f630a8c7e245339ab20a9469d40078166144c5d587b10de2001c84b42cda17e0f0c29982cc93a3171424740a1824a081405046618cc2090a371d22d0dc515f64e88f1504663c2a2bbc5770afa335223fc2f108fd2bfe333837706212bc63018037055a11848ff86ef09be1e549454a2384ba288a56ecd391a4608bc6954acf84ca005451f4a9f8316060c0c99467032d24de2c983dd28e6118c73b4765a31a13323aac265002a0d2c1ca8cc6897700dc25d45d18ba2130425a89368977118437886d50dd21d5415691250eca12ec85644479f7e111c75a42c9859206720f6c1ed09fd015e02980568f5b2a7c28f801d158a03420a4c7ad02912b36468891d05ba1afa40bc81711292b161248216957f008c92c4a4381e208322c7c265002a163a3f5d46514851b5e11d87eb0dad2a7e125937a953b041c27f41c583561a5c0e249858356261254bc629181129ae02492ae8933126441a4a6581da0df252ac58116411c8607c837c86b33d0414b8fda838303cc1ac876f0ed61d7c35c87210381294e1158fe894a333446098b2e85d30ba43e4430b86161d4a526c0cf197120ee01a91028cef086433b85c709ea13ec07c8b7480af015c0f8883a8e2b0f04201871494931fd485c4a43a4ca09a23a3c3fd0e8d28e69e592e50861288e274806693eb0bb449049e9814609a2445c88b0ca10bbe1778c529183292454189e914a6008c4608413149a164c4148a550b9628e24f4ca510046105c46049d5839208d24e4c9c9065a0cd454f49c994460cc44e444238846) (ReplayFast.packedGroup 6 0x14372807707ea0b4c2c08abe813701540b180eb01da027405180a705a6026c03b8023002a1f1c17682e713ea256c3fa8c03083e13ec37a83e4814f015404e80eb01da028c0b18abf0b02292204dc0ed00aa058c08883cb283d015602a825901ae029c0d5809b20e2080402b929b09d6313204dc05501ae029c92b809b20e2080494d83c92641035e053805524ae026c2e283cd2641029e02a92570136139c02a81090356029c1bd813101ae08043d590670b8e03b45338b9902b60a7c1468fa314a638fa0adc02301ae08040768a6700aa171413180eb002a056c3de87c711a1056e0ad83f881af029c098805503560dec334810924ae026c1318023253607e40da8ad717d6419c2e39147100e239403d84d101ae48520dac0a700aa07e4098810924ae098c0d5802309ee13ec4cb84d103a6201c0ad8315228d04c60d5805506f619a492b826301d603b40118015237e31f48e781f90c3e1c8465a87c71256265c3c640a7821201541a080a70262062e44282d08263008c00a80eb01da06ac2fd87c700aa0d040b1925704c607e41bb88570261054e01188ac826323445038182814f056402a826324ae03b40d580a714ce239426840a780aa008c00a80eb01da06ac2fd87c702c6098c59093d90c2a03b40d585fb00aa0d040ac816324ae008c00a820106ee134439981b50f6e1b94498863500ee310a04dc05504c603ac07681ab004600541488a79090a17ec3e38b2080ab0154053809a823b244c20b8b3a8137008c02a811d0136034c172834b10822744134411d99be054c24c40a794f203ac0768109090a120c0f680a710a2080421081c48137015404d84850706047402a809b0906121406980eb01da008c00a86a10a3e45ec09884eb09ea2132098c79f28be16ec533411d80aa026c24283830b261e7a04dca7900a9015e88c84d080ab015402b80eb01da008c98a88d3150a105c54d8367147a25da02bc055013609c40848475023a03ac0768023002a2a040ba87c703160df40f8813080ab026c02a8057056a173c58642b58046026c138847500aa015c16e818b0b9e2d1c43040578b96015613884750136124402a8b2d15f62cf4198918880ab124402a82710212029c08e809b01d606ac01193d900ae4d0c13485a70b5224c41e383ed07d2326418a82c70306424415a431581da06ac8308a7b225a515202bc11d04e203b40d58023002a015c0b181590bf60c541fa4057823a07e4248805504e20424053811d0136418402b8361900e139a02bc1ab00ae187a18ac73313f109c602a81ab21860f2c18a418b80aa008404d80eb01da008c00a87c70f7a04d4873818b157a236a0c5c35510c60e3a0baca9508262372098c81513b60b5c16e8ad2823b015404d81ab0402047418a89d101d603b401182690b8a028c05383c903161ef202ac09b0356015408ed3d92641015618a8055026203b407581ab01f214dc011801500b61f04268827122f9015602a8315013603ac07680230402299c4e8811d02ea09c4134417581da2f7427581da823b03ac07681ab004604740ba89e90bf6057c31e891e80ab0c541b0810908621a3c098817522be46fc1e185ef00aa43a2098c0eb01da008c00a805b026245f2218c361021210c40f6929a8863008c18a8361078a04240ba806715990d8618a907106c210c42e28200886303ac076917d04e24a6a1b0c3cd062b121c5999071086104c63e38a648137008c00a809b01f20c540f8813114c90c560768a67093246fa098c023002a03ac07687c70146026c347825104d2484434e836101d612648e7851f1f4e06f204dc0eb01da06ac011809b08f20424098820114ce27444404131890e04240f6929b062a06340ad81591efa48540988656862b4a6c08481ab004600543de873309a21b9427584f509ee01dc18a91b9229511e604d81ab21862ccc218ca610041026e23c84750e2611e423a81ab27b2026c100870708ea06ac9ec8023143609a409d8b7912ba06ac07685950862329223cc02309fe0424555820103da09a42c0826908f2058c52441ed804600540f64aab89fe04240d580eb01da008c4e881f914ce220613480a30bf6220227fc4ff0e2717141e644ff84021c1c01084ff0fbd1c1e12e8f5489ff06ac08e80ed004609a409d8023002a3f2c383843187d20f320bac0eb01da008c00a87c702ea0df2053c023002a029c27f41318356008c00a80ed02621c4c09a8159156a03ac218848308c60fc45cf840f1f5e4c82547c527226a3092531c95b1ce90cbe197832d012919b63368e6c8cf70a8c7ec44bb8cf64f3a21fc43f097525de2c98ace84eb144c13a43958cce0e52432c0f702291bde2848ac68bdb091c4bb45bf853e3af2280c5010ded03fe2f680fe8aeb0d145a640318aea00c203ac075158909f600e827c89df06042df4207831a081a00dc019003510a627784288d1f0b9c3474843a2b2210a2e1c0490b85129e33c8864894b12942534991862e2b522d9c2a3157102c60cf80b087b716cc1ed425b8b06096a3e9c00d13211bde27787d2813b043404e42078302081a138c27118590b1e3e482c70ded297614682a51d19290e3708f4493e3492c5bc486786e205c60b882a310cd274e0d993d0938f1e3c87849b984b207da4d1c9a31c01261e6aa8e188abf2b742af8231045a36f21aec2a10536)) (q (ReplayFast.packedGroup 6 0x3cc265814c81e72a6c5958a830845036606c84c1096a2d7c0798b5681b3025c0cf8b2b15062d740d080d8833f0ce454d40d980462494041928115ca1d840cf8c291e0e05dc0908b570c6603641ee8b53095a177c552847b22d9068636d876d0db21d8c0118925033e1d845958a8316ba504c552847516a60eaca3880d928ee106c6738b5681b3008c06c876082db0374875414d835601543f88ae5004624942ea8d0b062e0d1c5ab8a9b130a0b9c584862105aa0bcc5658699126a2d742f0882681e7008c49280f307ba104c5a140f3898a189c01189250ff2104c5958b43015203cc255410387ba29fa06cc65d165501e602a91448033053400c89c3058100660a685c70bd2040c2f3816d0a3609740fe85a70b52098c0ff8265002a159c00c85591546490410c83ed003a01e41f185d105ce178c218808b0512068200cc5e9029a171c08183e90bce09940b681fd04c607fc2d181e107da0bcc00c801320b600541108c4301b21d4c24f4221a0b61e9c24f830f0936139a0f0c5e9029a05b40ff85c70206416c2f381fd0b4e16a413185a30bd60cac3a981fb05d2139c15684f90442268c0f045eb8bd205340b681ff0b8e040c82d85e703fa098c2d182f3093f1e9c2df84e7093e08840f08d55134517a62c0814c8bcf05340b682630b020d4a2e3c2c1029916fe70089871cc5154e6938d770446355a0b6c14d02da0b02215cb6f102203046c9416d829a16041f6814d0206098c0b68c9113421d5a103ce7f1c163554710414d840e270c01181ff07d2146c00a85c70b7e0fb41cd814d132e1d9c332937102063cc44e082890ec2332c20685530116007c31f414d8b7e081c4e180230a3600542bd860d0046053410389c3004610aa2dfc20713860f1401181c511a20bcc2df45c785e6081c0118435029916fe48e85cf0ec1168602a8a70886b0eac0e2420783fe081a169c46305a510b6301871a840f081c01182ed164210d40fe8269229e50ac055885d05fe08dc7bd880b20fa511c999876914d61cf43799005085910d60118b2108570bb41f4911a840f0bb4011820707d210aa103c02316420b9c176802304d210348a78f7b1546008c2d0820702de178c1f5843516a916860ff875307d6044440f84d5175d079e03683d707aa137424581e71ae11656295863a8b1b27cc50791f31411156e4bc898f23e626222a9c0a91339147e05c86290f4d13fe02a87ee89471a6c84644999fa61a6c8f28b2109962a5c134942b24ca07f42d0447f85e6120c64b447980aa26b2002c0050e290b062c082c088631f243a9426d8b8e09b40e944218d4a436220fc1b321810ef691f91bf0bd6121a1ddc86720d10e3e259901a871717942e0438788fa2cba1bec12519b90d8e02a948286c3008c50a8fb4862b11f423b89a6825333c47de40ff873603fc094400d801a3b12169c3bb077a13dc8ab42b58aa6489a142c481086509c65ca88988233033402a80ee814b131c8d54097943e025c51985d3139d025e01188ad0ac2025c1388095014a28ac26283dd19d602a409e80f387360fc2052ca1f097e008c45688b3082604645128477034e049c0528a3105ca277c07983870cb61d6c3b5915c814b049c08c8a25083a12fc23b820b0bbe05cc3f6876f0ed60e843af87030ec6499422f8493014a26f40bd86fd0cc109c601188ad0ac204645128a1f08ee22cc0d381ab050a47ac55f84cb14564994055841d074216dc3f69055090a28c2112c3631975046650f8271012a12fc08c89fd044a0ad451882dd139d0ad617289df05ae273a08cc2b502320b4c27e8a3085a704644e784bf004622cc0d3820b0eda1b6c88589ed05a30d0c88042b58bd228c42e789ce84e3008c08c8791157d04665198119097a287a08cca1f14660464138809509a60b44518847d05690b4607d8023217622b215ac48105aa18ac3ba872f19f643144fe4271812a28cc269827113fa11fc15a411982320b5411289fd05e20ad651885c9143d04660d58055004603ec08c84810ac10a1625e84b1146647ac5154271898208961aa8225144a11dc50f422586aa0894518847d143d08962f48a0b00462a4c45641ed86ea09a20dac1b50e0907160b583c6836b0a8c52e416b8a360fa4206840902d64dc41cd801f002a102c55f878114e21cea0b5c3c70a3616320afc5bf1d7d056e67d91cb236504d602a8796826301544c240ed8a121f82075c0551961028e2a285e6813b40847c885c31b5d026e1518171051a1f5a03bc7a110da08941188e3680ab03ac076802300aa0b54179811105ce041c1768077013612bc0af80a3013a0a1409883ed2686128c83e880b026a13e411081fd04d207840acc5a30fc104d66468baf1691027607580ed00aa041c04d815f014606ac34b838b013904c602a82ed01d603b4083809b02be028c011826900ee0bcc3fa809d01ae132c27340d783fe201a04dc0550136035c2c082d281af026c03b805505e61fd40ff825d0caa02741b040a7835605aa04ec07700aa041c173811101d603b40d581c50b8e13ec0998c4b0621026e02a89f501360154176810701d603b40d58023002a028c54e81ed046e0f4c00b813507ea50ac2ad93611325026e03b805505da041c07580ed00460b4c2c1857b157e225c0e280a3132501de02a80eb01da06ac011801502c6056404e80a30136) (q (ReplayFast.packedGroup 6 0xc42026c051032600640b3851b0b5201341e58611040214dc131825d05fa2fdc3aa845b089e1f4c17b404d84ca0fa400c83c507da028c73b825d04c6080402681dd04c202dc04c8413152902662488687262a4c045468a2d14ee0264871836c84c3237498a88d2832701440b3879f07d215e400c851b1cee1034a33819305964a6c0c7405180460144111c1671ef501461f6851b132e199427983e902ce008c1cd88d1086a270402841e7948a0264564418f803208020b3c019036a16841f681670a3600648308183031e518c1e283e9004605ac252876100aa32fa0c7c3ed0032060c83085a1007e059c28d8ab5004600541f4818f0402038c0f3840d076209a400e8f9283cf14dc00a83c304aa281c12d90930dad063e1f685a102ce0fa400c8023002a18440c1803f0a361cec48e8a07031e15ec33d846b06c1059e00c9061036a160402a881a82b7257484e4045912a23dc489815b12190106020810f021a1842020c2f300821e5c022803f008204d426740f1829a0f2a022c041090a2572020c045007e010408d87810a8a120c4be8c63081d0116022917b073e2e9c2758611090615140118b210b760802022c0bf05e607548a881670f0224cc08a80f703aa29e4241843322a201140788485174e008c6318461164232a4850840f07d219e43358651044503c606881d50046005404581e701e213f2022c4a9246616f4022422380ee15820f3c657063a50a20ebc02300aa043448b41d585e62084308848303ae15141f381d483af008c0518b2083ab427445887c50f01073e5a88d1882b337bc15481b11bde0a8c75589b50032047c0118dbf199a27740ac89448363289c0fd41338f4e04cc17b4191a0961fa4118830c82bb162c30e8618829b0804071853722fa10340fb414b84c20532063c0c704f5051e38c831081cf09340fb40e380b60f2a03ac371019a2c7417f815d00ea06c414040c3807e1df205fc03f0231007e011801e811b512c206894c80c702cc6c340518a863bf2027c7ff0c121ada026c3ed07d200641f182cd0a66416c071804d0a2e0754378804f00a235fc111806280a3416c28b81d50dd21d241e28051011a088c6c1814b08a2039c63c8d81190a35da046c7fd0296360c95483fb28960802028cd4f1a7e4aa42a883fb18ee01446a640639b9a352c2288e2a809f0b3482d80190a66038c1f1804d0a2e0754375908f0dde1e541e283ed07d2013ca258051089a06440318da51ae2437c6e94063803216bc03180e704ce142a031cda917fa376a028c3c505a5013e2ac802307da0fa428d86b113ed013607182cd20b60f8c1f683e9009a013c6e684511a95013e22680190a66145c0ea86e90e921c2c036804f08a2371c1ec83fd25520f5c1ea8d830a8e12243d288df05ea176c6cb404f80da0064299851703aa1ba43a48d4f1a920ff425883d4809b0b3482d80190a66038c28b81d50dd21d241f183ed07d201440c8806d009a353c6a68d49091617fa026c06d0702145c0ea86f10daa1ba43a490830372006405f808d1b522e8c6e38dd107fa030c856806307b60f5c354804d028e17f4300854d009e43b2046c5170296039c5b7808d08563714004822d04460ff46da8d810f9e08ec12381e6832337346a5843f1b950146166905b003214cc071851703aa1bc41f183ed07d201446e68d4b029631e40468d910446237c6bf91a90ab21e943844051a0b60064299851703aa1ba43a4908300da0e940e783d90322142c69e83fd03ae47b402892a903f608ec1598d3f0f9e35021ecc749210636a46b983fd00a20f54159848911be365a0e7cdc71a92052c0e78c79045a088c6c78db11afa0bfc38443a580da145c00c8533074a371c6a4814b039e31e411682231b1e36c45018d7c874b01b420d905b0a66145c0ea86ef0f2a1bc436a86e90e920e946d48ba31a9e02fc1fe83d707aa138c2a6854f092a176439185fd0c021dea1d2c06d20b614cc28b81d50dde1e5437487490322142c1fe83d709c6099e5fe8d50832301b482d85330a2e075437886cd0daa1ba43a4814b04ce073c63c819111be122499341918a66154c1fe82111519038e16680190a660f8c1f683e91ac234ec6b3806d01ce358c6b483ed1ace34ec22883e91ac200642848d590c0a06446af852901c61e0c2a041918e9e0802071c52907fa038c0c842cd87c60fb41f4851b0032518c1e282cd1ab235a46af8d611ace1814284852900da0ff42a0877f0e7e1d241d283d508aa122424593511ac50b3628d9463078a0f8c1f683e9003200cc1668da11b5636a46d1852900da0ff41ec86af0dd21cfc3a483a507aa1154244848b26a236921ecc03f02321e62166c3e30a36518c1e283ed07d200cc28b82a303aa1ba437787490f2a0b346e48dc71b86181403691ff09ba137c1ec8bfd096e175a166c0330546145c0ea86e90e921cfc1668dcf1bb601b41fe83d707aa1374244848b074a374c22a935087c70fa428d80191a4634a4698851707c6518c69b83c50c0a34bc1fe865905990f8e69180191a52416c1f68d351a42114469b85170546075437787950c0a2ff426f91fe868f1b0c27843298046498a18ac5630b310ba61468f328183030489142c180aa319a110c315088907863ee88c8834300cc997419fa11621920a6c0d9082e2a0c48440f380aa0ca206cc0d9133e) (ReplayFast.packedGroup 6 0xd3e23288b6869b141c0148968863b169460f430d9cbe0d7c81c42fd8f6632ba16dc895082e262a166cf4f09aa3d32159c2cd04ce141c1598f4d1ab6384c2d282db1e76330ca2b42db84ce38046ad818703fa3c2a159ce0105660b361448f528567099c6ad8567030e3c2c15981fb05b63d2c1f38f4f0e860b3216dc2671ab6061c78585a51c261d2c7a483c528960fec20c42b384ce356c0c38f0b0b4a384c15983e71e961d2c7a483c5017e0232159c5671e9e0b6c1598f49078a195c52842b384ce356c2d285071c260aca16dc56707ea099c6ad81871e161694283802902861d0c78d8807160d0b4e01188a0859b201c1d342b3805243ea133c2cd207e0acc1338f50859b0acc2b3827a8597013481f8dbb04ba0b2c2a4854b205a256c7dd42cb809a40fc1598f510b461adc35542b38b8a07e46dd90211cc63e5c28a874081b7013406d4289809a008c06d427b9ea240fc2898e6304f63eec61c8dba84f740fc7318f510d6e09ec7cb85131b7602cc5c2427b9ea240fc2898e63006631fc35b92950e8640b2133ce63009a008c06d90210a3240146dd422384ca088a130cb050826241212fc8b514221724316424f8fca240a113cf371c8e08c47f8415b82b60862111c4990c7107d66fa82311e0907ce0d9867683b70bfc86782ff0f5906de026945e82b70f441a74105809a1fd2071c04d21b102f602380bd0d5102d644684dd100900be017931080f3013428e934080c7011401180e3144223da022cca3020a1a44530868f01f202d4022826505aa038c3688bd715f62bd42c988b113a246fc23d88730e8601e403183dd151625e48bb8af6820b099407188f6816b298416a8105008a099434880e315f61b442c987f510e601e44bc80b51516056c57b860722ed056e8c6893712b902d613280b481c7008c071926305ba3dea071c0450046038c248923b0b2621cc59e85d31659038e53080f905aa01e402281e300460b743cf88cf0b2621cc1a9883e816b212c4f940a3808a4364368407b878e0134011807a809b0134022c0a304ca006402280e3004200542bc8611247602d43da857f0b52169c0ad40e38afe00640228265002a15e430885a90b4e038c5fa8b32816b099416d82630da1028e07185a7081e011400c895c808b11d400c804504c604c42c080e304ca159c1f584c71cee2c7c3ea8b2510d61b42022c22301c616041328567008a12bc1f58e77102e1f54592833f04c61b440d191bd0c2e06da022c01904c6028c0fa83f1079e088c2bc85810afe11d413280150032076c55b804507ba07cc5924045951609942b3879b008a02d40db8b0f1cc1076e2c083f1079e099400c8567044e1e6c022848f016a394c7358e0d03b62eca05aca8b016a156c041858c844f160413283dd102e1ed459286d124760b6c95542238af215fc132801517421de424341f58b02099407183e91cee2c9400c80a303e748ec2e5879e82b305645a041db809a00640518854838f13dc0f98ad682b700643478852829b016c9c3412b890245f2071c04d0032038c8db80670032038c8db880281c7038c00c899481c715fc0e3404d809a123c12e85a90b4e15e42bf8265002a006403383c7216214dc429404d84ca00542bc857f009a1de400c8808809b0134131814c809b0e6c1f683e90af215fc13291a90b4e16a4280812b01c609741e291d9009a07e42f883b50a7101368d48015003201341418b91050a07d20a6c14d07da056a0a6c58107da099400c808b029a17143d3887d14de09820a6c2650299038e1f4839b003215fc13280150af2038c53341c78a6e00642d385a904ba089a0a6c0db029a0fb4131835302b7006409840e38b52169c0718019079614dc12e850303ee115c85f8bf70be505362c080db80f6036c52a83e9081a15ec00a851b00322e9c55a8cd508c207b49e8407b80f605ac1e28019038e01ec0b5820107d20eac4e3814c80f7071c03d80998ce619ac33c80190402093c4b8407b873601ec28d81da80f7013403d839b023101ee06d857b07da0fa400a851b003202640ad8cd5002a42743b082230af6006403d86430c9221240e189bf08ae04ec12b81ef1045088e2bd80190796080429b935f0511056e00c878081b7056c5d380db0ac1056e1f6851b26e20fa400c8223113a056a111c1c701b622b20e3c51b0736076a06dc3e90a360fb406d9371038e42744d0803f023201320e3cb2115b604d448e40db87da146c332937107d2036c0458aa90985036e28d83e90ece0fb4026908511ca4dc431f80db283a071c41b876081b7146c00c839b1642103484e818d030a20b410080db09a1071e1f6851b26e20fa400c941d044622740e3828884472b6c410891c81e30bf48be404d809a16841118023002a0fb401f81670a3603c423a83c507d21cec46883670b0215e402a810f1122259448b825f097e45fc1a9863f069903c6111804d00321684011801502ce146c1f480f111a233240ad40f187d2013400c85a10046005428d8579156e11a40784223956a0136011804d01321604111419391b2284c04b4099809a008c04c8193078a05ac00c80150a3615ec66a807b03860fb48a8898504b204ec63341c384d2070c4a2419381320fa40118015009a00640b3851b11a20fb42bd839b038a10d4206814d128617ca04cc5810099014618b82f7072a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f600a813c8957008ca1544a580464eba24fc0150b2d126e0119244892b008c48e448f802a1ad2245c0231175122601188d288ff008c465446b80462372234c0231199119601188d4804b005401244618046229222dc0231151114601188f0889b008c4794445804623d221fc02311d510c600a85028857008c46144238046223a20cc0231145103e01188b887fb008c46343ed804622f21f1c02311ed0f6e011891287b3008c47043d7804622aa1eac02312190ed60118906874f008c45f43a5804624ba1cfc02312150e1e011889886db008c49443598046238a1abc023124d0c660118922861b008c47d42fd804623b217dc0231f690b96011892c85af008c48042cd80462362165c023118909a6011893c84cb008c44942418046227a114c0231129088e01189388433008c47341e9804624ea0f1c02311f907760118902839b008c48241cb8046235a0d2c02311fd0056011801482d33c0c7808df306be3a6a097c13b12b5048e1668267009e398207dc03d0231036e2b48080807304bc6ad81ff04ce00e406d4081808a020206dc12f1ab607e43ae4039825e356c01c803d01b6099c2d292271b79036e0978d5b04ce07e46b7852b01b636bc4008d2a81b702fc01cc26701b636f40918daf007204bc6ad831d01f5048e09785c51ab5036e01180db1b5e00e4133812301b636bc0978d5b0b2a03ea091c267003218146ce406f82d2048c03786e282d31524a2983d7024e0ffc371412f9a5600cc0978169051207242af81cb1b7a099c28681a5252a09744ad8db28397099c0b482891b7a16940e4855f012d05a66d781691b7a00646ce82a3176505a60e485670abe21d46d7412f825e36bc0e484f910e904be09782891b7904be6bd81c90452152c133850d0b4a15bc3c986f30349013e1af82890a1a36f4059926d051236f405980330392201c0e586bd0e7e013c1e2902904221d1c942902f08aa090403e856307ce0f94219862e809f072414481cb0d8a1e2435e9083100e008c6de80b307960c340b48201009e04ec09782690f1e4a6a0b4c1c9006607f44a88169262208ec4fa41cb851236f40598000834b14346848bab1a5504be2d184d9059502c6283883b0e6a423c36780b11b3a36dc6ad8a4101f707e46b740b18a0e4012051c2971fbd01164e8825d01f60694051812f04ca02c41b28045039607348f28b2506960d6405282fc839b015423a8387099632c20e5c0b1288504be058812f2641069607d80a306ca01341a9869d21b202c4132923b0f3e173c58d41578a1a055a0b4c04d0b461fec5ec81578a0e3d4a07dc0b101460d94022804d0b4603ec403815702d2392c79d8ffd1f023e920b4c9c506ca013447781a503c5055e02680fb100e2714051836502ae05a447781a5863215d44f3416982ae050c0518265009a03ec40388ab034a02c41b28045141a4b6c39287031376024c2d1826702d214340ee8bab0dd6423c29f8b6d0a4a09120b4c04d0b463c6c7a982b31c0207a47a34157809a03ec40380a306ca168c0f181571e363d4c159854b101622347a3415781460d940f182670b4614340ee8bab00661bac0b4908f2136073207dc0a306ca168c4ad80fb03c6099c0ab81cb0a1a0774019816918fe323c0e641dd84ce14342d181fd1a56386401687e0839b168c64d415781460d940f180b1008a01342d18e4b1e763ff43e58ff481f703ec0ab41cb84ce168c15981fd10163d1c60f8f0a82d3013413385a303fa36f43f08f9881f701342ba80fa82af01344ad8219042e13b4008839f07e503ee0589320814702c4051826315fa2bec2e48af28147098c132869d014502c6058826305e6015411187ee816302c413188ef01f61a8452882f302a2184c23a915482a301345eb40fb8d42038c13182650da102c635080e304c60994368826509321a84071881704ca02c435080e3009a2c7c58d945f0a8a1e7c16a81508163013435085cc8103072c06c8081004602c457c80fb167612644c5908108ee11fc59840fb839a0362058c023121e072c06c82910162077418b898b097e03ec59d901b0eda1b6c543867d02ad03ee06c81dd131612fc0b481cb01f62cc4011890f010247ec56f8a0b05ca19f45438ac325021c449c440818102077606c81cb0046126459d81cd8ba62a1a040c081150e03644c580df0162072c148831701b2262c25f8023121e069c12c8a0b0cfa292c0aa80930db21b6c050876d15be4ab48fd8b3a81f71a8ca2740b183961a8c0b480d908ea11dc17d8b30810303644c584bf0046243c0d381cb02d22be434c8b21039a45541b6847508ee1cb459886dd01f602c44ae8a8705ae47245618b35252e50b483b81dd1496161c04041cd99422be20b4c0d905aa05a457c90b303521cb43b883571316073459c91910f5e2cec2588b3523d625f20e6ca8706ae262c01181cd09322cea1abc2d502d22be4859872d0ee2036410582f31671072e59c80d90b9e2a1a0b4c37100320b5406c8a870396262c0b48475074a2be401180550d5a4bf425784b116762c841ab882f20ee2cd21d2ca8701b20a442e78b3882d3072c4c5805503562a1c0e68b3b099605a20e6c5d301b1072e54381cb0672025a0e5c1430046243c33e8a870032282c7328d2b03fe27d4a078e01048e07340e58e190fc2099a1cac22f045a39ba1b0c6a710f5) (ReplayFast.packedGroup 6 0x140a0e1c4c50239060e28e8121823a007406a804d024211040c1807b00320804472840d03da13a20c1c01d01aa01ec02681c5003204842208317078a04744cb8fc90a2a0f741f580430a9a060c338910f060609f40da90b104b219041414183803a035403d804d038a0f147e4811d0086153400c82010e860fac1d783ab132e060c85881ed05c613741a8418384b207ac1b04121803a121406a411d81aa0074242801d01aa0134220811d062e01ec0e28997268603741e2801900aa0fc41ee840301161ef4090911f0436060c656916b0a7d047603d804d01aa07144cb801d24ee0f1400c816307d61f648e9835081ab035402685c681ab01341c1804d0ba6047204cc41707b501ee026897d003a121403d804d0a66013427c407b809a13e415a804d12fa160c06a82e9003a01ec321804d12fa0b042bd8583003214bc04c81c30402137c123902a81ab0a2400e83c7244e003c00880d485d300640af934320c10b06026864905d10ad6026897d003a0ad416082e98d361102160c2b50af6160c026897d003a006426a8440856b006432385830af6192432182b500f7013403d897c856b0134144852f08624d7c22b809926861bec2714285a1d61f7a141c04d003a11d400c81831fee17dc20b85b0843712444d5818281ab0d3c026801919be110432686430c9221242ad93a9085230fa02bc28300410076142801d009a0e0a00ec0d50436006400e804d20c2248410081ed06ee015a141c67b05d1015e00c804d22321e3c3db8cf300ad086e142801901aa04ec12c8019003a086c83081b504b74464160421b8c22124488c811b00aa26446338846803b007406ac01905690076142801c811f006432382e0803b0064308808f04b6007412c80d4803b156400c821b002e007453440d58032013406a425b811e0064026878f01ab04ec490408f811e41c40478019009a035478e825911ca265c4e6820081ab023c02680190402169c06a9211132e42dc1b140d5809a4664141867f132e19242ea408f8032013404789970c4616e4323820101aa096c2d388492232046c189919884b7096417092c281ab006402682010f1e15ca047c01904b611bc12d8019009a24840478201089e15cc56b408f8032160c32380d50dae3df4047425b8032013488f8201075a16041a4857306a6169c2ce86290c92096c3f943ad86ea0ddc12c878f06010cee0268019030a02ac89e8920853b01344be428790fe181c50e428585120f320d2cd0d03490886026858526e22b620acc417096a0f520a4c955050d01c60388a04826728841f140cf886e2832053c2b31e8d019e17b834b03f5006e302850a802b42ac23880cf009a164c5eb87f50842005408d878122a2439ca3783c500ce288c0d5876504ba27442b2811f06a6473c3d3828503f612a4045901f20660a748ee401582920b5402684210b2616ac00d80cf28c2168c173825d13a207f41d682210062047c290846b09ca10940998015014e05bc25784e702b22a444e4833b161913962d180cf009a108408f846b078e042c1a58675094b100c1f9442580621092235c03106a61e9c212c267007207ec3f08f9128b23c2a110c1fd13a2013412e80cf28c2164c41b895b20b6139c076c04d0b46361c5b880ed02b9052602684210036033c8e083cd28ce07fc0a483e701d5052602683530eca05220b4cd211bc21f846fa401b88ea033c8e0946727aa0134a30811b03fe0bec50d859300360e6c83b83e70b160884045808302d23a0c5788e0c875b0eb44434311816635946eb835f1bb1033e2f5804d01c61a74352846b094a015433385930036168c4bb83990196033c06684250622089481b803904ce1714159802d009e399483484e50b7e27ec71645eb809a038c34e80552211129602a803f221111ae07186a50d3a01541a9435d83660bb486142db84d21294235429d85b60d747a0829d1e9d0d7615382a11ff10b6e7778e9b06ba142a011c02305b505d6011817484c3008c130425f8046097a127c023049d1676011859c8387008c0e14051804622d200ac01500a1064e01181928bd3008c4cc45e7804618b22f0c023197d078601181e0815b008c0564435804610d220fc015083d126601184988bb7008c83a40ff802a03fa08ec023023909c601182708bb3008c37341ed804607b20e2c0230389017600a805c82d7008c0b542cf802a0b3a057c015015d15de00a85768baf008c42d45d1804626da1d9c0230765171e0118b54876300541d845bb80462fe22d4c0231471169e011898c8b33008c4124597804623a22cac0230cdd01c601180708b1b008c3644225802a08922c5c01514bd1606011882c8aff00544274579802a33522bac02310610e1600a838484b7005412d4437804610da213c015084d15be00a8cc88acf008c8a74563802a210a2b0c0150fc5156e00a894e8aa7008c4b1436780460d9a2a8c0231421153e01186be8a9b00545b44545802a31622a1c015113515060118cca84a3008c128453f804621e229cc015147d14ce0118fdc8a4b008c48b4117802a045a28cc0151741145600a8ce28a07005440c45018046345227ec0230fb50e26011838886d7008c1b544f980462342279c015137d053e011814e89c7008c3b044df802a211226ec0150fed135600a884c898700543b944b7802a3e6a256c023164d)) (q (ReplayFast.packedGroup 6 0x43bc6e74003800601348e6800b0092017c001804d07ea0124005804d04ba256c0fe827f016602ec2898c39170a3dfa05dcfd100c3145c8dd405f809a07641188f8f20a5012600581c9009239d412e822112b60762024c003009a4732005c12f00161714707400b801627446b4400b93a2000c0268f7904ba0fd40fe895b1e263c9c02489108007000c026812f13a2098c7078d6901660f9c7b2806d03fa3c4c02480bb00161adc613815104ba076412282270a920e04014804500c200541cd86bd03ca075c74e400b809202cc014805f2519000e05d812f13a20f9c0018d37041a04046e74003800602ec289812f04c607f402689d102a209741f3802d0182076411882451cea389411383810a92012400592a50dd207940cc8df50b4239e2005c00b00d2085c17a8278818302ec289812f13a209741f385a304fa1aac08080b31872151c36380e91f8d000e05d8513025e098c4e883e70b46099c25d827d1756040437886ed1b9e1b3486a80b3000615c419b845a8177168c040804d025e0f9c8298ddd1d0e07f47cf804900da0e044e88f79037202cc91b826302a209741cd822500c2050c35e86c10d521b2c05d87cd01de076435b81f5048a0304113412f809a04bc1f9427f809a168c6ee8f811b0904be02681fd03fe097408f895b03b209f413f804510ea0f341e38d69025e3c4a13fc04d0b4641347e08f811eb509f612e822084f320e414b91b0848b4bd41e89202844b00a49ad4221809a168c7438d371c1e1aac2a5854914c638e2106cd69046234da103c9d10401076602689d116e106861e6819d890249f2097c3c50e823d6a080c513034103f6156850a806b03f46ac80351b3e0a246d68dab0b4a067401a8d9f051203f40808dad0a9204bc6d1419d993634a2080cd2901fa356401a8d9f051236b46bc854b1b56169464d40fd806a17146cf4035806a00346d64035806a0e3407e403583f20e346b68dab1a52367c01a831c81fb356469486cf1b3d01f60ce8796804b04042cf80ab03d62d94206946f09560c5403e80fd004a081c0ec813a840f10c413f854483df29cc2348413082e29d400a8a7c83bf0994209841712f225ec00a897e83ab161c12241c5821e14920e1c56303de1582021c04308c106ee25584f8835b0bcc00684a2833b01041e6414b84c6052a0cbc1850bad063e0268d00830700345c740d78032035a0b5c04d096d0506240835c8243013485c411d801a442208bc00d145103ae26d81b481430c9c05040d580520e42002c005032d034e340843e81a3114c36940af8bea02ba02cc2d5035601541b191c1290a03ac07c84cb098e16dc02c80d101a60754776832481a301640ef80ea80b301541b18c95035603ac26391c1290a16dc26584af01f203d416a800d05e601642d1801518920f2c3fa825d13a213d427b853718064bd482d80d101aa132410383110aa503560e7905b18da1ea4999817f0a121f841af84391c3d034603d859718da023e30187a880b303ac26586a7035603ac2638055238252142db84cb06c6325407b80f901ea0f2c1e6839907ce0e6c08b81ad0762016462493a9041a0c1c31a407b86ce0054656407989ee300a009c0550235003600980790b0601ec00683b7091e0074231804d011e24842cf840d07d203542bb801921c2191c0688a6108850346009808f009a248403d8019001a0ee400e84c301aa43848d684750291023e009807900f615ec06a8583001a0edc24783b90d3e15fc00e84630032191c200931f080e3c7421884670a32023c32985c106ea03440ce81410022507a006c01300f2160c00c864700f6013493289210d3e0474006833b28f1047600c801300f2013403d92651242023c147869f1e3a32a42bd85830a320074321884906ea127c67e8281085205043db8483002601e4026892101aa160c00c818f2402274a06ac07b009a10d203cc07b009a10d406a40138032004c03d811d00f21e0411040798026060a021c417012d004e03c801d0086043c9a1807b024205ac32186490b0615ec00c8647002601340e189210af202ac2cf8225037613cc22b907d038a09e42218cac84f301340f041c5809a00640b881e11e7a40143cc41c384b201ec090801d02d6006432380431e3a0fc41f082e1021e004c0e18405019205043de41c38af601e42c186430c9213cc00c812100f600740b58043268642c2021c07b00f20074090816b062e160c00c8647002601343c081c306ea0b8413981150b6e255c07a80f70df615bc29c804303f209640818598838701ec03c81210b06006400e8781044a51bc323898522a212140b586430c9215ec02689210692167c42c84f308ae1bec3f980d9048e040c256416b809a0f140b5412180320482081c1030a160a347608ea3248e3502081c299054a40646c492471f0501e608180790039040e2c1857b003215e203cc487009a1102009c01303860714081807907ba0fc203cc01922fa01e410041038026040c0e183c7038b01344cb83e90a36199479841c38206004c026801d00f60f740e28ceb263e0f1424e41038032040c090c57b0b0615e4243801c8207004c0268997020615542ab8f308207013400980190b0a147410091b702060a72009c1c30026489c090421b9d8209e47544121898a04820e1c1c3098a01344cb913b11ca0fac00c91510306) (q (ReplayFast.packedGroup 6 0x260a019c21126c100b60018040802b0a4c01c400b872a380a001c2630005001e12887330592229a001c9d1008a001c1e680370016054400a847928ea0d4c3d389d1000601342d18157056600b402787e11c3207f42d0811a802b2744022800707960f3401b8015001604140a88003009a45f41038d07006600ec1b180f317ba03d403c403b8f4e0d4c0ab82b301ae013c10e8e188067011400a8007079645f412e8bd302a2341c00389d1008a0f3400a800b04ba00cc0798089022e1e9c2668122806727440038207001601641a9400793a200dc00185a3009614340168007184a0d1c3c34007800e000c025850d008a014401d8207002a013412e85a31c9e2f3c739805f12b6094473880331cb60fd427787bd095e37b415081391866252c3748047016e03843a4806e80bf013473989d10b4638c43d18b4a800f000c025850d13a20114028803b040e0054026825d0b4602cc0038bc52012252c77a805f12b61e8c936405f809a413c3e887a3045a094481484ef0f79012e4e8804500a200ec1038475002a013412e80030b46017c01480b300963d8c611850700c23c7c4ad82511ebe0e044af854900da2f0c27787bd1d2a2b8c00084e10d7a1b0405e87490d96435438e930d010e15b41ff90a680c3278c398404b809a09744e8805100be02cc014800b0006168c025818921f6514428386c11ece1b2c4ad8f2900d64af406a880702860d4a02fc003009a168c3f38e111c0a0dfc612852900962a3c3bf8ddf0e7e1acc1d48e0708aa256c6fd8a190b5a45042d78e0880a300ec1038045002a04aa01dc045090a274401b82d508ea011400a800b04ba000c2d1848100be0b9c01d850904d6014412f832d19ca1ca4392870d0e06018403487e1005600b415740698e521c3c55882bd27860afc0bb8a5705760e92030c74503ce172c97e859680bf2744022801500160414026825d0006168c2428481006e00ec284805f05aa044408982e70216014467f817f0ea6331c415820304da1a5c0e980ad0d0a151c6388369184a14a4393878715c61bfc97186c3016613c4016823480bf274402280150016017c1a9906100a1017e02a81b500a305d403d85c9092100ee022803b008a00541c4800b04c217241274037808a0054005804d006e00e42af85e70ba20cc402840378016011400a804d006e361c2f385510ba601462888460806f0114005834b00a2013412e895b05fe0fd40b18037266601ea01bc04d00a209744ad800b06960bfc02283f502c6058408292fb006e0e6400a810504ba4ccc0ba9315036e05ac68985a907150146005804986a61e9c01c403ba6ce06da01bc003009a168c01b80491ad600ec0288c1f1ae9014602283cd002a0672024c037008a0f1c00a80030b460124581831d100a354c291814c8093000c2d1803b1766333c39b8735211e172c7ab4037809a35740018dc106be34b2005c5a30016020200bc50916f2361c3d186052271002e0828121099612bc414936702a2164434e80e3009a097400181bd0692002c10380370236120493e83990b1e014400b81f11e46017c3ef804880bf2de44f2863080a307dc83191ce806f422c25380c3270d002e265815107a21a7400581112116246408392ed079603fc0c7400b8d3a038c4149367095e132c16a804903fa01340018509037a168c82d80ed03b6002c2cb84910bd2037c999816901660b0a005c829009a06f434e905b03fa038c9b384af09960b5402480ed03b6002c54c805103de00dc03d4051811e000a024ca9900a217442a88037a5b61cb43b887ae801707f416a8829009a06f425793670d3a038c0858481022608f407680510aa2173c1ce400393a2002c6b480031ec2012c01b8f650312383a01bc00b009a27447bc8f8f1e4e24447074003808a000c103825d002a14dc02d80f122fa4e1c240839b0232046a005c04d006e3a1c005827f1fa2145c61c400b809a00dc743800b079e000c103825d1bba01240348061020a017c0c492fb002a414407883c511be0952034c69d01c6012401b804d1bba000c12e82071d0e002c0a881051052017c0c483d1072e3c8c9bd839920a210c400b906301e101860248037009a3774001826304ba081c743800b02a2062482885372536017c00a839b07320f14078917d04aa02bc9af87a7042a056c133405f8006081c02680371bba3a1c005818920a214dc02483cf2896023454f9467030a02fc08a4049809a002c1e783f2806f168c0058549000600cc13387cb0a263954131805f1bea1e1437690d50ada18dc1a985130b46002c3e580031caa017c6fa87850de21b5401b8549009207440ec803304ce097452783cf02864bec3a892f71cf2237c723405f8b46002c2a4804903a2072402680030066099c0ec87cb04c6017c113825d149e144c1e780610c6e01542b683490f161e4c17a870b0de6031c88b8e790b4238d2030c35302c64bec3208e8280bf015458e40498b46000c00582a30f963952019c549045e1aac0e8829b0069002e026800b20a63e3c7e88e8700c201340598ddc8017168c0058f8f0066076402482750a961e4c64d86f3242e39b2024cf8f009100ce7c785a307ce076402f854b1f9a38e40198fb680bf09740e485a319360882024c8751f81002e00582311ce9002e2d18e7518fe326c37885470a961b347e38e3b00d2) (ReplayFast.packedGroup 6 0x23603b8007001a14c40934077802e00340028121049a01dc08785fb00ff00fc1f9407783fa1844003800d03f2041c0e681b903fa005c002807f04b611740b789d7007e064202dc08b00ed005e00380168017002c72c400783fa07e400380a9048e07e40fe800d000e010c83080bf1235001e12381210bda0bfc0f48377149e0e5c27784d1001a00141f98007011a0f143c74017801a07e44034007848e084452784ef024207a40a88377000e198a004c1b5008500160fc800d002e1d0c08382d51b0e18c440380e522a22dc409687a3000a09bc08f841500120342002c53700b60b541e2874f078200145ed81b303d20864530412d8a4e14a436086c50a761b2c39e87890dd632f41d1813904de3ca470883e7028a01da072c743002e27ac08340c984de2dc46c38cbd0e7a1b1440584f10f45005e02a8743025a003408382d5100e03941ba813501922dc40778027002e10040934135801a1d0c0968b71020e0fec20187a31b0e4c3c39f877f0ded03963a1800d100e0154072812d07c200343a18107024201546c3926503ae0f7c1ee8473004e00fc3bb826f023e0e4c39e87390e6a1bcc3ca908f001a09bc5b88807099a148431b86450c9618144a48427142e1eea096c12f025a0682093c80706e20ddc0838043024e033404d412d8e860fa41cd810702320b5404d8042824f041c16a880700860b1c04d410783fa2de2080c3dd025d03b67648ec11d4614b46a040e780a6039a06bcdef055206c2063cdbf03b22772054c80d0085024620b806a811313140068aad0b9901ce0d982f10229010e0398042810f1dbc3af91d10742102c20480910ce60702025c62b08ee0362021c097008604840f78073030a05848d69265284e012c1d080c7043e0362021c1270922096403980d7034e010c88081b3010e02248c880d88113079c27f876d0db61dac06b80ed0126041c0c9833f098202840548155020205b4044412780860a42052c1232371010e0398161014a050c0c980d70346010c1bb831704b203b41ad8093030a04b402580a9024e1a2436c86db0d7204043b1876d0686021c577813d071d04b60a1819301ae0c5c00683dd01b212fc2e68351010e474c20d9477018e10cc23b8a890876406c10881770ede0e849df40a580e6035c0218371020e3c7404383170682040430d80a502c20ddc12c80ed026a012c259812d238e0be438f87710e460e3c8c78185027b11d420d84592902031a09acce90ce203642e4860f092102960d3807301ad010e18b8043014902a60c9810718a2012a052c1ef247a1cb436e812100e605840c480d7235a3c1c0254043808607f418b81ef247a1cb43b88699035202a426b8161037602941a286408153010c0fe812100e606140b081bb284e0d1432f819c80870c5c0f7923d0e5a1dc4054849102f60d2c02184750025010e34c81a909ae010c0b08087014a12cc02540a98cbe04d424c4073830a010c54184908087105c2fc84890152072c03983b3030a0e640bd816109120624105876b0ec604f41e7840d081e06142cd8717001a010c090869f0306471c168847e83070c5c2da417b82c2061492b8123042d01ce0398417091217e40c183b280e7105c24480a9039612c423e8161030a062410581a30ede1dac3af87030ec604f41e7840d081e1624a3b84650bbe10743f6845f074205ec20481d500e6090a09ec127096205840c28d0d0926119420d83ab08d902a620b848902c200342fc83dd01520fbc26283b2815306140b083dd015217e41cd813d056e0eca0ecceab0a5a0762112c64f1a361bea111c069010602ea0ecc9dd0b4a25aa0e1c2ad1de1048e92b84cb024607fc0984123824208840ec800d03060e640a9807702c2056c22485cf1f96048c1e281c28443132c930912a83b304842cf81d9036e004c1e28182842b056c10a8122843307ac1de4217881a048210ac5cf02c1036e06d8098841b08ec090409981320202103c097082e10620fbc41707ad000e00194028087000c02141bb800606ea099c003026501c60018070804b000c012407d800601f2011c0030045064e001819283eb000c19441f1800617820f0c00303c1036600180d883db000c2ed41e9800607b200fc003003d025e001809683cf000c4fa41e580062afa0ecc0030fd5075e00185a683a7000c26941d1800616320e6c0030ae5071600189468373000c2ba41b78006159a0cec00317cd0666001854e831f000c2a04189800614fa0c2c003070505d60018ae082d7000c345416980060daa0b0c00309f1053e001814e82b7000c27141538006054a0abc003095505460018252829b000ca08412f800625f2095c0030935048e00184948243000c490411780061a9a083c00312cd041600184508203000c53640ff800625ca079c00315d503c60018ae881db000c51d40e980062b9a071c00305c9038600182d681af000c16640d5800625fa063c003154103060018b14817b000c52c40bb8006088a05bc003043102be00181e8815b000c559408f8006291a043c003155d01ee0018b6280f3000c4ac406f800625b2036c003134901ae00189b080d3000c4d7405f80062c5a028c00315d9013e0018a5a809b000c5b5404b80062a9a023c00313510116197809513fe0c8c19e89ef0aba28d2020ca35136609a201dc055038900de0e68a010106)))) (q (q (ReplayFast.packedGroup 6 0x105c16c83588127003425283c6811300342e28043036600141398781251e022408185b7018d021e028848503661a7c24092f3010e02460488273001102460218017000a2464084818b2332222c03540878366005c0488259010d02460708273251e00342e28cd70086048c080404780a21a7c2408017001a011c0d9848501b2010c880837104b2067c0e881f300d6171404382250c8a204a043c19712c101ae006809a808f011c062805108ea121488080d900860c5c25f80df010e01ac05e9185011d021e05d9185020901ae0d180830126055436c86db01421db4a0980f2808f0144240801701fe01b424280d900d205cc044804680a3120400b8475090a05ac043809100d602bc06c805101060c9c1be4091890212140438091082e09a4222836d064e04948c080428123005c0484087802e11d404380ad02d2105c2e48240815b15a420b823f05fa1724226408781b212f409880870b9202ea043c62b0eda1b6c0d1833f01063c1c0aa919502ea03c406e80e907ba09cc04380ac82631724034409181220b4a097c00d099a0efc4ad947c81ab172c021401784b2005c00680d5100e06bc02a816481ab005c0ff84fe802f0d0406a801701c3096451740d580860c5c00680d513e20a9402a863081ab00342e28cd700860dc40a1800501aa058c0708123231600d45ce850b0e820dbc71e4123801a0a941468de51d5e08ac7654101801a00148c580350a7a2e72070c0d502c60d04139928e81ab0dc4098405f83ca008c006805e818b0014928405f82460312020c0250082017a060c2ad03f5017e06c84750d2a45dc0908417063246b40ad404181c22a6401280370242008c23a9175097e017c24280c10082504a02fc47522ea1a548ae80418eda1bfc0208198806f036401b815b008304840028f350406275409d40378e021cac8d2841706190096090802308ea01040418485006e0c3406a815b05aa00944eb40378242008c0208083090a00dc24084750202017c206820b22ea0f3c3b58763235a0692080d17503c5038600681ff0222010c06f863101ce07ea02fd17503310106090802308ea0104132814f070e45542cf805e8083048423a804103be105c8aa814f235a053206ac083024242041aa815b235a09c202fc4af070a07c2020c41701b100de23a82230b7600dc20b9175048100de20b81dc805f092401e810f1f4100a611d800d000a099c01c8037005200bc48a8f98805f099c01c8037005e06b402085a5044501063028266806f08ec00680051cca386428385a5160100be11d800d000a1714024835312ea099c01b8e651c3200bc72c403780be0d4c4ba8267009217140218023047603542b4803705ba2a0c02040d5801a001424b405f86a625d413380490086008c02f810101c204bc04180d4825f08ec00680051cca38642b58b008203099c011823b000a0b74080405f80be0b74541804c820313643bf908326223864541822281b70a7c15281fa80c700347658e8d04623792011c259004e0f8c040800508220ed479a80ab00460ccc19a831b0452026421f82210426066a011c0050102036c1f180530bf2018c8598411076a3cd410187270f3a1bfc11c91ad00460f54312809881b7036c09981350466008e02985f900c61a4c3968771000a04e4011926102ae04ba011c00d00a617e403186930e5a1dc409c83f5153204f4040810102b2008a09ec08100a6105c3d781948273014c25784cb15321ebc2ec4135825e04cc06d80051e6a10348d68221004e0f543058228825b0034002855f20b624544a8857c824f3cf42d98f2e802f0dc400b410782be010a005c00d072a002c1198f5c81cf0484124885f0bc5034e8308042814f00340538e590462408a068c00d000a2dc4064815c80a707d4179805281470a8c051405383ea014c24c808d002d01ce15081fa801300243c0895680a707d400680d103fe014c03980d304b2157451740d383ea0344039800d03fe014c2e28cd719be179434d944f0c2211d40d6893f000a048442f82490b9a1ef40a4842f1d5627740648dbe80e7001403981211e6a04ba039c1ff00a600342e28cd719be177434d944f0c2211d40d6831705d651b449f8081000a1574947807301ba00f452682ab0296128407280d3082e17341ea82290f7e0e7a072cd331c3a10543368e4c80e709640ff80530b8a00342ae8cdf0bca1844002814b00e603d45858eab110627746df852d01a6165410284468137026c5bc40d183ea001440e40c9824208ec2958bbe811b07fc029407f8d8a1e2486f4053825e026406d808100a60484055859f0266105c83b833503522e041ea405380a601fc5d3811c80ff0bbc02a89d280a7014c03bc5c50239014e12c8099010200341a085c5004e0e9c21f817d095e0fe2013c4170101005e0028200800f036436f8356800b07e40218005000e003408382a50c610016003800d00ee0d9402981f9020e3f2c0028027007e09bc12c93eb16e203241c9860925361cf415886bb05bd0016029801700ee001c0028371083d014e00b807706ea0ddc1b88007000a014c03f808d0232150c29a89b8811b01fc0068007007a00fc2428483236e032203fc01700ee00340028371000e023403f800d023242fc1678487073207e42904053801e014c2fd408d802e01dc1ba81f9011a039c4dc800f0bf5) (ReplayFast.packedGroup 6 0x7241008005008600440178e970042112c51b4031946e016a00fc1e7003d002e00580a6803f07241008005003d00861548888803f025c01081f68023010c02b850b054e07247d9400f8062033403382c5005e00740fe806915ae46640b784f709f60bfc00f8f350232003c008806b02c6327c1f283f680d70dc4017804324fe315c89083c3079200ac419406985ce019a00fc01f00cf00c401783cd0062072410081c7005e046400780670f1e26e2033c031005e0724100800500ce01a40b78a6118de2812034c1c9039a0802033c031005e1842001c1b7000500c603483cd00d2019c018406980ca0dc40158875006301941b8804300d2072401881c303fa01ac090823b122901ae1568ea880d30ab46a34067800e21d2032c04300bf0a8c07e405d852e3fa202dc1c90571015e14d807280a3361c7e58b710c060342027c6030191013612c8000809706040c689652239010612c801680430004090400988b613f484088ae8003003400081b303ca0bb40a08a83220249d401d81f30042286c0048041005e09da020c00105da49d401d869f036607940a08a83220200340f980211436002494781f9008202540218781009a1d6408180df13ba3aac02589b4809b045407a8781012a010c00686790ce6316c26285b70b82040c72280df13ba3aac025cdbf0a5a086a004c009008600bc8cc80568083010c2e282012586015c01780088043010c01d82ed0366001c08d895d2332258404d400195060bb40008097000e1e3c0098141008201a4036802100dd01061768001012e001c020804d009e02ba020c2ed012e001c08d80dd0026050419f84c10082088c03d81550db61db40254041812e0bb4003878f0282010407180b7004311ec01082d90085013e04182868083020c0038286800301040008417262a22ba000c14105da003400280070ad2013c20b80211f3a3764000807f20b1013e20b82fa8083105c16d40178242005c0208206807b001407c818b0229005e01e8016808317e45418052802f02f420b8016807b005c01e8041082e013a020c0410085011e010802f0a15010600b804703ca0102023c01705da4bcc93a83171182461420b808e802f0b2c01e83fd1182010c23e801707da0b74023842306aa0e9c25880a50855011e23e9238802f106402182d109160c848c28017084500f601e80d50595010620b8078807b010c20b85cb017900ee139802f0f1d00e601780a8806f010c3a9816f01ad000e01580028067145c832402f80860154088810f005e00cc01e85c524024d0c07d896103f241fc275850509da457c0c6917f006e00e401d802304b227644f988f918ce0c7c4f34039815604848af847507f20fcc08e84af07ba49d489e831700e203942e78053019e120c1044037894a4e32019d235005e00140e9402f890a001c021818f0b9e04aa015c02302410096090802303a5006e1548c2e800f001c09080390056006c07d803d021e009401b8033005e17ec0c68c66806f00e400d80fb0056001c01b40258072006c07d802b000e009401bc31712de147c0a3403383fe04840148e4a8037001c01c802b03fe2a6424080430b8a00cc0208025006e006c441843300b50106021832d03bd006e0068005006a395470b801b0a1e395a015c007007207fc242805f00aa06ac27f90eb0081006e090823b01922454015801a808307fc00680430b8a335c0f081012406017201cc485000e048411d800d000a011c0288117008201540d5804306960bdc03382670ea6340c01c802b122a1eb4246404180a2001c0908047018a10f4020814e80a3001c0908047018a017c0218033029d011e0028201090a001c090810b0226011c1e980ab0429011e00380430066053c02181110242001479a80ab01ce178c184875280670ce40204007801a06cc0038033008e201c3ff837903ce0444124824b0616010a023c033220217142428017023a07b2019c007090a011c00b83710686010c019805105fe03ac2e2805d800a142c80c8453020501460068b7900ee07b2019c37706e2001c006803303b603ec5bc4033808e0d0c1bb8371090a120400b800522be01443de806b1512133402e40078366011c240801705aa49d40198377000e133409f806502121ef40428a89047a09244989078810b01940198377001a00140ed80fb017e361c0ae826f023e14f2032c017008e0b5493a8007099a06cc1398781022a03dc02d8b7d010a019427b808880b7010c16a8005036a0a942e2828d01d9001e02382d524ea00cc0218377090a120400b805b04e6001c152828d1d923b1c00d8876800f010c16a81db0dea021c2e28d0f01b20284003405b808e00cc1bb82d524ea120400b800d0116076c07d89cb00b5022e02382d500660ddc2428481000a457c02887bd00ba01ae0bc886922fd0176021800d0c2a01aa028c0430e320c140354033808e0b540d9800d000a0dec02880330212022c90380d315fe1a5c01e818d026e01741e283f8811700cc00b804724ea1204407808b000a06cc1bd8669237e1eac43e80428067011c240880f03660dec3339151062600341fc83c500660fd2028c04705aa49d4240801700a102261ee9386810f003431882a516f1014612c812e808f014424281b30d3e120417692f301221204028804705da021c0d980170b8a022404989608143)) (q (ReplayFast.packedGroup 5 0x182004c2ed004a0bb40ff8009005e416c003801100120f1401b926503cd00460fe80108013016417680088023047c0088014801300640038475090a0b9c04b8095082e002200cc2ed079a006401f811903fe006c00c804300060acc086802d003a25940c6913f0171007600182b30a0226044a980b319a5006e00c801b017e0f3200dc3cd003200fc08680ef099e032c8b48249024100661e681e7000607fc613868320ba07f4021823b00320acc3a98e99065e006c3d3816f025a20d4890936500890066001905b04760d4c1a4863705ea007458e8018803b000c88e8c671e6a05bc0e7815a803331b43d49333122a3a243dc8f088023047c00880190006383c6b487411e2500560018e111ad6005478a40198b4a02d200ac7411eb900460018d5d1e1a3d6c0c38e02801704ec00b40038086002c01081c90016080400882590086007c001801d0055000e021802f0f6200640028003000225044a68014803f007c021402b800607240b880a30d9e049a010c0030546266a008c00b0022010c00181c920c100460e4800b0006004401781210276096a00fc1c90006059c0b8835f0145006614582950a1500560018ec305423f5a008c00b00c9003e003802a801707f400c804300060724154800b06e200543e183bb001e0aa4001823100b9003e28b821c8017010c00c800b001e00bc00883cd0055004600581fd0a2e010c001809f10ea08741b9400f80060ab40e4817f288e0a5c3678de48017010c15480190a2e07f400181c90016003c017827b002a1f0c0278bae801f07f40058121005e00fc001810d00aa0d4c1a4886f009650da005c04300060ab40e4933318da0a5c75180630b85000e00581c90006007c00180430016006405f81c9001d000e001825903920dd41bb81c500760c02001c003001602fc02182a90181003e154830f04ce0d7c68140038022006400581fd0242000c01f80cd018601d43a6866b00aa1be2001c01103fa048411d800305ce072482d80190a2e010c0b7803100a200cc3749099001e0ab46fa8f05041e3ae2007c1c920b6006428b805100661bac84786e92106426400c804303920ab4010800f041e4c4c852400380220b9c0088031036e000c01bc00702a5000e008800300630bfc3464021855a3ab42168efe801f3a8475b85c3001d007e05f80a88023010c00580bf00bd003e69f81bf1b01002e00f823b001e00440fe80210032072400586b70abe3ce44a84021804205bc00780310086072401b802f055204a2018c0210086004400c81fd003e0964007803123322b5c02a84fb0b7a48c411b830904ae06f451b87a7013900861738011801e) (q (ReplayFast.packedGroup 4 0x7401e83d9087e0814009928f0031002e04c800b000200342b4800e8027000443880428023000c0008053000e010c16c81b324ea00f41ec400f811a006a005c0030002014c003804305b200ec1ec4007804e001602680028003000c0208097000207da001c00d0012003c1068043004a001c88c80130236000c0fc85c51506001441a8d070f5644fc05c8011003e2782002c0430b8a0cac02482670022008400a802300fe12e2001c00900264464003820d008608040058005039a01f44f08003065644bc05c400f801a00ac00380390b8a12040078043005e00a2015c00f03a500a606d818f2092041a011d023069a3962010cf991f2202c470c40178046005a000c23b0001007e0148016803b08ec0f9400380063cea00dc0031e8900660018f18802b397c80e80b12071004672582671ffa02c47f940078012005400881f90032001c01785c5003604844108781050a1f7c0d5915f237e2c748fc401b805e010c23a8047000e12043c0818f01be0254052883d27cd0066389801180120484100800503d6025c0088043003212144f0401980060024521401180120804002812103d618443ef813b002100565418015000e139a00ac71300860024100865f0006048400281eb012e00244f08a428023000c01a8f431e8a3c646ff86e10a0e) (ReplayFast.packedGroup 0 0x68009000a0204001800100a617e400b8007001600440d9846f24ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31961 : (runProg 6 (evenMask 217) (s31961,get4 s31961 0) p31961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h48 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4262 u86 86),Z7647,(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5372 u86 86),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2015,Z6150,Z2015,Z2015⟩,⟨(R u58 Z3084 58),(R Z6906 u70 70),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨Z255,(R Z4666 u106 106),Z255,Z255⟩,⟨(R Z1282 u90 90),(R Z5541 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2277 76),Z6336,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3261 127),(R Z7029 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4856,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,Z5729,Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z6656,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3531,(R Z7167 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2793 102),(R Z6787 u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3794,Z7305,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4326,(R Z7694 u116 116),(R u65 Z30 65)⟩,⟨Z1081,(R (R Z5401 u86 86) u106 106),Z1081,Z1081⟩,⟨Z2096,Z6196,Z2096,Z2096⟩,⟨(R u63 Z3140 63),(R Z6927 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4767,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1302,(R Z5574 u90 90),Z1302,Z1302⟩,⟨Z2330,Z6444,Z2330,Z2330⟩,⟨(R u127 Z3295 127),Z7053,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z618,(R Z4883 u106 106),Z618,Z618⟩,⟨Z1505,(R Z5765 u36 36),Z1505,Z1505⟩,⟨(R (R Z2593 u116 116) u122 122),(R (R Z6713 u68 68) u70 70),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3596,Z7196,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z761 15),(R Z5176 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R Z6012 u68 68),Z1765,Z1765⟩,⟨Z2855,(R Z6820 u68 68),Z2855,Z2855⟩,⟨Z3849,Z7411,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4419 u90 90),Z7754,(R u65 Z71 65)⟩,⟨(R Z1151 u24 24),Z5431,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,Z6242,Z2143,Z2143⟩,⟨Z3211,(R Z6961 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),(R Z4806 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R (R Z5610 u36 36) u106 106),Z1364,Z1364⟩,⟨(R u48 Z2364 48),(R Z6522 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3353,Z7097,Z3353,Z3353⟩⟩,⟨⟨Z669,(R Z5075 u86 86),Z669,Z669⟩,⟨Z1529,(R Z5818 u106 106),Z1529,Z1529⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6735 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3644,Z7234,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5328 u86 86) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R Z6050 u70 70),Z1815,Z1815⟩,⟨(R Z2961 u122 122),(R Z6846 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3903,(R Z7450 u116 116),Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4534,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5511 u36 36) u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2214 u47 47),(R Z6282 u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3238 63),(R Z6988 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4828 u36 36),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 Z1425 84),Z5684,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2517 49),Z6572,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩,⟨⟨Z713,(R (R Z5105 u36 36) u90 90),Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5852 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6756 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,(R Z7262 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z935,(R Z5350 u86 86),Z935,Z935⟩,⟨(R u102 Z1901 102),(R (R Z6090 u70 70) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3025 63),(R Z6885 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4038,Z7578,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4270 u86 86),Z7658,(R u1 Z9 1)⟩,⟨Z1033,(R (R Z5377 u36 36) u86 86),Z1033,Z1033⟩,⟨(R Z2024 u104 104),(R Z6160 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3091,(R Z6911 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R Z270 u38 38),Z4726,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1287,(R (R Z5549 u36 36) u90 90),Z1287,Z1287⟩,⟨Z2295,Z6344,Z2295,Z2295⟩,⟨(R u63 Z3266 63),Z7037,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4861 u36 36) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,(R Z5735 u106 106),Z1490,Z1490⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6668,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3542,Z7175,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),(R Z5152 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5982 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6806 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3800,Z7330,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4358,Z7703,(R u1 Z36 1)⟩,⟨Z1085,(R Z5407 u86 86),Z1085,Z1085⟩,⟨Z2121,Z6202,Z2121,Z2121⟩,⟨(R u127 Z3154 127),(R Z6933 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4788 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u58 Z1306 58),(R Z5579 u90 90),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R Z4888 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1509,(R (R Z5769 u36 36) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R (R Z6719 u68 68) u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,Z7200,Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5184,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1789 u36 36),(R (R Z6018 u68 68) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u88 Z2900 88),(R Z6825 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3866,Z7429,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4466,Z7759,(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R (R Z5466 u36 36) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u58 Z2148 58),Z6252,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3218,(R Z6969 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z434 65),(R Z4813 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5631,Z1387,Z1387⟩,⟨Z2384,Z6534,Z2384,Z2384⟩,⟨Z3373,(R Z7104 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z688,(R Z5080 u86 86),Z688,Z688⟩,⟨(R (R Z1547 u86 86) u90 90),Z5825,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2706 49),(R Z6739 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,Z7239,Z3661,Z3661⟩⟩,⟨⟨Z864,(R (R (R Z5333 u86 86) u90 90) u106 106),Z864,Z864⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6060 u70 70),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u58 Z2977 58),(R (R Z6853 u68 68) u116 116),(R u58 Z2977 58),(R u58 Z2977 58)⟩,⟨Z3955,Z7479,Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z194,(R Z4558 u36 36),Z194,Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5521 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2235,Z6304,Z2235,Z2235⟩,⟨(R u127 Z3249 127),(R Z6996 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4836,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u84 Z1429 84),Z5699,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),(R Z6590 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7126,Z3488,Z3488⟩⟩,⟨⟨Z720,(R Z5113 u90 90),Z720,Z720⟩,⟨(R Z1628 u24 24),Z5868,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2768,(R (R Z6761 u68 68) u116 116),Z2768,Z2768⟩,⟨Z3756,Z7278,Z3756,Z3756⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5356 u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1956 102),Z6104,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3050 127),(R Z6890 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4126 u86 86),Z7586,(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4294 u86 86),Z7678,(R u65 Z20 65)⟩,⟨Z1048,(R (R Z5390 u86 86) u106 106),Z1048,Z1048⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6174,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6915 u70 70),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z300,(R Z4754 u90 90),Z300,Z300⟩,⟨Z1294,(R Z5563 u90 90),Z1294,Z1294⟩,⟨(R Z2316 u47 47),Z6412,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7042,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4866 u36 36),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1496,Z5741,Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R Z6680 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,Z7183,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z750 79),(R Z5165 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5992 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R Z6810 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3816,Z7343,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u90 90),Z7718,(R u1 Z40 1)⟩,⟨Z1095,(R Z5415 u86 86),Z1095,Z1095⟩,⟨(R Z2131 u106 106),Z6216,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3165 127),(R Z6937 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4794 u86 86),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1341,(R Z5586 u90 90),Z1341,Z1341⟩,⟨(R u48 Z2349 48),Z6488,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),Z4893,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R Z5776 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R (R Z6723 u68 68) u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,Z7218,Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5191,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1799,(R Z6030 u70 70),Z1799,Z1799⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6830 u68 68),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,⟨Z3875,Z7435,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4486 u106 106),(R Z7794 u116 116),(R u1 Z104 1)⟩,⟨Z1167,(R Z5491 u106 106),Z1167,Z1167⟩,⟨(R u58 Z2155 58),Z6260,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3225 u122 122),(R Z6977 u70 70),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4818 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5650,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6546,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7109,Z3412,Z3412⟩⟩,⟨⟨Z694,(R Z5085 u86 86),Z694,Z694⟩,⟨(R (R Z1551 u86 86) u90 90),Z5836,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2719 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,(R Z7245 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5338 u86 86) u90 90),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1885,(R Z6066 u70 70),Z1885,Z1885⟩,⟨(R u58 Z2983 58),(R Z6870 u68 68),(R u58 Z2983 58),(R u58 Z2983 58)⟩,⟨Z3998,(R Z7486 u116 116),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4580 u36 36),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1241,(R Z5531 u90 90),Z1241,Z1241⟩,⟨Z2240,Z6312,Z2240,Z2240⟩,⟨(R u127 Z3253 127),(R Z7001 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4846,Z512,Z512⟩,⟨(R u76 Z1439 76),(R Z5709 u36 36),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R Z7134 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R Z5128 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1643 88),Z5918,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2777 u38 38),(R Z6773 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3762,Z7283,Z3762,Z3762⟩⟩,⟨⟨(R u84 Z951 84),(R Z5362 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z6120,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u127 Z3061 127),(R Z6896 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4146,(R Z7630 u116 116),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4310 u86 86),(R Z7685 u116 116),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R Z5396 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6188,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3127 63),(R Z6921 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4761 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u58 Z1298 58),(R (R Z5567 u90 90) u106 106),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7048,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4878,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1501,Z5752,Z1501,Z1501⟩,⟨(R u49 Z2551 49),(R Z6692 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,Z7190,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),Z5170,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1750 102),(R Z6000 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u127 Z2847 127),(R (R Z6815 u68 68) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3842,Z7351,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4410 u90 90),Z7725,(R u1 Z44 1)⟩,⟨(R Z1100 u24 24),(R (R Z5424 u90 90) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u58 Z2139 58),(R Z6224 u116 116),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z3194 58),(R (R Z6943 u70 70) u116 116),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4799 u90 90),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1356,(R Z5601 u106 106),Z1356,Z1356⟩,⟨Z2355,Z6512,Z2355,Z2355⟩,⟨Z3327,(R Z7079 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,(R Z5786 u36 36),Z1517,Z1517⟩,⟨(R Z2645 u116 116),(R (R Z6729 u68 68) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3637,Z7225,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z6038 u70 70),Z1809,Z1809⟩,⟨(R u113 Z2953 113),(R Z6835 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3881,Z7440,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4510,(R Z7846 u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5506,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2193,Z6274,Z2193,Z2193⟩,⟨(R Z3229 u122 122),(R Z6982 u70 70),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4823 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,Z5658,Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z6558 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z7115 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z703,Z5099,Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5845 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6752 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3706,Z7253,Z3706,Z3706⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5342 u36 36) u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1896 u38 38),(R Z6080 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u58 Z2989 58),(R Z6876 u68 68),(R u58 Z2989 58),(R u58 Z2989 58)⟩,⟨(R Z4012 u36 36),Z7573,(R Z4012 u36 36),(R Z4012 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4646,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R Z5536 u90 90),Z1259,Z1259⟩,⟨Z2245,Z6328,Z2245,Z2245⟩,⟨(R u127 Z3257 127),(R (R Z7024 u70 70) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4851,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5714 u36 36),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z6618 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7159,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),(R Z5138 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),(R Z5960 u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u102 Z2782 102),(R Z6781 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3767,(R Z7290 u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5367 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z6136,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨Z3071,(R Z6901 u70 70),Z3071,Z3071⟩,⟨Z4186,Z7639,Z4186,Z4186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4263 u86 86),Z7648,(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5374 u36 36) u86 86),Z1023,Z1023⟩,⟨Z2016,Z6152,Z2016,Z2016⟩,⟨(R u58 Z3085 58),(R Z6907 u70 70),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z261,(R Z4670 u106 106),Z261,Z261⟩,⟨(R Z1283 u90 90),(R (R Z5543 u36 36) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u76 Z2278 76),(R Z6338 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3263 127),(R (R Z7031 u70 70) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4857,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,Z5730,Z1480,Z1480⟩,⟨(R u113 Z2540 113),Z6660,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7168,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),Z5147,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5970 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2796 102),(R Z6789 u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3795,Z7320,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4338,Z7695,(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5402 u86 86) u106 106),Z1082,Z1082⟩,⟨Z2102,Z6197,Z2102,Z2102⟩,⟨(R u127 Z3151 127),(R Z6928 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4784 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u58 Z1303 58),(R Z5575 u90 90),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2339,Z6452,Z2339,Z2339⟩,⟨(R u127 Z3297 127),Z7055,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4884 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1506,(R Z5766 u36 36),Z1506,Z1506⟩,⟨Z2594,(R (R Z6714 u68 68) u70 70),Z2594,Z2594⟩,⟨Z3613,Z7197,Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5177 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1785,(R Z6013 u68 68),Z1785,Z1785⟩,⟨Z2859,(R Z6821 u68 68),Z2859,Z2859⟩,⟨Z3854,Z7412,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4422,Z7755,(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1153 u24 24),Z5432,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u58 Z2144 58),Z6244,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3212,(R Z6966 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u1 Z415 1),Z4808,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z5614 u36 36),Z1370,Z1370⟩,⟨Z2367,(R Z6524 u116 116),Z2367,Z2367⟩,⟨Z3357,Z7098,Z3357,Z3357⟩⟩,⟨⟨Z671,(R Z5076 u86 86),Z671,Z671⟩,⟨Z1530,(R Z5820 u106 106),Z1530,Z1530⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6736 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3645,(R Z7235 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5329 u86 86) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z6052 u70 70),Z1817,Z1817⟩,⟨(R u58 Z2966 58),(R Z6848 u68 68),(R u58 Z2966 58),(R u58 Z2966 58)⟩,⟨(R Z3911 u86 86),Z7451,(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4542,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5514 u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2217,(R Z6284 u116 116),Z2217,Z2217⟩,⟨(R u63 Z3241 63),(R (R Z6989 u70 70) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4831 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1426 76),Z5685,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2518 49),Z6580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,Z7123,Z3462,Z3462⟩⟩,⟨⟨Z716,(R Z5107 u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5860,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6758 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,Z7263,Z3733,Z3733⟩⟩,⟨⟨Z936,(R Z5351 u86 86),Z936,Z936⟩,⟨(R u102 Z1906 102),(R (R Z6092 u70 70) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3037 63),(R Z6886 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4042,Z7583,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4282 u86 86),Z7662,(R u1 Z12 1)⟩,⟨Z1038,(R (R Z5379 u36 36) u86 86),Z1038,Z1038⟩,⟨(R Z2025 u104 104),Z6164,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3096,(R Z6912 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R Z271 u38 38),Z4730,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1290,(R (R Z5550 u36 36) u90 90),Z1290,Z1290⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7038,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4862 u36 36),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1492,(R Z5736 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z6674,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z7177,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R Z5154 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5984 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2821 63),(R Z6807 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3810,Z7332,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4362,Z7708,(R u1 Z37 1)⟩,⟨Z1086,(R Z5409 u86 86),Z1086,Z1086⟩,⟨Z2125,Z6204,Z2125,Z2125⟩,⟨(R u127 Z3162 127),(R Z6934 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4789 u36 36) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u58 Z1307 58),(R Z5580 u90 90),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2345,Z6464,Z2345,Z2345⟩,⟨Z3318,Z7062,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z632 15),Z4889,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,(R (R Z5771 u36 36) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R (R Z6720 u68 68) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,Z7215,Z3617,Z3617⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5185,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1796,(R (R Z6020 u68 68) u116 116),Z1796,Z1796⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6826 u68 68) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3868,(R Z7431 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4470,Z7761,(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R Z5470 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u58 Z2150 58),Z6254,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3219,(R Z6971 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z437 65),(R Z4814 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z5635 u106 106),Z1388,Z1388⟩,⟨(R u102 Z2394 102),Z6536,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3375,Z7105,Z3375,Z3375⟩⟩,⟨⟨Z689,(R (R Z5081 u86 86) u106 106),Z689,Z689⟩,⟨(R (R Z1548 u86 86) u90 90),Z5826,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),(R Z6740 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,Z7240,Z3663,Z3663⟩⟩,⟨⟨Z881,(R (R Z5334 u86 86) u90 90),Z881,Z881⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6062 u70 70),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u58 Z2978 58),(R Z6857 u68 68),(R u58 Z2978 58),(R u58 Z2978 58)⟩,⟨Z3978,Z7481,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4560 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5525 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2236,Z6306,Z2236,Z2236⟩,⟨(R u127 Z3250 127),(R Z6997 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4839 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),Z5705,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2525 113),(R Z6592 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩,⟨⟨(R Z721 u70 70),(R Z5114 u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1629,Z5872,Z1629,Z1629⟩,⟨Z2771,(R Z6762 u68 68),Z2771,Z2771⟩,⟨Z3758,Z7279,Z3758,Z3758⟩⟩,⟨⟨(R u84 Z948 84),(R Z5358 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1958 102),Z6106,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3051 127),(R Z6891 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4130,Z7610,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4302 u86 86),(R Z7679 u116 116),(R u65 Z21 65)⟩,⟨Z1063,(R Z5392 u86 86),Z1063,Z1063⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6176,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z3122 u116 116),(R Z6917 u70 70),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4757,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u58 Z1295 58),(R Z5564 u90 90),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R Z2317 u47 47),Z6416,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3271 63),Z7043,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4867 u36 36),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1497,Z5744,Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z6682,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3579,(R Z7185 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z751 79),Z5166,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5994 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R Z6812 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3817,Z7347,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4378 u90 90),Z7719,(R u1 Z41 1)⟩,⟨Z1096,(R Z5416 u86 86),Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z6218,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6940 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4796 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1343,Z5595,Z1343,Z1343⟩,⟨(R u48 Z2351 48),Z6494,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,Z7071,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z647 79),Z4895,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R Z5777 u36 36),Z1514,Z1514⟩,⟨(R u113 Z2634 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,Z7222,Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5192,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1800,(R Z6032 u70 70),Z1800,Z1800⟩,⟨(R u49 Z2929 49),(R Z6831 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3878,Z7436,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4494,(R Z7815 u116 116),(R u65 Z126 65)⟩,⟨Z1168,(R Z5492 u106 106),Z1168,Z1168⟩,⟨(R u58 Z2156 58),Z6264,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R Z3226 u122 122),(R Z6978 u70 70),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4819 u90 90) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5652,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6548,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,Z7112,Z3417,Z3417⟩⟩,⟨⟨Z695,(R Z5086 u86 86),Z695,Z695⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5840 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2727 113),(R Z6748 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,Z7246,Z3690,Z3690⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5339 u86 86) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1886,(R Z6068 u70 70),Z1886,Z1886⟩,⟨(R u58 Z2984 58),(R (R Z6871 u68 68) u116 116),(R u58 Z2984 58),(R u58 Z2984 58)⟩,⟨Z4002,Z7567,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4622 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,(R (R Z5532 u36 36) u90 90),Z1247,Z1247⟩,⟨Z2241,Z6314,Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R Z7007 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4847,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5710 u36 36) u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u113 Z2529 113),Z6610,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7135,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),Z5135,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1645,(R (R Z5954 u68 68) u70 70),Z1645,Z1645⟩,⟨(R Z2778 u38 38),(R Z6775 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3763,(R Z7284 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5363 u36 36) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z6124,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u127 Z3062 127),(R Z6897 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4158,Z7633,Z4158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4314 u90 90),Z7691,(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),(R (R Z5397 u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨(R u63 Z3128 63),(R Z6922 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4763,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1299,(R (R Z5569 u90 90) u106 106),Z1299,Z1299⟩,⟨Z2327,Z6436,Z2327,Z2327⟩,⟨(R u127 Z3291 127),Z7049,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4880,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1502,(R (R Z5761 u36 36) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2573 113),Z6696,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3593,Z7191,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z755 79),(R Z5172 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1751 102),(R Z6006 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u127 Z2849 127),(R Z6816 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3843,Z7356,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4414 u90 90),(R Z7727 u116 116),(R u1 Z45 1)⟩,⟨Z1129,(R Z5428 u90 90),Z1129,Z1129⟩,⟨Z2140,Z6226,Z2140,Z2140⟩,⟨(R u58 Z3195 58),(R Z6944 u70 70),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z406,Z4801,Z406,Z406⟩,⟨Z1361,Z5605,Z1361,Z1361⟩,⟨Z2358,Z6514,Z2358,Z2358⟩,⟨Z3328,Z7080,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1518,(R Z5787 u36 36),Z1518,Z1518⟩,⟨Z2652,(R Z6731 u68 68),Z2652,Z2652⟩,⟨Z3639,Z7227,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5317 u36 36) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z6040 u70 70),Z1812,Z1812⟩,⟨(R u113 Z2955 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3882,(R Z7441 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4514 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5507,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2210 u47 47),Z6276,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3232 63),(R Z6983 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,(R Z4824 u90 90),Z455,Z455⟩,⟨Z1401,Z5662,Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z6560 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,Z7116,Z3452,Z3452⟩⟩,⟨⟨Z704,(R Z5102 u90 90),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5846 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6753 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R Z7254 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5344 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1897,(R Z6082 u70 70),Z1897,Z1897⟩,⟨(R u58 Z2990 58),(R (R Z6878 u68 68) u116 116),(R u58 Z2990 58),(R u58 Z2990 58)⟩,⟨Z4018,Z7574,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4654 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R Z5537 u90 90),Z1260,Z1260⟩,⟨(R u48 Z2248 48),Z6330,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3258 127),(R Z7025 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4852 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z5715 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6620 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z7160 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),Z5140,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,(R Z5962 u68 68),Z1655,Z1655⟩,⟨(R u102 Z2787 102),(R Z6782 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3773,Z7295,Z3773,Z3773⟩⟩,⟨⟨(R u84 Z998 84),(R Z5368 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z6140,Z1977,Z1977⟩,⟨(R u58 Z3073 58),(R Z6902 u70 70),(R u58 Z3073 58),(R u58 Z3073 58)⟩,⟨(R Z4254 u86 86),(R Z7640 u116 116),(R Z4254 u86 86),(R Z4254 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u86 86),Z7650,(R u1 Z7 1)⟩,⟨Z1025,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1025,Z1025⟩,⟨Z2019,Z6156,Z2019,Z2019⟩,⟨(R u58 Z3086 58),(R Z6908 u70 70),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z264,Z4706,Z264,Z264⟩,⟨(R Z1285 u90 90),(R (R (R Z5544 u36 36) u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u76 Z2288 76),(R Z6340 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3264,(R Z7032 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),Z4858,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z5731,Z1481,Z1481⟩,⟨Z2541,(R Z6662 u116 116),Z2541,Z2541⟩,⟨Z3538,(R Z7170 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),(R Z5149 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5972 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2801 u86 86),(R (R Z6790 u68 68) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3797,Z7321,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4342 u106 106),Z7701,(R u65 Z34 65)⟩,⟨Z1083,(R Z5405 u86 86),Z1083,Z1083⟩,⟨Z2107,Z6198,Z2107,Z2107⟩,⟨(R u127 Z3152 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4785 u86 86) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u58 Z1304 58),(R Z5576 u90 90),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2342,Z6454,Z2342,Z2342⟩,⟨(R u127 Z3299 127),Z7056,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4886 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R Z5767 u36 36),Z1507,Z1507⟩,⟨(R u49 Z2595 49),(R (R Z6716 u68 68) u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3614,Z7198,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z766 15),Z5180,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),(R Z6014 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u40 Z2871 40),(R Z6823 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3861,Z7423,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4426,(R Z7756 u116 116),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),Z5442,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,Z6248,Z2145,Z2145⟩,⟨Z3213,(R Z6967 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z423 1),Z4811,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z5615 u36 36),Z1371,Z1371⟩,⟨(R u102 Z2382 102),Z6526,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3359,Z7102,Z3359,Z3359⟩⟩,⟨⟨Z676,(R Z5077 u86 86),Z676,Z676⟩,⟨Z1536,(R Z5821 u106 106),Z1536,Z1536⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6737 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3649,Z7236,Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1846,(R Z6056 u70 70),Z1846,Z1846⟩,⟨(R u58 Z2968 58),(R Z6850 u68 68),(R u58 Z2968 58),(R u58 Z2968 58)⟩,⟨Z3927,Z7459,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4546,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5518 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6990 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4833,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1427,(R Z5690 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2519 49),Z6584,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3463,Z7124,Z3463,Z3463⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z5108 u90 90) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1606,Z5866,Z1606,Z1606⟩,⟨Z2750,(R Z6759 u68 68),Z2750,Z2750⟩,⟨Z3735,(R Z7269 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z937,(R Z5352 u86 86),Z937,Z937⟩,⟨Z1923,(R Z6094 u70 70),Z1923,Z1923⟩,⟨(R u127 Z3045 127),(R Z6888 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4044,Z7584,Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4286 u86 86) u106 106),Z7673,(R u1 Z18 1)⟩,⟨Z1039,(R (R Z5380 u36 36) u86 86),Z1039,Z1039⟩,⟨(R Z2027 u104 104),Z6170,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6913 u70 70),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4752 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u58 Z1292 58),(R (R Z5559 u90 90) u106 106),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2303,Z6404,Z2303,Z2303⟩,⟨(R u63 Z3268 63),Z7040,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4863 u36 36),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1494,(R Z5737 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2545 49),Z6676,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3566,Z7178,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),(R Z5155 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5986 u68 68),Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z6808 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3811,Z7338,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4366,(R Z7709 u116 116),(R u1 Z38 1)⟩,⟨Z1093,(R Z5410 u86 86),Z1093,Z1093⟩,⟨Z2128,Z6212,Z2128,Z2128⟩,⟨(R u127 Z3163 127),(R Z6935 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R Z4791 u86 86),Z349,Z349⟩,⟨(R u58 Z1308 58),(R Z5584 u90 90),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),Z4891,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1511,(R (R Z5772 u36 36) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2610 49),(R (R Z6721 u68 68) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,Z7216,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z786 79),Z5186,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1797,(R Z6022 u68 68),Z1797,Z1797⟩,⟨Z2912,(R Z6827 u68 68),Z2912,Z2912⟩,⟨Z3873,Z7432,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4474 u36 36),(R Z7766 u116 116),(R u1 Z101 1)⟩,⟨(R u88 Z1161 88),(R Z5481 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u58 Z2152 58),Z6256,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3223,(R Z6972 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z440 65),(R Z4815 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5636 u106 106),Z1389,Z1389⟩,⟨(R (R Z2397 u106 106) u112 112),Z6538,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3378,Z7107,Z3378,Z3378⟩⟩,⟨⟨Z690,(R Z5082 u86 86),Z690,Z690⟩,⟨(R Z1549 u90 90),Z5829,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2712 49),(R Z6742 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3665,Z7243,Z3665,Z3665⟩⟩,⟨⟨Z882,(R (R Z5335 u86 86) u90 90),Z882,Z882⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6064 u70 70),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u58 Z2980 58),(R Z6859 u68 68),(R u58 Z2980 58),(R u58 Z2980 58)⟩,⟨(R Z3986 u86 86),(R Z7483 u116 116),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4562 u36 36) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z5529 u90 90),Z1236,Z1236⟩,⟨Z2237,Z6308,Z2237,Z2237⟩,⟨(R u127 Z3251 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4842 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5706,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u113 Z2526 113),Z6594,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,Z7132,Z3491,Z3491⟩⟩,⟨⟨(R Z722 u70 70),Z5124,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1630 u24 24),Z5882,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2774 u38 38),(R Z6767 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3759,(R Z7280 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u84 Z949 84),(R Z5360 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1967 102),Z6108,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3056 127),(R Z6892 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4134 u90 90),Z7623,(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u86 86),Z7680,(R u65 Z22 65)⟩,⟨Z1069,(R Z5394 u86 86),Z1069,Z1069⟩,⟨(R u40 Z2040 40),Z6182,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6919 u70 70),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4758 u36 36),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1296,(R Z5565 u90 90),Z1296,Z1296⟩,⟨(R Z2318 u47 47),Z6420,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7044,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4876 u106 106),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1499,Z5750,Z1499,Z1499⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6684,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3587,Z7186,Z3587,Z3587⟩⟩,⟨⟨(R u79 Z752 79),Z5167,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),(R Z5996 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6813 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3823,Z7349,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4390 u90 90),Z7723,(R u1 Z42 1)⟩,⟨(R Z1097 u24 24),(R Z5417 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2134 u106 106),Z6220,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3175,(R Z6941 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u40 Z368 40),(R Z4797 u86 86),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1344,Z5596,Z1344,Z1344⟩,⟨(R u48 Z2352 48),Z6496,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,Z7072,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z4896,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R Z5780 u36 36),Z1515,Z1515⟩,⟨(R u113 Z2635 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3633,Z7223,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5313 u86 86) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1801,(R Z6034 u70 70),Z1801,Z1801⟩,⟨(R u49 Z2932 49),(R Z6833 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3879,Z7438,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4502,Z7833,(R u65 Z127 65)⟩,⟨Z1171,(R Z5493 u106 106),Z1171,Z1171⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨Z3227,(R (R Z6979 u70 70) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z449 65),(R Z4820 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z5653 u36 36),Z1394,Z1394⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6552,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3418,Z7113,Z3418,Z3418⟩⟩,⟨⟨Z696,(R Z5087 u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6749 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,Z7251,Z3697,Z3697⟩⟩,⟨⟨(R Z888 u20 20),(R Z5340 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1893 u38 38),(R Z6070 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u58 Z2986 58),(R Z6874 u68 68),(R u58 Z2986 58),(R u58 Z2986 58)⟩,⟨Z4006,Z7568,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1248,(R Z5534 u90 90),Z1248,Z1248⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨(R u127 Z3255 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4848,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5711 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6612,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7143,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z5136,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1646 88),(R (R Z5956 u68 68) u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2779 u38 38),(R Z6777 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3764,Z7285,Z3764,Z3764⟩⟩,⟨⟨Z963,(R Z5365 u86 86),Z963,Z963⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z6130,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z3063 127),(R (R Z6898 u70 70) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4170,Z7635,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4318,Z7692,(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R (R Z5398 u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6192,Z2084,Z2084⟩,⟨(R u63 Z3137 63),(R Z6923 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,(R (R Z5570 u90 90) u106 106),Z1300,Z1300⟩,⟨Z2328,(R Z6438 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3292 127),(R Z7050 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4881,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1503,(R Z5762 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2574 113),(R Z6702 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3594,Z7192,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z757 79),(R Z5173 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),(R Z6008 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2850 127),(R Z6818 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3847,Z7390,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4416 u90 90),Z7728,(R u65 Z69 65)⟩,⟨Z1141,(R Z5429 u90 90),Z1141,Z1141⟩,⟨Z2141,Z6228,Z2141,Z2141⟩,⟨(R u58 Z3196 58),(R Z6959 u70 70),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u1 Z408 1),Z4802,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,Z5607,Z1362,Z1362⟩,⟨(R u48 Z2360 48),Z6516,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),Z4903,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R Z5788 u36 36),Z1519,Z1519⟩,⟨(R Z2668 u36 36),(R Z6732 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3641,Z7228,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5324 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R Z6042 u70 70),Z1813,Z1813⟩,⟨(R u113 Z2956 113),(R Z6837 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3885,Z7442,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4522,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5509 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2211 u47 47),Z6278,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3233 63),(R Z6986 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,(R Z4825 u90 90),Z459,Z459⟩,⟨Z1407,(R (R Z5665 u36 36) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2514 49),Z6562,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7118,Z3456,Z3456⟩⟩,⟨⟨Z709,(R Z5103 u90 90),Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5850 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6754 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z7255,Z3718,Z3718⟩⟩,⟨⟨Z917,(R (R Z5345 u86 86) u106 106),Z917,Z917⟩,⟨(R u102 Z1899 102),(R Z6084 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3018,(R (R Z6881 u68 68) u116 116),Z3018,Z3018⟩,⟨(R Z4022 u106 106),(R Z7575 u116 116),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4662 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R Z5539 u90 90),Z1273,Z1273⟩,⟨(R u48 Z2254 48),Z6332,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3259 127),(R Z7027 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4853,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5716 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6624,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,Z7163,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z738 15),(R Z5141 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2790,(R Z6784 u68 68),Z2790,Z2790⟩,⟨Z3774,Z7296,Z3774,Z3774⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5370 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1978 40),Z6146,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u58 Z3075 58),(R Z6904 u70 70),(R u58 Z3075 58),(R u58 Z3075 58)⟩,⟨(R (R Z4258 u86 86) u90 90),Z7641,(R (R Z4258 u86 86) u90 90),(R (R Z4258 u86 86) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4267 u86 86),Z7655,(R u1 Z8 1)⟩,⟨Z1026,(R (R Z5376 u36 36) u86 86),Z1026,Z1026⟩,⟨Z2022,(R Z6158 u116 116),Z2022,Z2022⟩,⟨(R u58 Z3087 58),(R Z6909 u70 70),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R Z269 u38 38),Z4722,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1286 u90 90),(R (R Z5548 u36 36) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6342,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7034 u70 70) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4860 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1482,(R Z5733 u106 106),Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R Z6664 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,Z7173,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5150 u36 36) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z6791 u68 68),Z2806,Z2806⟩,⟨Z3799,Z7322,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z35,Z4346,(R Z7702 u116 116),Z35⟩,⟨Z1084,(R Z5406 u86 86),Z1084,Z1084⟩,⟨Z2108,Z6200,Z2108,Z2108⟩,⟨(R u127 Z3153 127),(R Z6930 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4786 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1305,(R Z5578 u90 90),Z1305,Z1305⟩,⟨Z2343,Z6456,Z2343,Z2343⟩,⟨(R Z3316 u112 112),Z7057,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4887 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R (R Z5768 u36 36) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2596 49),(R (R Z6718 u68 68) u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3615,(R Z7199 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5181,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1788 u36 36),(R Z6016 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u88 Z2889 88),(R Z6824 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3864,Z7424,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4462,Z7757,(R u1 Z90 1)⟩,⟨(R u88 Z1156 88),Z5451,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u58 Z2146 58),Z6250,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3217,(R (R Z6968 u70 70) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z426 1),Z4812,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5625 u106 106),Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z6528,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3372,Z7103,Z3372,Z3372⟩⟩,⟨⟨Z682,(R (R Z5078 u36 36) u86 86),Z682,Z682⟩,⟨Z1542,(R Z5822 u106 106),Z1542,Z1542⟩,⟨Z2700,(R Z6738 u68 68),Z2700,Z2700⟩,⟨Z3651,Z7238,Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5332 u86 86) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6058 u70 70),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u58 Z2972 58),(R Z6852 u68 68),(R u58 Z2972 58),(R u58 Z2972 58)⟩,⟨Z3943,(R Z7465 u116 116),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4550,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1228 88),(R Z5520 u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2224,Z6288,Z2224,Z2224⟩,⟨(R u127 Z3248 127),(R Z6995 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z484,Z4835,Z484,Z484⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5695,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u49 Z2520 49),Z6588,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3465,(R Z7125 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z719 u70 70),(R Z5112 u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1627 u24 24),Z5867,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2753,(R Z6760 u68 68),Z2753,Z2753⟩,⟨Z3739,Z7270,Z3739,Z3739⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5353 u36 36) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1955 102),(R Z6096 u70 70),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3049 127),(R Z6889 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4046,(R Z7585 u116 116),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4290 u86 86),Z7674,(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5381 u36 36) u86 86),Z1046,Z1046⟩,⟨(R Z2028 u104 104),Z6172,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6914 u70 70) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z273 u38 38),Z4753,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1293,(R Z5561 u90 90),Z1293,Z1293⟩,⟨Z2312,Z6410,Z2312,Z2312⟩,⟨(R u63 Z3269 63),Z7041,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4865 u36 36),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1495,Z5740,Z1495,Z1495⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6678 u116 116),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3575,Z7182,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),(R Z5156 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5990 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6809 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3813,Z7341,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4370 u90 90),Z7710,(R u1 Z39 1)⟩,⟨Z1094,(R Z5411 u86 86),Z1094,Z1094⟩,⟨(R Z2130 u106 106),Z6214,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6936 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R (R Z4792 u86 86) u106 106),Z353,Z353⟩,⟨Z1309,(R Z5585 u90 90),Z1309,Z1309⟩,⟨Z2348,(R Z6484 u116 116),Z2348,Z2348⟩,⟨Z3320,Z7069,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),Z4892,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R (R Z5773 u36 36) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,Z7217,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z787 79),Z5190,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1798,(R Z6024 u68 68),Z1798,Z1798⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6829 u68 68),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,⟨Z3874,Z7434,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4482,Z7774,(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),Z5486,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u58 Z2153 58),Z6258,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R Z3224 u122 122),(R Z6973 u70 70),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4816 u36 36) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5641,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6540,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,Z7108,Z3380,Z3380⟩⟩,⟨⟨Z691,(R Z5083 u86 86),Z691,Z691⟩,⟨(R Z1550 u86 86),Z5835,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2717 49),(R Z6744 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3668,Z7244,Z3668,Z3668⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5337 u86 86) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,(R Z6065 u70 70),Z1871,Z1871⟩,⟨(R u58 Z2981 58),(R (R Z6860 u68 68) u116 116),(R u58 Z2981 58),(R u58 Z2981 58)⟩,⟨(R Z3994 u90 90),Z7484,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4578 u36 36),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1238,(R Z5530 u90 90),Z1238,Z1238⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨(R u127 Z3252 127),(R Z6999 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4844,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 Z1438 84),Z5707,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2527 113),Z6596,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7133,Z3493,Z3493⟩⟩,⟨⟨(R Z723 u70 70),Z5127,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1631 u24 24),Z5890,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2776 u38 38),(R Z6768 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3760,Z7281,Z3760,Z3760⟩⟩,⟨⟨(R u84 Z950 84),(R Z5361 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6112,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3057 127),(R Z6895 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4142,Z7625,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4308 u86 86),Z7683,(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R Z5395 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6184,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3124,(R Z6920 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z317 15),Z4760,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u58 Z1297 58),(R (R Z5566 u90 90) u106 106),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R Z2319 u47 47),Z6428,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3273 63),Z7047,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4877,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6690 u116 116),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3589,Z7189,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),Z5169,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),(R Z5998 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6814 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3830,(R Z7350 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4402 u90 90),(R Z7724 u116 116),(R u1 Z43 1)⟩,⟨(R Z1098 u24 24),(R Z5420 u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2135,(R Z6222 u116 116),Z2135,Z2135⟩,⟨Z3177,(R Z6942 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u40 Z371 40),(R Z4798 u86 86),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1355,(R Z5598 u36 36),Z1355,Z1355⟩,⟨Z2354,Z6500,Z2354,Z2354⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),Z4897,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z5782 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3635,(R Z7224 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z811,(R Z5314 u86 86),Z811,Z811⟩,⟨Z1808,(R Z6036 u70 70),Z1808,Z1808⟩,⟨(R u113 Z2952 113),(R Z6834 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3880,Z7439,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4506,Z7835,(R u65 Z128 65)⟩,⟨Z1181,Z5497,Z1181,Z1181⟩,⟨Z2191,Z6272,Z2191,Z2191⟩,⟨(R Z3228 u122 122),(R Z6980 u70 70),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4821 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R Z5656 u106 106),Z1395,Z1395⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6556,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3420,Z7114,Z3420,Z3420⟩⟩,⟨⟨Z697,(R Z5092 u36 36),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),(R Z6751 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3701,Z7252,Z3701,Z3701⟩⟩,⟨⟨Z889,(R Z5341 u86 86),Z889,Z889⟩,⟨(R Z1894 u38 38),(R Z6072 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u58 Z2987 58),(R (R Z6875 u68 68) u116 116),(R u58 Z2987 58),(R u58 Z2987 58)⟩,⟨(R Z4010 u36 36),Z7569,(R Z4010 u36 36),(R Z4010 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4638,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5535 u90 90) u106 106),Z1254,Z1254⟩,⟨(R u48 Z2243 48),Z6318,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3256 127),(R Z7022 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4849 u36 36),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R Z5712 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z731 15),Z5137,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1647 88),(R Z5958 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2781,(R Z6780 u68 68),Z2781,Z2781⟩,⟨Z3765,Z7288,Z3765,Z3765⟩⟩,⟨⟨Z969,(R (R Z5366 u86 86) u106 106),Z969,Z969⟩,⟨(R u102 (R Z1975 u70 70) 102),Z6132,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z3068,(R Z6899 u70 70),Z3068,Z3068⟩,⟨Z4178,Z7638,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4322,Z7693,(R u65 Z29 65)⟩,⟨Z1075,(R (R Z5400 u86 86) u106 106),Z1075,Z1075⟩,⟨Z2087,Z6194,Z2087,Z2087⟩,⟨(R u63 Z3139 63),(R Z6926 u70 70),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4766,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u58 Z1301 58),(R (R Z5571 u90 90) u106 106),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2329,(R Z6440 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3294 127),Z7051,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4882,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1504,(R Z5763 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2577 113),(R Z6704 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3595,Z7193,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),(R Z5175 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u106 106),(R Z6010 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2852 127),(R Z6819 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3848,(R Z7395 u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4418 u90 90),(R Z7730 u116 116),(R u65 Z70 65)⟩,⟨Z1142,(R Z5430 u90 90),Z1142,Z1142⟩,⟨(R u58 Z2142 58),Z6234,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3201,(R Z6960 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z411 1),(R Z4803 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1363,(R Z5609 u36 36),Z1363,Z1363⟩,⟨(R u48 Z2361 48),Z6520,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5074 u86 86) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R Z5817 u106 106),Z1520,Z1520⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6733 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3642,Z7233,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5327 u86 86) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z6044 u70 70),Z1814,Z1814⟩,⟨(R u113 Z2958 113),(R Z6842 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3886,Z7447,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4526 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1217 88),(R Z5510 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2212 u47 47),Z6280,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3237 63),(R Z6987 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z478,Z4827,Z478,Z478⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5669 u36 36),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u49 Z2515 49),Z6564,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7119,Z3458,Z3458⟩⟩,⟨⟨Z710,(R Z5104 u90 90),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5851 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6755 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7257,Z3719,Z3719⟩⟩,⟨⟨Z934,(R Z5349 u86 86),Z934,Z934⟩,⟨(R u102 Z1900 102),(R Z6088 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3024 63),(R Z6884 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4030,Z7576,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4665 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1274,(R Z5540 u90 90),Z1274,Z1274⟩,⟨Z2276,Z6334,Z2276,Z2276⟩,⟨(R u127 Z3260 127),(R (R Z7028 u70 70) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4854,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z5725 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2537 113),Z6654,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5145,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5966 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2791 102),(R Z6785 u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3793,(R Z7304 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5371 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 Z1981 40),Z6148,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u58 Z3082 58),(R Z6905 u70 70),(R u58 Z3082 58),(R u58 Z3082 58)⟩,⟨(R (R Z4259 u86 86) u90 90),Z7646,(R (R Z4259 u86 86) u90 90),(R (R Z4259 u86 86) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31961 ok31961)
