import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s32406 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551552344088) (lf 155653) (lf 155653)) (node (lf 1908903) (lf 94566053412888) (lf 1908903) (lf 1908903)) (node (lf 1835222) (lf 1135009369000837178) (lf 1835222) (lf 1835222)) (node (lf 14020088513050675347548) (lf 8117477200926966628372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9731907719) (lf 927848737299611694) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688721) (lf 7895981168451274506268) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101313244) (lf 1062926485121916940) (lf 15101313244) (lf 15101313244)) (node (lf 3440927) (lf 134151559610406) (lf 3440927) (lf 3440927))) (node (node (lf 9731948684) (lf 981902379597906006) (lf 9731948684) (lf 9731948684)) (node (lf 6778691653) (lf 8264925065921484406828) (lf 6778691653) (lf 6778691653)) (node (lf 131957033582820) (lf 7748434226463977652232) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539279) (lf 8560172053591711318066) (lf 3539279) (lf 3539279))) (node (node (lf 8043618171440365453450) (lf 7822203192758487072784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728595) (lf 837765196256067630) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 9002893890470824935436) (lf 7718199347) (lf 7718199347)) (node (lf 3506559) (lf 9003074078436385194076) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335443) (lf 963859940924637212) (lf 1335443) (lf 1335443)) (node (lf 102815948431499) (lf 117653515976728) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224371956933029675162) (lf 1135020364117164104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 7453250307880231714852) (lf 1007711) (lf 1007711))) (node (node (lf 13624500363) (lf 123158389325878) (lf 13624500363) (lf 13624500363)) (node (lf 3422855189) (lf 837755296490635292) (lf 3422855189) (lf 3422855189)) (node (lf 1925283) (lf 13556768842) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 8560172049193664806954) (lf 3244331) (lf 3244331))) (node (node (lf 7748434236364146507923) (lf 131952335061104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768159698950) (lf 8264979109117012951084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 9003001997752602951730) (lf 3490139) (lf 3490139))) (node (node (lf 14832345237) (lf 7822257235954015617040) (lf 14832345237) (lf 14832345237)) (node (lf 8929206034056162730178) (lf 9298113871936450363438) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389599349) (lf 6125057704176870785044) (lf 8389599349) (lf 8389599349)) (lf 878304191582781456))) (node (node (node (lf 11074084997) (lf 107213926875180) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 131948912115736) (lf 59926672416781) (lf 59926672416781)) (node (lf 8389369941) (lf 963883578008715342) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 97867541135396) (lf 3187075) (lf 3187075))) (node (node (lf 6346382602072256233604) (lf 981886984287633466) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11585104751532957909034) (lf 981870486714122268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443580645) (lf 6567707497755597504520) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 882803388063301680) (lf 3506485) (lf 3506485))) (node (node (lf 954848892909928580) (lf 1080943082922508304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99740291233317385788735498) (lf 9298086849239174463532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218402152620) (lf 8707529812508821061644) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3309929) (lf 8707908145663846449220) (lf 3309929) (lf 3309929))) (node (node (lf 1237135) (lf 9298113855443775946768) (lf 1237135) (lf 1237135)) (node (lf 14832804051) (lf 116553870278710) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 7231889370199221420052) (lf 7986667575) (lf 7986667575)) (lf 1135014318145765392))) (node (node (node (lf 13355786375) (lf 1008900880973979692) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 1008926169741606936) (lf 26941189349415) (lf 26941189349415)) (node (lf 1135028616763703452) (lf 9298167939321234718810) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522833) (lf 127554355527716) (lf 3522833) (lf 3522833))) (node (node (lf 11745222795) (lf 10939727944) (lf 11745222795) (lf 11745222795)) (node (lf 2072733) (lf 9298122869240100470812) (lf 2072733) (lf 2072733)) (node (lf 16577798375) (lf 9002749773083725561864) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 1062960569982206000) (lf 3260741) (lf 3260741))) (node (node (lf 1261025489527668744) (lf 6420241635954756255760) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7315628045) (lf 9298239971626505338924) (lf 7315628045) (lf 7315628045)) (node (lf 16040714415) (lf 882782497342357516) (lf 16040714415) (lf 16040714415)) (node (lf 3506553) (lf 127556905664586) (lf 3506553) (lf 3506553))) (node (node (lf 10773348923200854310916) (lf 954848888546885656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 134705007206549) (lf 1008926169741606966) (lf 134705007206549) (lf 134705007206549)) (node (lf 114248065300118170422165562) (lf 97866467393556) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 116559171977240)))) (node (node (node (node (lf 1106053) (lf 878296495806578716) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 95662343831576) (lf 15637717129) (lf 15637717129)) (node (lf 67626072694859) (lf 954865383637680186) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 120956211920916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2885787659) (lf 107214061633582) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795126800) (lf 9297933718055750565916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 106994141370981130044981282) (lf 909817291058266148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 11408900138) (lf 3195173) (lf 3195173))) (node (node (lf 1812111379) (lf 1008926176385433690) (lf 1812111379) (lf 1812111379)) (node (lf 116561454579844) (lf 94562832269356) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742763) (lf 9002812823478508863496) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 8560181060790966075442) (lf 3277139) (lf 3277139))) (node (node (lf 10477894764999764770828) (lf 9297942718657935556624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102157552558725185994768402) (lf 1008901980485648430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 8707773006888699510796) (lf 16443662515) (lf 16443662515)) (lf 89619861536784))) (node (node (node (lf 872488965) (lf 1008892084880695324) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 138546787041304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510321755) (lf 117655797940296) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 8707628904894762926116) (lf 2056439) (lf 2056439))) (node (node (lf 24740957921293) (lf 138549404860470) (lf 24740957921293) (lf 24740957921293)) (node (lf 169328146415636) (lf 963856087936057372) (lf 169328146415636) (lf 169328146415636)) (node (lf 1876069) (lf 15838576735) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8707755008982864412714) (lf 3359023) (lf 3359023))) (node (node (lf 1946361877) (lf 138549404860536) (lf 1946361877) (lf 1946361877)) (node (lf 8486466157489704943750) (lf 927836086473392172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 9003056017858387312648) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440993) (lf 108864805060676) (lf 3440993) (lf 3440993))) (node (node (lf 270359) (lf 837748703581650960) (lf 270359) (lf 270359)) (node (lf 1744981) (lf 981880384332185646) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 7305649324896429572116) (lf 8389566549) (lf 8389566549)) (lf 954870333050617872))) (node (node (node (lf 13221601413) (lf 94568939323436) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 1080977167783411736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709890978005) (lf 9298167932724164952142) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 774704907278172292) (lf 1080966176089964602) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550824091) (lf 1134992876326420508) (lf 12550824091) (lf 12550824091)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 891820483057057840) (lf 3506487) (lf 3506487))) (node (node (lf 5838675991) (lf 6420169578360718196752) (lf 5838675991) (lf 5838675991)) (node (lf 1053955576127045770) (lf 954857687056285740) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 8707773038774536716358) (lf 3408241) (lf 3408241))) (node (node (lf 6509830173) (lf 9298140877041540218896) (lf 6509830173) (lf 6509830173)) (node (lf 121510330785989) (lf 8053653558) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515496) (lf 9002776801278559600660) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 94562496643096))) (node (node (node (lf 13355901063) (lf 1080958476085649452) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1080987063388209176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 778327) (lf 9298240000213807661152) (lf 778327) (lf 778327)) (node (lf 3473689) (lf 9003056033251550101540) (lf 3473689) (lf 3473689))) (node (node (lf 7600842263877932630150) (lf 1008919577168183374) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516143) (lf 9298140883638609985564) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 8560054936911655288840) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 15570108464) (lf 3211591) (lf 3211591))) (node (node (lf 3959660571) (lf 7600833256674315042832) (lf 3959660571) (lf 3959660571)) (node (lf 43435743043599) (lf 927837185984872494) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186161) (lf 1044912086343614476) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244411) (lf 9003002010946742485066) (lf 3244411) (lf 3244411))) (node (node (lf 1026915284114751620) (lf 85769960259608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12618104422856248573974) (lf 123153356161078) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739)) (lf 119859854393368)))) (node (node (node (node (lf 1597573) (lf 107212853133340) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 981880382318559256) (lf 32438747504683) (lf 32438747504683)) (node (lf 104576584825607806998102042) (lf 8855446063959214129210) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549869) (lf 8707854076080038838292) (lf 16980549869) (lf 16980549869))) (node (node (lf 9597722763) (lf 107214866432054) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 7600842270470639566876) (lf 3959873587) (lf 3959873587)) (node (lf 1876163) (lf 11409285162) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 97867943788586) (lf 3326245) (lf 3326245))) (node (node (lf 10403094675) (lf 1135026963804553306) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 981879282806997036) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603)) (node (lf 3490133) (lf 115460666966066) (lf 3490133) (lf 3490133))) (node (node (lf 10478164980977407000588) (lf 954842291477331984) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410953392339) (lf 7822347324439237607470) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699)) (lf 774698303698001936))) (node (node (node (lf 1409392645) (lf 1080953531236483100) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1080966172666970136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8389369947) (lf 1135026961187029064) (lf 8389369947) (lf 8389369947)) (node (lf 137455464202462) (lf 11006246948) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 3020136461) (lf 102259413770298) (lf 3020136461) (lf 3020136461)) (node (lf 11437260579116744491030) (lf 85769960472604) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7047258149) (lf 5460866824533992112136) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 127554758180906) (lf 3178801) (lf 3178801))) (node (node (lf 1946329093) (lf 783705503086870544) (lf 1946329093) (lf 1946329093)) (node (lf 57729259970569) (lf 1008900880974020652) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 6272559594774731063308) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539297) (lf 8707773037675025088580) (lf 3539297) (lf 3539297))) (node (node (lf 221199) (lf 1080943082922901520) (lf 221199) (lf 221199)) (node (lf 64327135158341) (lf 9298167915131978907694) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754148) (lf 8117306064141126238228) (lf 138554908754148) (lf 138554908754148)) (lf 1008913528579162128))) (node (node (node (lf 1105927) (lf 927848737165393964) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 981901273039798296) (lf 15906218155) (lf 15906218155)) (node (lf 121510733455517) (lf 1080980466855444564) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293449) (lf 9002893903664964468772) (lf 3293449) (lf 3293449))) (node (node (lf 5301739535) (lf 107214866939962) (lf 5301739535) (lf 5301739535)) (node (lf 1126002723126591642) (lf 9298086840443081441308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369543845) (lf 9002677715489687502856) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 990899676335603760) (lf 3440955) (lf 3440955))) (node (node (lf 117657878806662) (lf 7600761199080276983824) (lf 117657878806662) (lf 117657878806662)) (node (lf 7315480645) (lf 9298122878036193493036) (lf 7315480645) (lf 7315480645)) (node (lf 16175194347) (lf 91268860657676) (lf 16175194347) (lf 16175194347)) (node (lf 3506545) (lf 129755660517446) (lf 3506545) (lf 3506545))) (node (node (lf 303139) (lf 1080943083460100112) (lf 303139) (lf 303139)) (node (lf 117112149942421) (lf 113257751363638) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693423836756623464) (lf 9932505108) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 10939187224))) (node (node (node (lf 13745036271623) (lf 1135001672419213347) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384938639) (lf 1135039055815114776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827031) (lf 747672311309844488) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 97867675353126) (lf 3375389) (lf 3375389))) (node (node (lf 26939175837705) (lf 113262784872526) (lf 26939175837705) (lf 26939175837705)) (node (lf 614467) (lf 1080949680529866780) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 882780298319101960) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 1044956066809086000) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957988797898440714) (lf 8264916043329066860560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 131405532717255) (lf 1080959575597170734) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209264) (lf 8117369110137863028748) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3441021) (lf 134154512400466) (lf 3441021) (lf 3441021))) (node (node (lf 10847144912192639614982) (lf 837764092583575576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16577650887) (lf 138546787582006) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099)) (lf 131952334995480)))) (node (node (node (node (lf 1597575) (lf 107212853280796) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 1135002771930857496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003542139083) (lf 9298239979323086733370) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 6567788577942053109796) (lf 1056891) (lf 1056891))) (node (node (lf 11476787339) (lf 116561319460918) (lf 11476787339) (lf 11476787339)) (node (lf 102266595197074) (lf 8264925057125391384604) (lf 102266595197074) (lf 102266595197074)) (node (lf 1892547) (lf 11946156082) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 9002812842170206535722) (lf 3309863) (lf 3309863))) (node (node (lf 14161207443) (lf 123156242038880) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768226848834) (lf 1135001672419295276) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 9002902895471056437256) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 134152364916786) (lf 3490135) (lf 3490135))) (node (node (lf 121506572230797) (lf 1080943082922754064) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410819158163) (lf 8043735274921919152174) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306159701) (lf 9003001976861882023948) (lf 66528306159701) (lf 66528306159701)) (lf 878297594512916496))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 116553870278680) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555767837) (lf 131949449314376) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 1098968476816900132) (lf 8658034801) (lf 8658034801))) (node (node (lf 95118293049483) (lf 954865386523361338) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730988573316399126) (lf 8855274910680699322396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852564549) (lf 8559919828922833928200) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 9003001993354556440618) (lf 3326257) (lf 3326257))) (node (node (lf 85771907383428) (lf 927820693310210064) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663051) (lf 7822347323339725979692) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 7453151215494289850380) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309923) (lf 129755526299716) (lf 3309923) (lf 3309923))) (node (node (lf 86441664369572614215221262) (lf 927820696129224720) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995510293) (lf 102259413696566) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908639444) (lf 6567788569145960087572) (lf 138554908639444) (lf 138554908639444)) (lf 89619862323216))) (node (node (node (lf 4765048839) (lf 981879287706239020) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 1135023662652096536) (lf 130303739076749) (lf 130303739076749)) (node (lf 139103322218653) (lf 8855446079352376918102) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408145) (lf 9002902910864219226148) (lf 3408145) (lf 3408145))) (node (node (lf 9731956875) (lf 116559171977288) (lf 9731956875) (lf 9731956875)) (node (lf 16980074669) (lf 9298113862040845713436) (lf 16980074669) (lf 16980074669)) (node (lf 7986798663) (lf 7305649318299359805448) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 13288128560) (lf 3350935) (lf 3350935))) (node (node (lf 10330320810210796666888) (lf 8264843985735028801552) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7315480589) (lf 8855446056262632734764) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 93467883945996) (lf 16040943823) (lf 16040943823)) (node (lf 3408249) (lf 8707908146763358076998) (lf 3408249) (lf 3408249))) (node (node (lf 1368227) (lf 783712100156669976) (lf 1368227) (lf 1368227)) (node (lf 16443416773) (lf 1008923970718318646) (lf 16443416773) (lf 16443416773)) (node (lf 8389615723) (lf 1062930883168043028) (lf 8389615723) (lf 8389615723)) (lf 10939334680))) (node (node (node (lf 40133852274697) (lf 107214061092910) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853629116558) (lf 6862963500321660567580) (lf 130853629116558) (lf 130853629116558)) (node (lf 1585320401457348640) (lf 666609717040283660) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490077) (lf 108862791794726) (lf 3490077) (lf 3490077))) (node (node (lf 10035244966473436872712) (lf 1008922877850550356) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1663171) (lf 6862972516317008347180) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 1098953083654111240) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408207) (lf 1099005860212703280) (lf 3408207) (lf 3408207))) (node (node (lf 14698111123) (lf 783705503623921680) (lf 14698111123) (lf 14698111123)) (node (lf 999912930287337614) (lf 7822257252446690033710) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175186152) (lf 7453367388276404027404) (lf 16175186152) (lf 16175186152)) (node (lf 3359103) (lf 129757942218856) (lf 3359103) (lf 3359103))) (node (node (lf 1368229) (lf 963864884028997656) (lf 1368229) (lf 1368229)) (node (lf 15101255893) (lf 981886979388538938) (lf 15101255893) (lf 15101255893)) (node (lf 68727329366109) (lf 108861583835156) (lf 68727329366109) (lf 68727329366109)) (lf 13087211544))))) (node (node (node (node (node (lf 90119) (lf 774704900767768604) (lf 90119) (lf 90119)) (node (lf 15637733513) (lf 1135001672419213336) (lf 15637733513) (lf 15637733513)) (node (lf 1835220) (lf 8265069188806141919290) (lf 1835220) (lf 1835220)) (node (lf 14020102025498824900700) (lf 8707773011286746021908) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731907717) (lf 963877534318641198) (lf 9731907717) (lf 9731907717)) (node (lf 62125695672337) (lf 8264916049926136627228) (lf 62125695672337) (lf 62125695672337)) (node (lf 942181) (lf 909808494965243924) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 9003001991155533185062) (lf 3490079) (lf 3490079))) (node (node (lf 9731948680) (lf 1080981571400237142) (lf 9731948680) (lf 9731948680)) (node (lf 5704818693) (lf 783720901215895596) (lf 5704818693) (lf 5704818693)) (node (lf 1925227) (lf 8117369107938839773192) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 9002893911361545863218) (lf 3162451) (lf 3162451))) (node (node (lf 1286173) (lf 8264925050528321617936) (lf 1286173) (lf 1286173)) (node (lf 50033618231379) (lf 9297996778346138517550) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 108861046964236) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 9003074085033454960744) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597587) (lf 963877533110681628) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 123151745204248) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 1080980466318344264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 93469494558756) (lf 974959) (lf 974959))) (node (node (lf 1155085) (lf 131952334995510) (lf 1155085) (lf 1155085)) (node (lf 7852154917) (lf 85766739247132) (lf 7852154917) (lf 7852154917)) (node (lf 1990851) (lf 14093639762) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 9002893906963499352106) (lf 3391789) (lf 3391789))) (node (node (lf 1220629) (lf 131954482544752) (lf 1220629) (lf 1220629)) (node (lf 1035945575865442498) (lf 8855274919476792344620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584194667) (lf 129751499767816) (lf 7584194667) (lf 7584194667)) (node (lf 3318163) (lf 8707908135768241799218) (lf 3318163) (lf 3318163))) (node (node (lf 14832345229) (lf 8043618164838932889616) (lf 14832345229) (lf 14832345229)) (node (lf 8043744303020015894674) (lf 8855401021365870575662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 6272631656766815633428) (lf 8121131109) (lf 8121131109)) (lf 107212047974416))) (node (node (node (lf 13221568645) (lf 837764099630121004) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 8053653528) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820701) (lf 9298140911126400680014) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 8117369123332002562084) (lf 3219847) (lf 3219847))) (node (node (lf 702640716170477700) (lf 981891933633462330) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11585104751532957909018) (lf 1008892084880998428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 7231790284410349322248) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 11945787440) (lf 3359031) (lf 3359031))) (node (node (lf 116558702747780) (lf 79172890460176) (lf 116558702747780) (lf 116558702747780)) (node (lf 129206509461643) (lf 8043735273822407524396) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399415980) (lf 9002677717688710758412) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342697) (lf 9003056050843736145988) (lf 3342697) (lf 3342697))) (node (node (lf 122056126677134) (lf 963849493148254224) (lf 122056126677134) (lf 122056126677134)) (node (lf 14295916741) (lf 117653516124214) (lf 14295916741) (lf 14295916741)) (node (lf 16577880279) (lf 93468420816916) (lf 16577880279) (lf 16577880279)) (lf 107212852920344))) (node (node (node (lf 11208351879) (lf 1008913530458210348) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349391) (lf 1080983764853276696) (lf 26941189349391) (lf 26941189349391)) (node (lf 1135030266232471708) (lf 1080983765390327898) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375385) (lf 129753378816036) (lf 3375385) (lf 3375385))) (node (node (lf 13892706443) (lf 13087211592) (lf 13892706443) (lf 13892706443)) (node (lf 138550948757660) (lf 8265123215508996046876) (lf 138550948757660) (lf 138550948757660)) (node (lf 15638257863) (lf 7231889363602151653384) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 1098989367538040880) (lf 3293509) (lf 3293509))) (node (node (lf 1269787) (lf 774698304369164304) (lf 1269787) (lf 1269787)) (node (lf 1495254456089526284) (lf 1135001672419835948) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8855513644349823500462) (lf 909804095509233676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539321) (lf 129755928952906) (lf 3539321) (lf 3539321))) (node (node (lf 11611185285) (lf 981870486713761816) (lf 11611185285) (lf 11611185285)) (node (lf 9003002017000365523092) (lf 119854821228598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 8117369114535909539860) (lf 16980599027) (lf 16980599027)) (lf 116561319460888)))) (node (node (node (node (lf 1138821) (lf 783715955829489692) (lf 1138821) (lf 1138821)) (node (lf 1908873) (lf 927837185984806936) (lf 1908873) (lf 1908873)) (node (lf 50033349713947) (lf 8855401027962940342330) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599021) (lf 127553281785876) (lf 16980599021) (lf 16980599021))) (node (node (lf 5033271307) (lf 1135002774548742190) (lf 5033271307) (lf 5033271307)) (node (lf 1369155862660497424) (lf 783712100693688348) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1892581) (lf 11006631972) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1062942977795948586) (lf 3227941) (lf 3227941))) (node (node (lf 5570207763) (lf 1080983768276009050) (lf 5570207763) (lf 5570207763)) (node (lf 125357547602052) (lf 927836086473244716) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266891) (lf 7305793433487435923464) (lf 8255266891) (lf 8255266891)) (node (lf 3293523) (lf 9002902918560800620594) (lf 3293523) (lf 3293523))) (node (node (lf 85837127537679366701088780) (lf 837748699420868624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 102158438002440724053245970) (lf 1080959575597318190) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 9002920912068589207564) (lf 16577880275) (lf 16577880275)) (lf 107212047581200))) (node (node (node (lf 1409359877) (lf 1008895937198424092) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 102259413696536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725987057755) (lf 1135024762163740744) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 9002776810074652622884) (lf 2056431) (lf 2056431))) (node (node (lf 1946296333) (lf 138551552344118) (lf 1946296333) (lf 1946296333)) (node (lf 169332575715364) (lf 981870486713974812) (lf 169332575715364) (lf 169332575715364)) (node (lf 7315726437) (lf 16375513183) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 111062083518506) (lf 3408175) (lf 3408175))) (node (node (lf 46731190542357) (lf 138551552344184) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259987013) (lf 954857684640268332) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 9003074032256896827400) (lf 7584194605) (lf 7584194605)) (node (lf 3473761) (lf 8707755023276515573828) (lf 3473761) (lf 3473761))) (node (node (lf 270351) (lf 9297996761853464100880) (lf 270351) (lf 270351)) (node (lf 51132995625029) (lf 9298140893534214635566) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 7453223277486374420500) (lf 139104664576213) (lf 139104664576213)) (lf 981874338628845584))) (node (node (node (lf 11074183301) (lf 94562832375852) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 113257751363608) (lf 11611234469) (lf 11611234469)) (node (lf 139103322218715) (lf 1080977168320561230) (lf 139103322218715) (lf 139103322218715)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 774704907479523460) (lf 1080966172667043898) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16845856947) (lf 8265069172313467502620) (lf 16845856947) (lf 16845856947)) (node (lf 15906676901) (lf 8117233999950018412552) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 909834881834975280) (lf 3522871) (lf 3522871))) (node (node (lf 5838921751) (lf 702640710331105296) (lf 5838921751) (lf 5838921751)) (node (lf 1053962173196812426) (lf 9298113870836938735660) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 8560027917512914272268) (lf 7584211023) (lf 7584211023)) (node (lf 3441009) (lf 115462009143366) (lf 3441009) (lf 3441009))) (node (node (lf 2214797329) (lf 8855446040869469945872) (lf 2214797329) (lf 2214797329)) (node (lf 134705007206611) (lf 138546787188790) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515496) (lf 801722100888240148) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107213926793240))) (node (node (node (lf 13356032135) (lf 1080971124496269356) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 123153356161048) (lf 96218744414351) (lf 96218744414351)) (node (lf 778319) (lf 1135030259722158176) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 9003074047650059616292) (lf 3490073) (lf 3490073))) (node (node (lf 1187857) (lf 1008919579315667022) (lf 1187857) (lf 1187857)) (node (lf 1597507) (lf 8855446047466539712540) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8707628889501600137224) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 15838576688) (lf 3293511) (lf 3293511))) (node (node (lf 6107144219) (lf 7822194185559232315408) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339946054) (lf 954858784151748654) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926084153393) (lf 1062926485121531916) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375485) (lf 9003074068540780544074) (lf 3375485) (lf 3375485))) (node (node (lf 1368103) (lf 1134992876326060056) (lf 1368103) (lf 1368103)) (node (lf 14430134471) (lf 1135030259721961526) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 7305793440084505690132) (lf 16846315707) (lf 16846315707)) (lf 123156241842200)))) (node (node (node (node (lf 1138823) (lf 837759151358033948) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 1008901980485435416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510733439179) (lf 1008908579166224442) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 8707908119275567382548) (lf 16980549853) (lf 16980549853))) (node (node (lf 10403029131) (lf 10939334710) (lf 10403029131) (lf 10403029131)) (node (lf 3691405331) (lf 7822203199355556839452) (lf 3691405331) (lf 3691405331)) (node (lf 1876131) (lf 1062942977796333610) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7748434245155675324458) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 1135026965952036954) (lf 12013707411) (lf 12013707411)) (node (lf 47834058006599) (lf 1008900880973873196) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 120958225186866) (lf 3359063) (lf 3359063))) (node (node (lf 10478164982626875768844) (lf 963849490866290704) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 133605092925651) (lf 8265069182209072152622) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643)) (lf 774708755769425936))) (node (node (node (lf 2483134469) (lf 1080971123422527516) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 102262634922008) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241869853) (lf 1080987063388209224) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 990882084149395492) (lf 8658067577) (lf 8658067577))) (node (node (lf 80999653353768227677749252) (lf 107214866546746) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 1134992876326273052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7852630117) (lf 6051162634893771505672) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 129753781469226) (lf 3211569) (lf 3211569))) (node (node (lf 5704491029) (lf 79168461275152) (lf 5704491029) (lf 5704491029)) (node (lf 1477237857281687620) (lf 1080958476085690412) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104396091627) (lf 666609713886167052) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 115461874925636) (lf 3162467) (lf 3162467))) (node (node (lf 778267) (lf 79172890853392) (lf 778267) (lf 778267)) (node (lf 46734814781461) (lf 1080959576134516782) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754132) (lf 8560027921910960783380) (lf 138554908754132) (lf 138554908754132)) (lf 1080953530431176720))) (node (node (node (lf 2617319431) (lf 954857684640038947) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 1008922871206674456) (lf 130303739125901) (lf 130303739125901)) (node (lf 139103053766813) (lf 9298239993616737894484) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 108862657576996) (lf 3326217) (lf 3326217))) (node (node (lf 5301723147) (lf 1135009371618508858) (lf 5301723147) (lf 5301723147)) (node (lf 1532077) (lf 8265096193911231774748) (lf 1532077) (lf 1532077)) (node (lf 9003074085041038983332) (lf 738665108900970504) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 1044942872669356080) (lf 3473723) (lf 3473723))) (node (node (lf 13745439023113) (lf 7822122127965194256400) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730061) (lf 8265123224305089069100) (lf 5033730061) (lf 5033730061)) (node (lf 16175194343) (lf 9002758782482003574796) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 134153707094086) (lf 3539313) (lf 3539313))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 14832804037) (lf 1135020364117164086) (lf 14832804037) (lf 14832804037)) (node (lf 1693423836756607080) (lf 945837291111579668) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 13086670872))) (node (node (node (lf 40133315338247) (lf 1135001675037114412) (lf 40133315338247) (lf 40133315338247)) (node (lf 96218677297294) (lf 138546787581976) (lf 96218677297294) (lf 96218677297294)) (node (lf 1827023) (lf 882780300131205128) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 8707664934791293583398) (lf 3391773) (lf 3391773))) (node (node (lf 26940249612297) (lf 1135020366734786638) (lf 26940249612297) (lf 26940249612297)) (node (lf 680003) (lf 9298239962830412316700) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 9127198728) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391821) (lf 1062970465587003440) (lf 3391821) (lf 3391821))) (node (node (lf 10537361555) (lf 8855211853688846254096) (lf 10537361555) (lf 10537361555)) (node (lf 113813078204559) (lf 95665565122606) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 8560090967907697573900) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473789) (lf 127558113624156) (lf 3473789) (lf 3473789))) (node (node (lf 11745419399) (lf 94562832187416) (lf 11745419399) (lf 11745419399)) (node (lf 14430036119) (lf 927843783054786618) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 8560172037099036901396) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 131948912074776)))) (node (node (node (node (lf 1204363) (lf 927831143905607708) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 4832280600) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510733373595) (lf 1135009369001230394) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 91270471270436) (lf 1056887) (lf 1056887))) (node (node (lf 13624270987) (lf 117660831105078) (lf 13624270987) (lf 13624270987)) (node (lf 133053390676130) (lf 8855220867485170778140) (lf 133053390676130) (lf 133053390676130)) (node (lf 1892515) (lf 1098976173398679602) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 7305793452179133595690) (lf 3326247) (lf 3326247))) (node (node (lf 12013756563) (lf 123158389522528) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 837764093523214380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 111059801817096) (lf 16846250187) (lf 16846250187)) (node (lf 3539287) (lf 8117513246216660074546) (lf 3539287) (lf 3539287))) (node (node (lf 14832345243) (lf 79172890705936) (lf 14832345243) (lf 14832345243)) (node (lf 133605361377491) (lf 8265096203806836424750) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131123) (lf 8707908114877520871436) (lf 8121131123) (lf 8121131123)) (lf 89619861782544))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 117653516124184) (lf 59926403964941) (lf 59926403964941)) (node (lf 8389402717) (lf 1135039055815114824) (lf 8389402717) (lf 8389402717)) (node (lf 8658034785) (lf 7231925407792333471780) (lf 8658034785) (lf 8658034785))) (node (node (lf 86321394720901) (lf 954870335869190202) (lf 86321394720901) (lf 86321394720901)) (node (lf 1531963) (lf 837755300651417628) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 9002641686692668473352) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 8707908131370195288106) (lf 3375413) (lf 3375413))) (node (node (lf 954848892909928580) (lf 954842291477086224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6107553867) (lf 8265069181109560524844) (lf 6107553867) (lf 6107553867)) (node (lf 139104396091565) (lf 81373255860236) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342691) (lf 134153572876356) (lf 3342691) (lf 3342691))) (node (node (lf 1269911) (lf 9298086833846011674640) (lf 1269911) (lf 1269911)) (node (lf 64327672045589) (lf 1008908577555300406) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 8707610881700160389140) (lf 2023543) (lf 2023543)) (lf 79172890812432))) (node (node (node (lf 9597689991) (lf 981891932693938220) (lf 9597689991) (lf 9597689991)) (node (lf 15906218125) (lf 1080981565829988376) (lf 15906218125) (lf 15906218125)) (node (lf 139103053717661) (lf 1008923972329013334) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440913) (lf 111061680865316) (lf 3440913) (lf 3440913))) (node (node (lf 9731956871) (lf 119859854393416) (lf 9731956871) (lf 9731956871)) (node (lf 16980074653) (lf 8265105201110486532124) (lf 16980074653) (lf 16980074653)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 13556596784) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685140) (lf 8855139796094808195088) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7315628101) (lf 1008900882584829996) (lf 7315628101) (lf 7315628101)) (node (lf 16040943791) (lf 8707628891700623392780) (lf 16040943791) (lf 16040943791)) (node (lf 3424633) (lf 9003074066341757288518) (lf 3424633) (lf 3424633))) (node (node (lf 1400995) (lf 85765531074584) (lf 1400995) (lf 1400995)) (node (lf 14295802005) (lf 1080981565829988406) (lf 14295802005) (lf 14295802005)) (node (lf 8389615707) (lf 1098959680723877908) (lf 8389615707) (lf 8389615707)) (lf 13086818328))) (node (node (node (lf 9739988966106397196292) (lf 837765199141748782) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071952929991475342) (lf 774704902646890524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12987084341976450695200) (lf 738667311078342668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 111061815083046) (lf 3522845) (lf 3522845))) (node (node (lf 79724190736521) (lf 1080980471888609364) (lf 79724190736521) (lf 79724190736521)) (node (lf 1728707) (lf 783720897994670124) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 7231925392399170682888) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440975) (lf 1099008059235991600) (lf 3440975) (lf 3440975))) (node (node (lf 12550627467) (lf 6862972500923845558288) (lf 12550627467) (lf 12550627467)) (node (lf 1071978770998050958) (lf 7896044228741662457902) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175169768) (lf 107761535320076) (lf 16175169768) (lf 16175169768)) (node (lf 3383707) (lf 134155988795496) (lf 3383707) (lf 3383707))) (node (node (lf 11208532105) (lf 981879282806915096) (lf 11208532105) (lf 11208532105)) (node (lf 15034138836) (lf 1008908577555415098) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227619436) (lf 8560181044298291658772) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 138546786885656))))) (node (node (node (node (node (lf 155655) (lf 774708756574732316) (lf 155655) (lf 155655)) (node (lf 1351817) (lf 95661135872024) (lf 1351817) (lf 1351817)) (node (lf 1794139) (lf 927843785873408058) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 9002920916466635718676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 79174032212100) (lf 1008913530592428078) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842879504) (lf 8855211860285916020764) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 942183) (lf 9932890132) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 9003074048749571244070) (lf 3522847) (lf 3522847))) (node (node (lf 9731932296) (lf 1135024766928781398) (lf 9731932296) (lf 9731932296)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8255283307) (lf 8560090965708674318344) (lf 8255283307) (lf 8255283307)) (node (lf 3195219) (lf 7453376416366379712562) (lf 3195219) (lf 3195219))) (node (node (lf 51129237069837) (lf 8855220860888101011472) (lf 51129237069837) (lf 51129237069837)) (node (lf 63227757748243) (lf 927837185985019950) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846332147) (lf 111060070252556) (lf 16846332147) (lf 16846332147)) (lf 89619861889040))) (node (node (node (lf 7158066364012550996100) (lf 981874339434151964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 131948911968280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9224371956382669815962) (lf 116556286296136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 7748398213060121411620) (lf 974943) (lf 974943))) (node (node (lf 1140957195) (lf 131954482479158) (lf 1140957195) (lf 1140957195)) (node (lf 7852154901) (lf 927827290380222492) (lf 7852154901) (lf 7852154901)) (node (lf 1990819) (lf 14764728412) (lf 1990819) (lf 1990819)) (node (lf 3440941) (lf 108863060230186) (lf 3440941) (lf 3440941))) (node (node (lf 1677893651) (lf 1135039058432458864) (lf 1677893651) (lf 1677893651)) (node (lf 1035941177349128326) (lf 837764096744439852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478765) (lf 134149546344456) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375457) (lf 9003056040948131495986) (lf 3375457) (lf 3375457))) (node (node (lf 990878240020267148) (lf 8264979093723850162192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8929188018558074372242) (lf 963865985822670894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131093) (lf 738671705970737172) (lf 8121131093) (lf 8121131093)) (lf 927831143100301328))) (node (node (node (lf 10000375941) (lf 878304193461829676) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 138546787188760) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 68725718556701) (lf 8855446074954330406990) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227907) (lf 8560090981101837107236) (lf 3227907) (lf 3227907))) (node (node (lf 774698310208405636) (lf 1008908582051905594) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11585104751532957843482) (lf 1080949679992668188) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 7305577260705321746440) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 1062947375842476080) (lf 3408183) (lf 3408183))) (node (node (lf 1237015) (lf 1134986279256260624) (lf 1237015) (lf 1237015)) (node (lf 1053962173398212802) (lf 8265096202707324796972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135037413930598572) (lf 6272631652368769122316) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342701) (lf 9003074065242245660740) (lf 3342701) (lf 3342701))) (node (node (lf 2214830105) (lf 9298122862643030704144) (lf 2214830105) (lf 2214830105)) (node (lf 16443416787) (lf 123151745351734) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 8560054943508725055508) (lf 16577781975) (lf 16577781975)) (lf 94560953065496))) (node (node (node (lf 13355835527) (lf 1080958476085461027) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 119854821228568) (lf 26941189316623) (lf 26941189316623)) (node (lf 794719) (lf 1135026961187274842) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 134151425392676) (lf 3408153) (lf 3408153))) (node (node (lf 11745222791) (lf 138549404860488) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 8855419025868775440412) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 7305676339897124077576) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 14093533232) (lf 3342661) (lf 3342661))) (node (node (lf 1946378259) (lf 6862963493724590800912) (lf 1946378259) (lf 1946378259)) (node (lf 1495254456089477132) (lf 837765192095285294) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1974385) (lf 9395634188) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 134153975529546) (lf 3187075) (lf 3187075))) (node (node (lf 15369347237) (lf 1008892084880637976) (lf 15369347237) (lf 15369347237)) (node (lf 1761367) (lf 1135026961187029046) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 8560090972305744085012) (lf 16980599019) (lf 16980599019)) (lf 117658683621400)))) (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 1204357) (lf 1204357)) (node (lf 127554490237064) (lf 954858784151683096) (lf 127554490237064) (lf 127554490237064)) (node (lf 67626072629275) (lf 8265123232001670463546) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599005) (lf 129752305074196) (lf 16980599005) (lf 16980599005))) (node (node (lf 5033385995) (lf 1135014320159031342) (lf 5033385995) (lf 5033385995)) (node (lf 1369155862660481040) (lf 6862972507520915324956) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1925349) (lf 990882084351082532) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1098971775351783466) (lf 3260709) (lf 3260709))) (node (node (lf 5570453523) (lf 1080983770423492698) (lf 5570453523) (lf 5570453523)) (node (lf 1026937276495052932) (lf 954857684640120876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 107761266884616) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 8560199075189475590194) (lf 3342675) (lf 3342675))) (node (node (lf 10478164982626875818004) (lf 79169669480464) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102158438020455122562727954) (lf 95665565270062) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 115458116829196) (lf 16577880243) (lf 16577880243)) (lf 734172510832263184))) (node (node (node (lf 2483101701) (lf 1008892084880957468) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 954865381221548056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332555816989) (lf 1008926169741606984) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 801730896981262372) (lf 2023663) (lf 2023663))) (node (node (lf 3020038157) (lf 102259413696547) (lf 3020038157) (lf 3020038157)) (node (lf 169332575715348) (lf 1008892084880850972) (lf 169332575715348) (lf 169332575715348)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 8707773023381373927466) (lf 3457327) (lf 3457327))) (node (node (lf 1677893637) (lf 702640708586242064) (lf 1677893637) (lf 1677893637)) (node (lf 40136939708425) (lf 963864884029227052) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 6051198665889813790732) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490145) (lf 111063828348996) (lf 3490145) (lf 3490145))) (node (node (lf 778273) (lf 954842291477479440) (lf 778273) (lf 778273)) (node (lf 64327672045651) (lf 8855446057362144362542) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461525) (lf 90169885884436) (lf 139104664461525) (lf 139104664461525)) (lf 981891930814890000))) (node (node (node (lf 13221666949) (lf 107213927022636) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1135020364117164056) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709890977949) (lf 1135020364117508174) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761))) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 12550758555) (lf 8855364982673246896156) (lf 12550758555) (lf 12550758555)) (node (lf 16443547845) (lf 8559955857719852957704) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 13153894448) (lf 3359035) (lf 3359035))) (node (node (lf 14429642899) (lf 6862891436130552741904) (lf 14429642899) (lf 14429642899)) (node (lf 8634058124478159274122) (lf 8855401020266358947884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 8707601870102859120652) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 120959567364166) (lf 3457393) (lf 3457393))) (node (node (lf 6509830169) (lf 1008885489422041104) (lf 6509830169) (lf 6509830169)) (node (lf 121510330785941) (lf 1008919572671742006) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623476) (lf 882786895388868628) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 95668450738200))) (node (node (node (lf 7305658333200028598407) (lf 94568939716652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 1135030259721961496) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843423) (lf 1135039055815180400) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 11140464678) (lf 3522841) (lf 3522841))) (node (node (lf 26939175854093) (lf 1080977171206242382) (lf 26939175854093) (lf 26939175854093)) (node (lf 565315) (lf 1008892086491807772) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9002776794681489833992) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 16375513136) (lf 3342663) (lf 3342663))) (node (node (lf 6107127819) (lf 7895981161854204739600) (lf 6107127819) (lf 6107127819)) (node (lf 12322920488879339945998) (lf 963865983540707374) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 1098955282677366796) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391869) (lf 127557442535506) (lf 3391869) (lf 3391869))) (node (node (lf 56628540203047) (lf 783720896249823256) (lf 56628540203047) (lf 56628540203047)) (node (lf 16577650899) (lf 131949449314358) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 7453367392674450538516) (lf 16846250203) (lf 16846250203)) (lf 123158389325848)))) (node (node (node (node (lf 1204359) (lf 878304192388087836) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 1080959575597105176) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 138003542139091) (lf 9298167921729048674362) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484317) (lf 9003056024455457079316) (lf 16980484317) (lf 16980484317))) (node (node (lf 11476770955) (lf 13086818358) (lf 11476770955) (lf 11476770955)) (node (lf 7717969971) (lf 7895990175650529263644) (lf 7717969971) (lf 7717969971)) (node (lf 1925351) (lf 778288) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 8117369126630537445418) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 1080987066810892384) (lf 14161191059) (lf 14161191059)) (node (lf 56630151028807) (lf 1080958476085542956) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726059) (lf 108860778528776) (lf 15906726059) (lf 15906726059)) (node (lf 3424599) (lf 127555295051826) (lf 3424599) (lf 3424599))) (node (node (lf 10537361557) (lf 981863889644208144) (lf 10537361557) (lf 10537361557)) (node (lf 118211795902611) (lf 927837188803641390) (lf 118211795902611) (lf 118211795902611)) (node (lf 9224480056519836713138) (lf 134149814779916) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774698305241579536))) (node (node (node (lf 4630618117) (lf 89620667629596) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 1135009369000722456) (lf 59926672416811) (lf 59926672416811)) (node (lf 68725718605853) (lf 123153356161096) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 1044925280483147812) (lf 8658067569) (lf 8658067569))) (node (node (lf 86321394720907) (lf 927843788759089210) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512784544503578646) (lf 837755297430192156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693637) (lf 7231754255613330292744) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 134151828045866) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670547) (lf 837748699420622864) (lf 117108525670547) (lf 117108525670547)) (node (lf 1477237857281687560) (lf 94566053642284) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 132507057873069) (lf 6567707499954620760076) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195235) (lf 120959433146436) (lf 3195235) (lf 3195235))) (node (node (lf 188431) (lf 1134986279256653840) (lf 188431) (lf 188431)) (node (lf 64327135158293) (lf 9298239972726016966702) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706416615636) (lf 8707601874500905631764) (lf 134706416615636) (lf 134706416615636)) (lf 1080971122617221136))) (node (node (node (lf 4764803079) (lf 954857684640227372) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 1080980466318344216) (lf 11611185293) (lf 11611185293)) (node (lf 139103322218709) (lf 981902374564741206) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293453) (lf 8560181053094384680996) (lf 3293453) (lf 3293453))) (node (node (lf 5301723143) (lf 1135014320964337722) (lf 5301723143) (lf 5301723143)) (node (lf 1532061) (lf 8855392004271011168284) (lf 1532061) (lf 1532061)) (node (lf 7047274567) (lf 6567779555349635563528) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 1062957271447273520) (lf 3506491) (lf 3506491))) (node (node (lf 18143619751945) (lf 7895909104260166680592) (lf 18143619751945) (lf 18143619751945)) (node (lf 7315628107) (lf 981879284820557868) (lf 7315628107) (lf 7315628107)) (node (lf 16175194319) (lf 765688905688498188) (lf 16175194319) (lf 16175194319)) (node (lf 3252619) (lf 8707854103567829532742) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 1134986279257047056) (lf 352291) (lf 352291)) (node (lf 16443482325) (lf 1080980466318344246) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 990873288056373268) (lf 2056315) (lf 2056315)) (lf 102265520603160))) (node (node (node (lf 13745036271621) (lf 1135014320024813612) (lf 13745036271621) (lf 13745036271621)) (node (lf 130853629149350) (lf 6420241642551826022428) (lf 130853629149350) (lf 130853629149350)) (node (lf 1843297) (lf 9127583752) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 107763280150566) (lf 3440925) (lf 3440925))) (node (node (lf 10035172900632860393480) (lf 1135020368882270286) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1614019) (lf 1134992876326813724) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 990866690986606600) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 1098999263142838320) (lf 3457357) (lf 3457357))) (node (node (lf 14698127515) (lf 774698308798349328) (lf 14698127515) (lf 14698127515)) (node (lf 131405532684431) (lf 1135002771930923054) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 8707664920497642422284) (lf 132507124990184) (lf 132507124990184)) (node (lf 3506557) (lf 129757136912476) (lf 3506557) (lf 3506557))) (node (node (lf 15503581351) (lf 927836086473162776) (lf 15503581351) (lf 15503581351)) (node (lf 16577650839) (lf 954865381221662778) (lf 16577650839) (lf 16577650839)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701)) (lf 131954482479128)))) (node (node (node (node (lf 1335435) (lf 927848736091652124) (lf 1335435) (lf 1335435)) (node (lf 96218878664843) (lf 113254932594712) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956933029675210) (lf 1008919572671742024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 765702099828031524) (lf 1007735) (lf 1007735))) (node (node (lf 11476885643) (lf 119859854393398) (lf 11476885643) (lf 11476885643)) (node (lf 133052920774802) (lf 783712105122873372) (lf 133052920774802) (lf 133052920774802)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7453367404769078444074) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 1135030262339436640) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 7822257251347178405932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 115457848393736) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 8560280139982768406578) (lf 3359067) (lf 3359067))) (node (node (lf 10537312397) (lf 1134986279256506384) (lf 10537312397) (lf 10537312397)) (node (lf 120410953375891) (lf 8855392014166615818286) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566579) (lf 9003056020057410568204) (lf 8389566579) (lf 8389566579)) (lf 107212047826960))) (node (node (node (lf 9463472261) (lf 783720904101576748) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 119852807815192) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510321693) (lf 138546787582024) (lf 6510321693) (lf 6510321693)) (node (lf 8657969249) (lf 7305712384087305895972) (lf 8657969249) (lf 8657969249))) (node (node (lf 95117487743109) (lf 963872585778118714) (lf 95117487743109) (lf 95117487743109)) (node (lf 67623924883483) (lf 9297996768450533867548) (lf 67623924883483) (lf 67623924883483)) (node (lf 6778560549) (lf 6051198663690790535176) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 9003056036550084984874) (lf 3391797) (lf 3391797))) (node (node (lf 116558702747794) (lf 981863889643962384) (lf 116558702747794) (lf 116558702747794)) (node (lf 7181295691) (lf 8855364991469339918380) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 8117234002149041668108) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178857) (lf 8707854102468317904964) (lf 3178857) (lf 3178857))) (node (node (lf 1269903) (lf 8855391997673941401616) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 1080966172666970166) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 9002758786880050085908) (lf 8121147479) (lf 8121147479)) (lf 107212048367632))) (node (node (node (lf 10134560903) (lf 1008900880973791267) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 117655797940248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1135030266232520916) (lf 9298167937122211463254) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457297) (lf 115459727441956) (lf 3457297) (lf 3457297))) (node (node (lf 11745239183) (lf 123158389325896) (lf 11745239183) (lf 11745239183)) (node (lf 1417373) (lf 8855401011470265925660) (lf 1417373) (lf 1417373)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 990902974870536240) (lf 3178821) (lf 3178821))) (node (node (lf 1261021641035644936) (lf 702640714760290320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 6241689613) (lf 9298167914032467279916) (lf 6241689613) (lf 6241689613)) (node (lf 16040911055) (lf 9002776796880513089548) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 115462277578826) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 837755296490422296) (lf 1466531) (lf 1466531)) (node (lf 16443416725) (lf 117655797940278) (lf 16443416725) (lf 16443416725)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675)) (lf 113260637044760))) (node (node (node (lf 9740205138888510980100) (lf 878304193596047406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941189365777) (lf 7600833263271384809500) (lf 26941189365777) (lf 26941189365777)) (node (lf 12987084341976450695200) (lf 9396019212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 127554489745446) (lf 3359007) (lf 3359007))) (node (node (lf 79724123619464) (lf 116561319755860) (lf 79724123619464) (lf 79724123619464)) (node (lf 1613893) (lf 7822203208151649861676) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 7305712368694143107080) (lf 16175145191) (lf 16175145191)) (node (lf 3457359) (lf 7305793456577180106802) (lf 3457359) (lf 3457359))) (node (node (lf 14698111115) (lf 783705504831881232) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998018190) (lf 8264979110216524578862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 8117450174931155845132) (lf 1990771) (lf 1990771)) (node (lf 3408255) (lf 134156257230956) (lf 3408255) (lf 3408255))) (node (node (lf 15637733541) (lf 1008900880973791256) (lf 15637733541) (lf 15637733541)) (node (lf 15034138836) (lf 1080966172667084858) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227619420) (lf 9002902902068126203924) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 138549404860440))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774704902311346204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908901) (lf 837765192095219736) (lf 1908901) (lf 1908901)) (node (lf 51133398278219) (lf 8855392020763685584954) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 115458653700116) (lf 16980599029) (lf 16980599029))) (node (node (lf 1138699) (lf 95668451344430) (lf 1138699) (lf 1138699)) (node (lf 1369155862660497452) (lf 774704905868115996) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 942115) (lf 990873288258060308) (lf 942115) (lf 942115)) (node (lf 3178789) (lf 801734195516145706) (lf 3178789) (lf 3178789))) (node (node (lf 1204243) (lf 1008926174237950042) (lf 1204243) (lf 1204243)) (node (lf 125358554259650) (lf 837764092583657516) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742795) (lf 8707664918298619166728) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 8117459203021131530290) (lf 3227987) (lf 3227987))) (node (node (lf 51129237020685) (lf 783705508053106704) (lf 51129237020685) (lf 51129237020685)) (node (lf 102158438020456222141603906) (lf 954858784151896110) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 8117477196528920117260) (lf 16443662547) (lf 16443662547)) (lf 94568939282476))) (node (node (node (lf 1089541) (lf 981891931620196380) (lf 1089541) (lf 1089541)) (node (lf 8633913991695816810658) (lf 8053506072) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1810525) (lf 1135023662652096584) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 8117333094534983532580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946263563) (lf 13087211574) (lf 1946263563) (lf 1946263563)) (node (lf 7852040213) (lf 954848888547098652) (lf 7852040213) (lf 7852040213)) (node (lf 8929278100447367282850) (lf 15570108511) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 8560181056392919564330) (lf 3457325) (lf 3457325))) (node (node (lf 1946329107) (lf 1135039060579942512) (lf 1946329107) (lf 1946329107)) (node (lf 1035945575395639430) (lf 9297996777246626889772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389533805) (lf 8707908112678497615880) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 9003074055346641010738) (lf 3408225) (lf 3408225))) (node (node (lf 270363) (lf 8855274904083629555728) (lf 270363) (lf 270363)) (node (lf 8929206032956583854226) (lf 9298122879135705120814) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566565) (lf 7231862348601457147924) (lf 8389566565) (lf 8389566565)) (lf 927848735286345744))) (node (node (node (lf 11074117765) (lf 94562832187427) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 1008919572671741976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8389369885) (lf 1008919574282502222) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 8707664933691781955620) (lf 3285391) (lf 3285391))) (node (node (lf 774704907479523466) (lf 1008913531397734458) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12550824107) (lf 85769960620060) (lf 12550824107) (lf 12550824107)) (node (lf 16443613413) (lf 7453151213295266594824) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 1098976173398310960) (lf 3424567) (lf 3424567))) (node (node (lf 3691192343) (lf 6346382602065745772560) (lf 3691192343) (lf 3691192343)) (node (lf 981897982089117834) (lf 8855392013067104190508) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399366828) (lf 738667307924226060) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3375473) (lf 111063962566726) (lf 3375473) (lf 3375473))) (node (node (lf 2214830097) (lf 981863891657768976) (lf 2214830097) (lf 2214830097)) (node (lf 14295916693) (lf 131948912115766) (lf 14295916693) (lf 14295916693)) (node (lf 135805928259798) (lf 8707628896098669903892) (lf 135805928259798) (lf 135805928259798)) (lf 94568939094040))) (node (node (node (lf 11208417415) (lf 1080958479508570156) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 1135026961187029016) (lf 25841409253391) (lf 25841409253391)) (node (lf 778331) (lf 1080987063925211232) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 8707908128071660404772) (lf 3424537) (lf 3424537))) (node (node (lf 13892968591) (lf 138551552344136) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 981870488727535644) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 7453250292487068925960) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 14764703792) (lf 3162439) (lf 3162439))) (node (node (lf 1946378251) (lf 774698305577123856) (lf 1946378251) (lf 1946378251)) (node (lf 1695823) (lf 95662343897134) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 990868890009862156) (lf 62129722695729) (lf 62129722695729)) (node (lf 3219847) (lf 8707854105766852788298) (lf 3219847) (lf 3219847))) (node (node (lf 15369281669) (lf 1080949679992307736) (lf 15369281669) (lf 15369281669)) (node (lf 12618104422856248672278) (lf 1080987063388209206) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 8707664924895688933396) (lf 16980599003) (lf 16980599003)) (lf 117660831105048)))) (node (node (node (node (lf 1335429) (lf 89620667088924) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 963865983540641816) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 981886981401952314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 134150351650836) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5033517067) (lf 102265520603190) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 783712101901647900) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 11140849702) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 7453286339975785627690) (lf 3309861) (lf 3309861))) (node (node (lf 10134659219) (lf 119859854639194) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276495052932) (lf 963864884029079596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 9002920932959310135346) (lf 3391829) (lf 3391829))) (node (node (lf 10478164982626875817996) (lf 927820693310455824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438020456222074355730) (lf 1135002771931070510) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 120955675049996) (lf 16846315731) (lf 16846315731)) (lf 878287698908119056))) (node (node (node (lf 4630585349) (lf 1008913529384468508) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1008908577555300376) (lf 1417261) (lf 1417261)) (node (lf 6241869909) (lf 119854821228616) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 882795691481890852) (lf 1958111) (lf 1958111))) (node (node (lf 1946263557) (lf 102265520717882) (lf 1946263557) (lf 1946263557)) (node (lf 169332575600660) (lf 1080949679992520732) (lf 169332575600660) (lf 169332575600660)) (node (lf 7047258181) (lf 1099008059235991647) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 9002920928561263624234) (lf 3506479) (lf 3506479))) (node (node (lf 5704458261) (lf 774698303697911824) (lf 5704458261) (lf 5704458261)) (node (lf 57729259986953) (lf 981879282807144492) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389500973) (lf 6124985642184786214924) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 8117477227315245695044) (lf 3514795) (lf 3514795))) (node (node (lf 221207) (lf 1008885487811231760) (lf 221207) (lf 221207)) (node (lf 51132995624981) (lf 1008901982096457774) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 7748371182666264117268) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1008895936393117712))) (node (node (node (lf 13221798021) (lf 927836092177694764) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 963886874261880856) (lf 11611234445) (lf 11611234445)) (node (lf 139103053766869) (lf 9298167936022699835476) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 8707745998485074772004) (lf 3211529) (lf 3211529))) (node (node (lf 3154255887) (lf 102265521111098) (lf 3154255887) (lf 3154255887)) (node (lf 16845856939) (lf 927827293198991388) (lf 16845856939) (lf 16845856939)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 945863679390810160) (lf 3391803) (lf 3391803))) (node (node (lf 14429642887) (lf 702640711539064848) (lf 14429642887) (lf 14429642887)) (node (lf 6241738821) (lf 963864886311043116) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 9002749775282748817420) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 134704470319301) (lf 1080977167783411766) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693419988264583272) (lf 909808493555744788) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107214061027352))) (node (node (node (lf 1122313) (lf 107213927415852) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 131949449314328) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827035) (lf 666607518017028104) (lf 1827035) (lf 1827035)) (node (lf 3244315) (lf 1098969576328527910) (lf 3244315) (lf 3244315))) (node (node (lf 26939175854089) (lf 1080977173353726030) (lf 26939175854089) (lf 26939175854089)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 801715503818473480) (lf 15503777959) (lf 15503777959)) (node (lf 3490121) (lf 1098993765584617520) (lf 3490121) (lf 3490121))) (node (node (lf 6107389979) (lf 8043555114444149587984) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339913230) (lf 1008901980485500974) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242032) (lf 97865930522636) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3416479) (lf 129756465823826) (lf 3416479) (lf 3416479))) (node (node (lf 10847144907794593103878) (lf 94561624227864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134423) (lf 1135039055815114806) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 107762072190996) (lf 16846250171) (lf 16846250171)) (lf 131948911812632)))) (node (node (node (node (lf 1335431) (lf 89620667236380) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 95665565057048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510733439131) (lf 1080966173204283450) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 9003074038853966594068) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13624254603) (lf 113262784528438) (lf 13624254603) (lf 13624254603)) (node (lf 133603213598867) (lf 8043564128240474112028) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990887) (lf 115455096930352) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 8707664936990316838954) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 43435608825863) (lf 94566053494828) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943819) (lf 8707754990291166740488) (lf 16040943819) (lf 16040943819)) (node (lf 3473751) (lf 129754318340146) (lf 3473751) (lf 3473751))) (node (node (lf 10537361549) (lf 1008885487811084304) (lf 10537361549) (lf 10537361549)) (node (lf 133605361361107) (lf 9298086850338686091310) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 8707854071681992327180) (lf 2007157) (lf 2007157)) (lf 878296495001272336))) (node (node (node (lf 2483200005) (lf 107212853674012) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 113254932742168) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725987057749) (lf 1135030259721961544) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 1062939679261065252) (lf 8658067553) (lf 8658067553))) (node (node (lf 95117487743115) (lf 927848738104918074) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512784544503480342) (lf 8264979100320919928860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 9002956957358282653738) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670533) (lf 79169669234704) (lf 117108525670533) (lf 117108525670533)) (node (lf 1477237857281671176) (lf 1135001672419442732) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 139104396091621) (lf 7231790286609372577804) (lf 139104396091621) (lf 139104396091621)) (node (lf 3228003) (lf 127556503011396) (lf 3228003) (lf 3228003))) (node (node (lf 778263) (lf 8265069165716397735952) (lf 778263) (lf 778263)) (node (lf 64327672045637) (lf 1135002771931463726) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 9002749779680795328532) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 79172890550288))) (node (node (node (lf 2617368583) (lf 963877534184423468) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 116556286296088) (lf 15906218149) (lf 15906218149)) (node (lf 123709890928797) (lf 9298140915524447191126) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375377) (lf 8707755005684329529380) (lf 3375377) (lf 3375377))) (node (node (lf 5301985295) (lf 113262784528456) (lf 5301985295) (lf 5301985295)) (node (lf 2072763) (lf 954848890963263516) (lf 2072763) (lf 2072763)) (node (lf 7047274535) (lf 7231862342004387381256) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 1098986069003108400) (lf 3522875) (lf 3522875))) (node (node (lf 10330320810210796666888) (lf 8043483056850111528976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6241738765) (lf 9298140892434703007788) (lf 6241738765) (lf 6241738765)) (node (lf 16175194287) (lf 6567806579146423091212) (lf 16175194287) (lf 16175194287)) (node (lf 3375481) (lf 9003002008747719229510) (lf 3375481) (lf 3375481))) (node (node (lf 1351843) (lf 774704900767711256) (lf 1351843) (lf 1351843)) (node (lf 14832803989) (lf 1135023662652096566) (lf 14832803989) (lf 14832803989)) (node (lf 8389615731) (lf 1044916484390125588) (lf 8389615731) (lf 8389615731)) (lf 107214866432024))) (node (node (node (lf 40133852209157) (lf 95668450803758) (lf 40133852209157) (lf 40133852209157)) (node (lf 130853629149326) (lf 774704901438930972) (lf 130853629149326) (lf 130853629149326)) (node (lf 1585337444088922204) (lf 1044909887320743944) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3473693) (lf 9002893904764476096550) (lf 3473693) (lf 3473693))) (node (node (lf 10035244966473436872716) (lf 981901280086278228) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1630403) (lf 783720896786710572) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1062924286098276360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359055) (lf 1062977062656868400) (lf 3359055) (lf 3359055))) (node (node (lf 12550627475) (lf 9297933711458680799248) (lf 12550627475) (lf 12550627475)) (node (lf 1071978770998051014) (lf 837765193034842158) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175186156) (lf 9002812825677532119052) (lf 16175186156) (lf 16175186156)) (node (lf 3539325) (lf 134155183489116) (lf 3539325) (lf 3539325))) (node (node (lf 1035923583015338118) (lf 954857684640038936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798001593970114710) (lf 963872580610621498) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 9002893894868871446548) (lf 68727732019293) (lf 68727732019293)) (lf 10939727896)))) (node (node (node (node (lf 1597579) (lf 954870333855924252) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 116553870131224) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191345281055680184474) (lf 113257751363656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 6567806592340562624548) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 123156241842230) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 9297942725255005323292) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925315) (lf 13288333382) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 107763548586026) (lf 3195179) (lf 3195179))) (node (node (lf 14161436819) (lf 1135030264486920288) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821732469624815622) (lf 7896044227642150830124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 120955406614536) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 8707854092572713254962) (lf 3391835) (lf 3391835))) (node (node (lf 121506572181645) (lf 837748700360425488) (lf 121506572181645) (lf 121506572181645)) (node (lf 133605092909203) (lf 954858786567913518) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 9003074034455920082956) (lf 68727597867093) (lf 68727597867093)) (lf 837759150552727568))) (node (node (node (lf 10000343173) (lf 94568939175980) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 123151745351704) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725987057693) (lf 8855392031758801862734) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 7453286336677250744356) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 963877535123947578) (lf 95118293082253) (lf 95118293082253)) (node (lf 11584834533905444192282) (lf 954848888547246108) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906709733) (lf 6272559592575707807752) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 9003074050948594499626) (lf 3424565) (lf 3424565))) (node (node (lf 116558232961156) (lf 1008885487810838544) (lf 116558232961156) (lf 116558232961156)) (node (lf 50033081278475) (lf 927836089292013612) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298240007368016167084) (lf 8559955859918876213260) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211625) (lf 9003002007648207601732) (lf 3211625) (lf 3211625))) (node (node (lf 1826971) (lf 954842293893496848) (lf 1826971) (lf 1826971)) (node (lf 12544308438262509764628) (lf 102262634922038) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 6567806583544469602324) (lf 8121147447) (lf 8121147447)) (lf 1134996725959720976))) (node (node (node (lf 11208302727) (lf 1008900885470511148) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1135024762163740696) (lf 1433647) (lf 1433647)) (node (lf 1135030266232520860) (lf 1080981566367072342) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490065) (lf 120957285662756) (lf 3490065) (lf 3490065))) (node (node (lf 13892722831) (lf 131954482479176) (lf 13892722831) (lf 13892722831)) (node (lf 2072749) (lf 963856090218020892) (lf 2072749) (lf 2072749)) (node (lf 16040927463) (lf 8707601867903835865096) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 1044946171204288560) (lf 3195205) (lf 3195205))) (node (node (lf 1261025489527685128) (lf 9297861653864642740240) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7315431437) (lf 1080958476622889004) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 801717702841729036) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 120959835799626) (lf 3473785) (lf 3473785))) (node (node (lf 1351717) (lf 85766739034136) (lf 1351717) (lf 1351717)) (node (lf 121510330671253) (lf 1135024762163740726) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 7305712375291212873748) (lf 8255135803) (lf 8255135803)) (lf 113262784528408))) (node (node (node (lf 9740205143286557491204) (lf 107214061240366) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62125695688749) (lf 7822194192156302082076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1585337444088922144) (lf 1062926485121654796) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408159) (lf 129753513033766) (lf 3408159) (lf 3408159))) (node (node (lf 79724123619464) (lf 1135023667417153620) (lf 79724123619464) (lf 79724123619464)) (node (lf 5704851525) (lf 7895990184446622285868) (lf 5704851525) (lf 5704851525)) (node (lf 16175145189) (lf 7453286321284087955464) (lf 16175145189) (lf 16175145189)) (node (lf 3490127) (lf 107764085456946) (lf 3490127) (lf 3490127))) (node (node (lf 14698373275) (lf 7600842263873569800208) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092016033906830) (lf 8855274920576303972398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 8707745985290935238668) (lf 7852679251) (lf 7852679251)) (node (lf 3441023) (lf 9003002015344788996178) (lf 3441023) (lf 3441023))) (node (node (lf 1368201) (lf 1080958476085461016) (lf 1368201) (lf 1368201)) (node (lf 1753300) (lf 102262635036730) (lf 1753300) (lf 1753300)) (node (lf 14020102025499227553884) (lf 111060607123476) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 138546787147800))))))
set_option maxRecDepth 524288 in
private def p32406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec38946f78ef61bda366c77b0d991b0e3bd86c28bc31d542f041718eaa05c2378c7550de11ad63aa86b48d671d9c35946838eca1a0a31fc7650c7d1c0e3b287028c4f1e0c31347398efa189a39bc7810c4d1cd63bf86268e671de431345e18ed21782244c73709111a1639a84888d071ccc24446818e76122233ec739091106e634181b88ce71a140dc466f8d0206e2324c67d037105c63378170800f192400346458c8a001a31fc63f000d11f60e4846508fa1c9c3b7867302d206343b685dd0bfa1c943bd86cd054a0b0a15fc2e5057d0b0e17282c2858b0b94162441188ce10421f3c46907cd0fa623483e886d711ac1b5436f88d60dba1c6c2f3071941a6232847a88ef119423b447988ca11e2187c2f5061d413e237904e861b0bd4186414388de050a819c2fb206540760eb901ca00b073c8024fe385f23f8a7ebc2e51fad3fce17c8ff29f9b0bbc7e6430b85ea0c2a7f0c46f1fc13e760248f969f23130c7ce445388a63e4234dc4d10d353e860268fa086ff11cc1bf422583b60892114c1db0451089e0ed8226883b11bc20e430985ea0c22183c2f5060d0d3617c834c868f0be41a3434585f20d127c4c1dd1f110de6239837886ef11cc1bb437d88e60df21d0c2fb074107de0ec81f68457076c115429983ba0a6214ec1dd05390e8e17d83a2864f0bdc19343f788e20fda14dc1dd05350a7e0ee829e845b076c116432985ee0ca2192c2f706490c8e17b832286930be41a4434b85f20d2a1d3c2fb074d10962378424884311bc210441f88de107a211c46f084512062368480a0630bec818502983b640a27e8c1dd1fa1419e024869ea0cb13042d850638aae15e2830c15b20bf1ca4333c75d0ccd41762ab8276882f105c0e1467f8cfe06e282dc0390609416624b85b08e331cbc38c46c78eba1b1a82bc063038541562ab8574a0a70f5c09e430f89920c3a828c5330a6e129a827c17d0285413607280e100490c161768304874b0bec1d2504b81ba3eb2824c1690319411e0be904581b2070a821c63b087240e4820c1c9207f1cc40c6867b8db619ea23fc46508fd0c36021830ca07b154c2a884a6a0771ca43adc75d0eb540e623281c9087211ea1d2c593074940de76b8ddb07663bba1d2c11f074940d60558942a06704541d3503188de11c41d044ed89da13a4318502f85f604541d2502d85f60e923a0c7410ca31c8c328502b85ee138c19250298a3e028411550278c6616842fe41e983ae133c0f4502584ea361e2af855b094d08660ea8089043135fe4f48943015228026bccd791afe35f41a88d969aff35e46c3834f1afd362619884af0609361e1aa8d799b12361c1ad8d78a0470d5c1a98f3ca043075c12a901c8dc71c8c371501f899e16c280ec04703d1406e1ee813d05c216ca80cc4c70c2216c280bc613202b0f542d945f3892a125c2f95013891a123c2f9501182660632807c54d05d20a040678268a01b18d42ed8527086217fc2b7900b8eda1dbc3a4500981ba0402803c54d0a5215ba802c4650c7a11f2801c69d0d0d400604782169fff14ac2938b5c81ff037c07f44b3896612ec25b8f448967393c2598e509ffb3ff479c84b91ef93ff625984b51e750ad617382b48c9f193c36f4ffb85ee019407383289ff311c40a7802502e6070a354c77b0d51062e232847d03163fde3938ff58ede19ca2f2c5e50bc6129a065c0dd0205031e063800b01953fce04b83489fe33bac1a88eda9fdf3fbc79c8fe51e593fbe7f7835306a2364a7f7cf6306be36127f6c51b06920d1400e85e9094d3fae6868fe99a460d4468d4fe782d6103a7f2c35906a235ea1bdc47301ce0dea7f1c09706953f862f4839708413f7e6868d2306be32da7eecfdd1e720d746c94fdd86b60d846bd4fdb9b1e3dd41af8f349fb312fc28985408e5b1cbc3964fd78bbe05bc1614fd58bde15443184fd388de17c4318430b809a0c2a7e8c593023e0a727e7c0dd01f93f3626e8059063d3f2e0f08fc980fa1a24327c7670c9d3f1e2ab85769f8b068c0644fc38e261dec3314fc18c821b727dfc6150a853ef611881e09f770b340e14fb98ae618c27dbc1490b7a057c7dac5d11f6719ac39787609f630f7409e4faf8aaa15da7d6c55704f13eae17381470b7e0adc2e88fa98d861dec3ab41438bce108209ec143001a04f27d3c09501813e8e17c8fa29f4b1c2409c4fa38a3e02841a447098222043c0e146938e121a4a1bdc56106f53d0e0a781c28dd711cc1bd469b898a133c7a1464b8c961a6a373c7230dd5190632086e68e131d9439e46f58e9e1bd234ec7650d39191e32387088e7f135418e46438c861cfa374c6430dd13e8617a83db06113e7e17a84d106151a7e17a84c306151a5634a87670d3d3e761ed8f9b85ea0c327ccc7650d253e5e17a830a8d431d543504f9583ae07a232ec72b0a8f1d3c32e414f829a053c01245438a8e12342a14f9388de037c06d80250732108420f851b06913e462f3817508413e3e29780ad06c53e362bb84bf0af13e2e366877b0ed53e26089829c9d17020404180248b73087413b45b38b72123c2d94e1d9ab635541218e8a9ab708fc11e82311ab5351e6a38e37047638727c3ce6b1c7209046a741e183a207827c2c06300ce070a659c045028100c60188cb3005200b46964cb3806232f40198cb0806300ac01880371965) (ReplayFast.packedGroup 6 0x1c9c30e81af0d8e3fd439d82d30326180c58b82a505691de6576877905a62a1a8b7cc7f22de45f42238abb13d22ac422081cb028e0a4456b83f915be2b1c2e08079056a057c8bfc66b0d9145f631a917d157627a455885270bba072c0a385ff0ee2199c0af8079158d45f631a81c70a4e02ac8528a33177e04a40a3917ba14e064a8bcc12922ef0a448bac5dd02d20b0c897818ca2e70a8c67c516fa2de45c621d844715d945be31a9171039e40148b787290e4e2efc55d86c71fea1cec29380ab21b2180c0c9818f0c3a0a940d782b4a2e318d45768c13038e149c05590a4a2df1774640c527213531fe2fa89d115e2071c055844722de305c8b88c6705a6031c2a18b5f0a5e320463f8d6b14de2fb409481470326350433a8671027a199c0ab80ef0c92365c224816b18c545c64e88af1088e02ac0e3877f0e4e3fd40c9812914dd45be22380ab038e05a42ee818f0ce21b34161829117d945b631b847ca2d716442105169807e02128b3c67d010945961b691638dfa1caa8b0c2911fad457e14882c2a2bb10dc0e69154a2a3052c8a8515b8d7a19928acc1130531455e14082831605455683491539fb617f28a8c46905ca1704148914f856a45363658626a29703440678b948e0328045a78b35167e072c0a4807901a21c0284dc637213545260f98278a28f413413c514585f60be420f514381ce09e2896c211201e44b416251418b820ad289fc015027144f683b81888e03057c3809078a277437c37d47018cda1c0289cc6730e0144de8698156a26b17742ed8c0ea26719ec0c7513185060b4c5ad512f8cf21b52896c6cf0d5542960b485dd214a063a895c1612253434c07a512782ae41dc0c951258cce19ba3bcc529050618dc80290d90e56187c3bc51238bb6271a890c05309ae001a88fc045018111f621f847ca23b0a6c14c811b1fc1086e10d906d81ce41b285dc1272175446e1298fc6a233028411451179fb641a288ac1bd0205444e0218308a22314ec2bb510f9fea063a886c0d902013fc67f88ecca21701042658f94a2131c7c393510781a203da875c52721d53fe605d8ff8a20b01bc0af5103828e057a880c71f0df1417e23f905f02c143fe2d98594a1fb359c6b0834f1ac53b561a98ed4a1f7170c31850f9867643de2a7836ca1eb163431850f38a9e09a2878c04b1f2943be3218688a1db01840424edd9dba0d741ab8eca9dbb3b441a98edca1d7033c2a68752a1d305a42ee82c4a1cf145411350e58aae03742bc90e50205356611e8d58a1cb080c7d650e384220b12870c4810346402286fc71507d103e603c80f8a1bb073c03c90db88fe417c0af50d98c7a3f9c80250cb8152432a86bc0490611435613982790ab608aa869c6670cb543460b4818f219f3fd43938478a19b1a4437250cb8506033c10880f7201e43263548656a18f0bfc862c33b1e59430e2ef833b081d430604180bd020942fe06b836ea17b17c421250bb82ca063285cc25b020942de29c84a6a16b02f405b8024a1670954858c205020942162a59084a15f35246ac82311ac942b602280c2a15717ac0bb829705a142a61a48feea11f149c31a844702d6176c19d85ff211e103a853c6750cce056a852c5ff0cf719ec3bb50a381be040a850c2431ab1427e0a281c2a13b18dc21d852f21373f9c834509989920c1a84bc459090142560ba8422a127152c1b65091876a3cca847c6ef0ee942260e49088a0eb41d42b750718bba1d942a682110e8e1aa4366907104d1423606f8100a117037413b5089a00a3fdc0c7505d81ba4172843c61920d14216068836ca10705a40c75081807a41fe04b80c8a0fb063c83dcff720d141e62a5831306dd41de7fa8664a0eb41bc23f507386760c4c7a3507183620b12837c72d0ea1198633080f8a0db158413b506b89860c1a823c5470ced408e32386e0a00f0d4c7255001a01617fa7f6c73b0e713f9e2ff8fdb8e761c9a7e5c7330e4919f602d805d0385001e003867c9f7b02ac2938635038e1d4e07b856f0cc319843a94f938aaa0df26c4c0d101f11e0e2aa85788f0338bc25c8e388eff18dc21f90688efb0ec46e6477b997a0ed467047798e9a15ba3b7c55704e91db636682c28ed303647c9418b8392062a3b3c02d1f9511ee31d847a8ecb18d4803475d9fba3f6a3aac46f208d1d3e1ac90228e7f00bc6c4472f8a1a4002391c4671fcd1c86177873e8db70be47f6434189623ef2134c2e904d108560ea8214842f075410b42f185e20d0218cc2ef06310c7e177831e856f0b9c15b41f183a607c20f7c1d303dd0ae617382b885670b9c15942b185ce0ac2160c2e50581084e0ea821287170bcc1c5431b85de0c6a18ec2ef06390c861778320870f0bcc1c3438f85e60e3a1c4c2f30711103e233840e86db11ac1b646738db619ca36bc6db0dad1b2e36d86ca8cdb1b6c33646618db619820dcc72f03711c4639787108cf31cbc33c46ff8e5e1bfa377c72f0e41197e397865e8db31cbc377466b8e5e19aa35cc6d90d711a4636c86908ca71b6432940078e46001a32ac7230ca91c2e391870a8e9b1d3c3a646fd8e9e1bf2356c74f0d591a9e3a786a68d7f1d7435f47158eba1c5239dc76f0ed91c7e3b7871e8e1f1dbc38746f38ede1bca367c76f0d9d1af63b786bc8d471dbc35147338ef61cca324c77b0c911c763bd871c8e27)) (q (ReplayFast.packedGroup 6 0x162bf824303c21a1c381864106960d242028367071a0e1c00283e5064e1c846fc4f0f85463782676ccbd19a2123c151829d1981022e006808b19da0a9c720c2a51c810c7626a832f00aa0c726bbc2a51c8d33b6247829c83e3135c0f8408b891e00340458d4f053a0a846bb44fb89aa0cbc27d408b891e00340458e6b05420a74793408b891e12a4013800d0116338410cc2430542342414f82bb058e0864676408b891e1234254848b1cca042c013800d001600240e8824303c21a1c38182a101160154925832707ca0e24202834b06b23c3a925c29d1e153c3e14e8f0e81171c0c3208027001a0bcc31f808b053a002c0048f0f06960d24202836707120f941938f0b0e430cbc3905003891e12a4013800d1b8a400c734800d2495400e006848f054e0a9414e8e449b8b384c70a8db31a7e090c1518de5053e0aec1638dc5043314240f090030431492e150829d1e4932d6019802d196949260f782890d6a1a5a923c0450282491600d80c8a067104c81952438eae1742920c01b018948fe2898544a47b1d6c2e9464b8c961b9291dcf9903dd48e600980c4a40300f49005237801a006c061523580360a62919c261050d1d4e2938752a463127414d522f84860782916c07d0e8213e2915c4d509f1193e01783050c9e01f2914c3c52059489e1e08422a44b12542a25207844e481c11252238d8e19ba910c4950a79487e37e8716a43b05248ce921b9f66056a90cc5131fe5485e263860f0b5d485602a807ea42712742d845238a461a0a908c29b0532125c00a81f6a41f147c050822ca41b159c27c520b88d6035c0dc470b8e161a3a904c4ef00d607da903c495240b004c0fb52038a263f8a900c08523ff004c06151fd809a0f7c18451fb87d60c9a18cc4d5063147e62098fe2a3ef0fac8fac061064d47ce2668306a3e319ac0ad51ef87a60c3a8f6c5130a7947ae26191da9f2301347c851e9809e13447cd51e78b120a6a12cc4cb04b240728f2c4c10b6932ce0cf8cb2a3c70254112431f865e135402a831ea05f0fac81751e18b02477e086838aa3bb045409f430d899a0f6418651db80863e5a898c54d2261476617285dd0e65433686681e0a3af125c192839ea3ab076c0ec8274873f0e7c1fb50f58b2243d28e9c5bf05220aca8e8c5dd0bfd16e6012904d0b71473e05581c7031d47362668f9ca39716ac2d68d86a39309dc13c821f03ea129a87bc0d721ed454e2de814907d11dfe21585db0c6e07248a9877ea2cb073c068916508fd471e0bf85f10841455631b9154a38b073403c905e82cf036406d8024814f029c0b3818ea38705a42ee82c2a38318dc2159068a20f073c88351bf839e11fa8dec5c102960ada8ddc2d521a946e621f818ea36f05242de83e6a36b1b1c36850a5888e42928d9c6cf0e7146c67ed8602a35f11fc71a86cb0e6146b61e283f6a357025406451a9a3523ffc5ac4e35828e16fc15b4d4b9a96090c1208e349a9735a411f8d4a9b37399c77b823d1b3546a67ff852f18d1469e59889fd16b22c4c27b8faaa34b14a430151a3885627aa8d0c5db2135467e0e6815ea33b16f42e6519b828e05245874f2f828e463a08ecd790e9e3cbc1af8f668233047408c81c2a333177484e51978a56149c5b1519587221002574c43b087a10a4574519387de0f8a8c8caf101622d7a8c7c63b21b7073486d518d8012004c06445ef8bd617bc7c684a6a20701e4881518b8c7a14a42ed842b0bfd46262b080e706f945060a59140a30f02548c2c515045146061148099012a04028b5c5890b6944b62ef912ca2af071c31a80ab21d5450e05581c722471dfc890c65d01ed44760a585c103721b2415a4779807a0302076c16905ca071c3bc818901da03c43ddc66f0cce055a3bcc6750ce2199c32480ef02ad1c063dd8179053102be05787010ef1436626385b083e3014c0f84d9784a2150a683c561228531fe03c815e8f773f448b5829a8e030b5438082dd0a4e17d42a18eea8a3b147411547018a4e17d414187bb084e10ec220843105ba150c5928b5b22ae2d245aa911d162e28041fc82910e022cd42b080e700f209e40ff8d068f770a0c31a85f50f760b742a18b250bba17fc58b876b05221b347eb8b55089a3dd23ddc28305ba2c945ad85dd21b11de605782d50ef2109c21d848118cd1de660b87790bea0b742a18b5f0a5e2fb414885dd14de051c3dd85ff0c02186c2d482b518a21b1422b86cf1e3e3f5c88e8c628f771dac3668fd718c61ede22684808ef3305c2ee8c67039e427416e8b5e815f17d463f86350ef225742938447230226a405789cd05a6031c2a189750162365c4a18129038a064c6a08679027a1dd422491230bfd02be4ae84470a4e1edc3dd86350392422484d87290e4e1cac30e861f0bae176433386c71fea1cec3a6856d0c06169c4cd8943217604a40a3819302ae0adc05780a72241460e0c681af02ad460622385270c6a17740b485ff0ed61b341618291133545be09481c5031942260e4877e8ef331fc31a85f522de1de416980c70a8642241418a870a4e02ac0e38a010252350409e84471b2e064c33c84490eea2d548bec5db0bfd42268448a870a4e02b46b550898a4e02ac6b54779a2e242243bc5131850215ba844d1710bea149c055908905a6031c2a18d6aa113071c31a82832262401486c90890e52) (ReplayFast.packedGroup 6 0x41410281f90ad6133c2a48fdd084e178498c931d12c2258c49782e90b7e3df42d285a112d625dc22a844f05ae25c44b7896508ca073483485df1f954c7627b931b85022bea98cc97525f30a0458145e1899e1344247825f0ac24be498a85a1262e258c4bb82d712ca0a6c1488f1689131784244531592ea280458b8b3f262a051c23582e105ae2a1c97d8b24a62f364c0788d229fbb13447ee8f74a62b2d8c0578974a60b4c140f3820503f24c4e246848b261e4c468518562a61f1234974929b012a0b54064530d969616845a45305899e4bf494c9303261a4c144bb530d899e4a64981930d16c613dc59b530d8b4202ba985c19d02724c2600d80c0a60f014c32753058b4225d2981c4cf1ef94c06094917b838a45ea97fc61725fb068c0634f6788620cec7b352fb825203b297ccf451d0a367c69580f125b54996932847ea5ef04bc53f52f5891a122c96e80fd08e603742b152f387aa100a92dd25b08fd4bc62df85d0a4b71ca42df925aa5df40ec23f52ed8c7216fc975c56d0ba21d6c3a552e981ba09ca973c72b25cb1d342b652e3812a0312923c19f248d4b860098084a5bf16a42d28b62a5bb06f407e52db805e0cc4326c05324da193403e52d980c20c92955c73320631d5c2e64769837a1da2660d031198116e68ea85b8a393361c8e4511d88d2447282fc1cd20bd17be31585eea29303948a44ccb8c66332a906c4ab2419468621591a09b37352c6cd51a58c6a46928dcc1c92371457631b915ca207072c881529783924aaa802c1cf200948be2169296806700cc917505b895e416a905c2e9241543e606b90f8a18705bc861447b88ca11ea3b2c27f0ec9022611d8088a05f00b410c4cb5807632d21cfc5c3073d1cfe1e3902e8e5f0bb439f41d583aa1cba8c3c253230d3e4e06f8f9288a711bc22952d79d62098473e52d5837a0402969c4d509ae39e2968c00f002240f2967c04920fd02260448509042d4b36209834aa597012c0d08140a59300fc09f52c789be138431852bf88a24afa962c5bf05694b0e04a809104ed4b06834916306dd4afe1c892bd82ea108295dc62d0c56165481e52b98932124428041a5837606928ebc015029a475a95bc4e706494ab603281c29a2b036c0e14d0b9a163454956832f1e6d345668a8d0c9a174adc68a8d0aa56f4ab479452b58656394a959cf5306563dea958ce851f064abe26b81ee9e173c2c787c2a1054e3c62785cf0f1c1d37f678582a3054237f2785cddf054e3c2a792d2af1e4a0a9c6f252af85460a8470a52ad86620cb47a74d159a420cac68a447388e6037c0e152ab885a41a2954c7e50fce129a953c9e9025e2b5a952c1cb039a2732156c29105594a8e2bc820d0aa607da950c2590af5448611f82311c1a461c6e14e099c12397c1538f76a00b0a04067912120094a7e29486350add4a76068854b06dd4a6e04a822aa53318ac30b529782d64a4a94ac1c903194a4e0e4818ea52318ec8ce505b8656416a947c75b0b994a362c4829ca51716242d852898e261d5a7d8c19f1f614a1e26785b4a50b1b9c347511f833a447a941c4d11f3919367cc864ca4fb011493e5281893a123c2a24ced812a33b293fc045022649f60ce8138a4f7025411452798ca61bb293bc29d05a149d62148c64a0630f1481852738b4a314a938c113027149be01984b1047a0782936c4d700a607ba935c515045549a617983b10e7d44e689c836ca3e347c4360430f809a0c3a933c5150a7d41be837856ea4cb40ec2e85263a0c241a292bc25524ad48962459224a4c313247ce525f899249761e983069f3f162414f40d5809e3e7a069c0d301aa18fa92dc75b0ba1496639d85faa4af133c80e525588da11c4200525394da168453549e393c6494c530843f14cd494e216843514d943ce06b90f2a4a3177c8d99160a49f025428a854305ae08aa926c26103dd40c62c39030a453095c26590f0a1fb18dc3014edd9dba43f26e7cd331b9e0d4c6e651a388761734801d03b20d1332e23284370b3e11ec663d03b0b99278e4f191a313c9330608c9228804f010c0278cdb20060a9c0134cbf80b207ba013d0030086013c0268cbd001601340218cc1197e493480184bb0afe1c841d4802703c21a1c381838d080a0d2c663840719954936085804d0086332265fc22f046e33b465f514f8b7e453a665c3d3199533066609002a4971b3c1614cc1801a01340278043249632f666082a3054a32f2660ccc1054e3352925c49d0539400e0218d249b8b1454676c2c704551dee30a841a8e4301ec18346558bce107220dc51504a215121b3c5150a81086625881e08167144c1a4407b8092010c027804d004e003400580090952123c26684c9098600141b383b500f634ac3bd8219197501ee004800b001a009c1b3807b076a365203dc009001600340138367076a3994004800b001a009c1b383b51efa0024005800d004e0d9c254824303c21a3c3288655076a106c097813300f6000c059441b81e23bb21b3c48f095237146768d3b0e423834707848d0952122c6d683671bfd0eb60ba842486cf0d2c1a4824303c21a1c3208367063a0eb46fc846f064e0dcc704841b07e6070a390c3591c19022e1518de6800b009c006800b0012400c0458ced1a76123c0028e171b6a0a8c14e8de6800b1234254848b1b5a383c00283591bfd))) (q (q (ReplayFast.packedGroup 6 0x1344245862f0902109c0fc93390ac22e2c685837506e24cec0e1816303364d2c7f5899912b6051c0e281290162429c0c7534b928209f450a4feb80f23faa99dc06907e60c9a5c5c9b104fa2e2a99cc481091a122c2b1933918724d2c61d82e126754d2e29793329eab0c4c7aa5349839a11e4394866702b604a45788fbb155d4d1e0a78400a67b01d426884c5262a07e40a9933ca68b1afc33a533d89164cf44e589d112824d0e4cc8fbb839a3eea99ec27d267a2ecc5b88a15175a2e2c31d9341828e437299ec3291a1630e46198bc71482073c7ddc5bf028e18ec99e43299f760ca299ec47f0e524b8633386c70eb64cf27fdc5dd22a11936015864c8653158431783291ff6004c970533da58a056c15285cca66b159c79c531580ea07e40a9827f0506131426784d109164c5499e897d130e24c44bc863909ee4cd40a385bf0ba226243ab82d70d8625ec99fc29125894cf626284cf09a212342b0933d098a134424593398ac24ce299ec62b13664cd44da82e10c2e4cee2258345018e3fba99ac5290b421b9c6958e8525b63d1298ac27f05064cd44be8987126225e44c1863909ee16fc98a53358506158499a89372673342c7dd8322a66b0a0c31584011f76342c99a82e10c2e414c4a7933782524cc27ddc5610c5e0fcc95b801301ca3eea99ac9b3136a14a4999c5a11ef94cc670685671c154cbe09785a51c2a159c70b532d825e169415746e78a5216847c140758dce01d4037932b93fe4ca658a8b5f028e1524991815f02ba467c0e2812f16b22a145a382e105aa2d8459183f90c6617748a88b4ca64716fc331866b0d861d8415a829116460b5c5b092ff8c6616842e640758dce01d499184c116be054c4b9932925fe3992994cd4901e2336a991c20d13fe4c8c5af53278c764c960e6847ea6472c540f58e350d9219ac599910302a625ca70cc2a51c314c2e0cb80c09f9b011498546e78dce082c7e653058a4e2a227e6c6e700ea08040a984c126223f349828e62a6430a0488189eca63724bc4b89315839a4992989c28100f227b2984c1c502524872982c4c3091a122c10a8e4b25ea158c1b883511cb54bd631785612056004c07292e180d23eee86a8fbb04e53f364b38e6519b616840788b371d46352275ec00919bd1b9e03a8ce68d2b1a540f746998d321b9c7e64e539ca607ba72bc527166d339e6738e629ca71a5c35a82849bcb0f4c86b4d0f80d60c9266fc093032e0322077ce6701de337a673c5671cc132b6497869b850227b22b5caf70502258a298c00b25c1141698d8966842b336c725832d1ca5079e02a864e82a712342459304824b0b3404e90d481df0cbc72b40758a6201d426784c5091a122c5af820503ce4c144ff8b15028e123c4b9821502a603bc5ac863b024a463a10ac9ff12e64c5499041539b3a03c469440ef8c564c9203ac56b0a6203bc03a40f38c5e0a7414d82c9022e070a077c20503ce07e498992f480eb079c10284c5099e134403a8d291a1e123c077835f197103be9859309199a0a946824075a62215a403a892f13de0a0407780f30b7e27b42b089f5099e18ac2a485d10ec21cb437f847f06da27f40a985a50b4227dc4b78a0282a70d4434d4075a622079c2b484c5099e123c03a8125a6461d843ab87590e5a19ac36186bd024a0abc2d285a102a603cc0e2894705c225da0a9c47f02b605240a38b0f16260fe4586412582a604a409280f112c6251c10a92c4824b048c6ce8ce70b420a9414d92c505ae2c6203ac4c5091e152498593090a0a0494246927b0ad2131426793230ec21d5c33586c300ea0a044b181471f564b140ad8261054a3af203ac07512c1049626285050a92097c2b081248a0b03cc0aa81c512c637944a3821585220b544b241258ad24c8c3b0866b0dfe01d43ca879112c60a144b481471f561ac40ad80531f3200ac09281ef01a613741b74075a6461d84335875700f201c403a8b090d861314267848d09520b9c2df81471f56056c96281d3025e049415282910d3632b417683050e661b74282869d0c7e08540438ebd01820b5411553238ba216fc4b18079161149260d0813ca48f02541394fe382523a76830847e9cef0c4c1f44d7385ae0a7a673cd9d1a7e0a946b947458b7e173235bc15b035e0622298c56b0ace133c268848d095218ac0fc820503ce2d7c4ff924901d64bd414686b90e8a1adc69285a50b422d1c5b085310c2e0b5c2838509089e4a6c7f18ce68d6f159c14686b90e8a1d0c35b86e3091a12a43158e770b4a16845a3872f16c214c430b82d70a0e1424227929b1fc63a7273bc567091a12a473b83310e5e13e41ad83a9025e135c74192471b7949262b389ff162a133c26892492642159c3158f2f16b24c8c992c5a50b422d1c4b78b60a64732ec1af8d12a6432c544ff848f25fe4c2c9848cd11a1204a4148931f950a0b5459152498ace25cc98a89fe9d470b840634e779cee135c029924904be098493d8ea2a62b01e4599456b8ad64c5297fc62b0b424bfc5b0531d8c5e06747d25315898a3de2972d2e50ebd4c2614d829d05aa4c22988d3190ac24c5297ad2f50bc3070407e456b8ad617842458205091a4c160659310a607037c2b14fdd865e0cc479547418e8201f22f0c5e112e6081498b496f88aa185a2f0cb5f099e4bf494c93030b422d822b5c205260a) (ReplayFast.packedGroup 6 0x37241188db6a5d718e4975532189ee4eb2724c331065e392298bccdb1c960cc47304d23825206423afc4f726250cde92391bb0191017e02f922a80eb4e446914033866e01d411e8231047e00cc0ef862f262e4c8406e932b03fe04940e1875f1b254d1e38481508ebf07fc04184930922491c3af9346a657077c9ca5321866e01d411e8231047e12349d18d92a63b011498e531b85420ac298bc20b02a54c4e31e92e708fd4ac62208602a24b04a40b48e7da24a056a19bce7d00de0cdc995523d8236070a7a7c0df1e9d0cde19b8d83006639f4105808300ea077c3af4fb39f66057a19bce7d041600cc041807503be0cdc3afd35f09010cde73e806f00ea15247a889fd140227bc31e84f70b7e17443b0875f0e5a1b643a68477066e0d6c2b64f519ea2481658b8b5b23bf051c8cac63d21b53d4631c84f71ea22c4c2df81470ba21d843ab866b0d86057415082b49ea3073423f905f0e520a9c91e4f4f8126025c239933b06f13ac62938b509cff46542014e7d82a600ca739c3c707ed0c8626e832083ab09840ea4d83966227cc59a8fbb161135be016902f065e01547e44d51891a122c106826d240a08a265cc63b196b057c7d985cc80bf1cf47cc8cbe806701d498d805f006515a624281e0806701d498d8033273d121634580898d6a0a1a019c03300bf08f411f8d92806700cc10584a90066130c65a81e10d161ad4343805f0ad2130427880890ac2141498c93130ad612042df85d10ec21d5c33586c3264224bc0a392c5051e3c2c0f7c3d724910226261848d0916158c12f8285011203c47ef408984be32dc2618d7b098236543818f99091e122c1008d5100a607bc24284dd1b0640ac191801507ca0fac14e8d8d1ade0ec48ef405f8066082c2548033098632d40f0868b0d6a12342458d23262e3ce44b38285065a097c7a8856306e23fba019c4a9197239cc73f80330d0e1a747cc85670a6212347a7856104523ac404482611cfa0d7c02f93511e6d3d3e246848b0ac64b6412f8f4f01123ac41368cbf1cf939fe2b38d909ce73de465c848f1b2649bc3438f991cfe13dc9cb84cd00860214028801500be0a744ba8281255e4ac41518e72a72f122c79c93a525b20dc41a98f629cff364c93786871f3232e429889670a0a0a042b0939700860214028805f255e39fa9cbc48d215132e60ef84a9041a4eac2b4856719721a1c345869d0d6a36449d793970a094ebe12f826d050a02240788ce8a75b18e47d553aba62e3de44b384f712e948ee91d8686a753005404253a7862e0c540f753a59e723de41958f5099730784019802d1971437e0a5831321bd4e8607982d0a63701d424693a126354e8e93d8eb2a74308c411f80c705aa4a6c759531ba6364e7e4b98b3313fe4e4e03c9328a637123c9c9823f0ad2159c06382d505c2067497e919705364c6c2b0850509024c4a9cec29112c94c6e2468ff31e1613047b983551ec14c4e2b585bf26360a0498989ed1e5e2c02425c84b1652259c5848b3705ce4e6e2df814701194e664f98e3516114e5e1068d2103d64c4c2b593191f5624ba9cac20d04da3aca9c9c0c705aa123c14d819d1c1a0a8478b4d279a4e3d041968f58a7233ce41968f50a71f073c23f938d8cba03d265fc4dd197d4e2e36182b69b7336e41518dbca7131acc34481e09eab10c47aa4d098c664de265ec1df197a33441508d08a70f3fac21153858ce21c748615383826606429c0d365032306440d38192a6cb168431a86750cf21d6c3ba90270c0618749b2537f8eea45f29bec03703c14dee31d905ea6f3174c3b0866b02c305840d4815ca6ef02ac9b3537582d24dce0999042a307071c21f908926ce1ca439380f10cce3fd48c15371835e06329b7c2911d2d4db63b585faa6d710fc8448fdb234933b69b582a705423afc6768f26a6d7385c6e382a325360b1c6f353698d8e4b129b3c43f21123fdc0c953658ace172a9b1c32501ca09ca9b0c40308020f041fb417782ee3a2a987c4f70dcd4bd65d9827d13a135364a48129126135166a28d4c80eb4bd403a9303891a122c8049303020104b652d8313149101d609692f5010607fc1028075261e123493d8d28a6bf405c269935d87a60c229adc2a51b454d6672c8da9054a38f29abcbb504fa274a9aac0af13a14c2e049930aa5eb04b497a8074a6a70b547d352f5840a123497a5351808602128b3c531007a4c2c317803d22cd4bd669492f5269e025416a8778a69f398c1208d48a69b3eec5e3533d82fe0b4299cc04919bd34662978c3a825b04b468c80749f6b36cc2b38db49c5316fc7da91029a9b38a41198d4ca5eb398c694824125363522939c6bd0d89491e07092468d27135c936869309f1346668c848d24e6130426182011cc634a473282411a9249ec94d92f505ae085461d85a1187149ce24692730419351612082351a894c5665e8ce0a4e7398c694824104da49ec6a44d299a52398a077c0ef1a5308d47114d198a56398a4b7c62b12dd344e996812f23e1331e0a4814717b519162d08cc708fd0dd62d0927282e309046a1412da62a01d499e815306e904960de812504e5042668c8d290656344a057c0af18d902362d0863301a211ac0e585cd0ec21d5c33586ff03724764399815b02be0db4084808d0bb604a4096807102e219127f5c17f02ea0b8a1bac4c5099e)) (q (ReplayFast.packedGroup 6 0x4fdc53793f30ac60574534863b0a860b8416b89e727be28c29f9d3f327ed4fee16b8542a7ef04249f189ff00661484315854912824d2c2b08a4908d603445378a2505ce16fc9fb93d914e218cc2d085cd0ec21d5c3ac86ff0e661cec1b685db0c060ce453193f9884e4e1a9fbc94113fe29a42a182e113ce031c21e80a90c2a363a9f1d3f927ee09fc019810927f6285c2b093e30a854fee9fc93f704fe042401985210a924fec9f9c56127c64fca9fdca0925da28129fcd3f7050600cc08485210a92250c49b92ed12654fde0848033140227cc290854925da27ba8d8c43f236242229fad24721a94fce2a180329fdb3fb42fd536b8b424daa9f8c129025e2b529f7cd3b047a36b297bc12925ed19363268e9ca7cb16fc173854905aa0b846088c6905221774319914da29a4b129c9c2e126a94cfe31d81cd1f7611fc5de8bef267e1c9a9a6c63b1f764c5455753498a920b5417089a5139e17748ec85a126d94d0e2ee91d926d94cfe39d85a10bba17ea98ac1cd08fe1c9c7fa81291d3a417c0d7931381e20622928c2e724a141068209068a4f34bd45af4d4f9c5608cc6a74ad395a63eec55351df961a3eec5a24db39e4a36cc8ef8e689c833c2c7328e411b5901f602a831f24f201f265eccbd26294816902827d16e235445bf52059332269c6a8c147267d04269028108971716844d8c6330cca19ac39d876102a717ec30e85cc821300cc989810902a64e4c4d88b8b27de4bd49f6863b025247149a149b1806612fc265810902a64e4c264856113620b5c9f2934900de08340f992b71a164d3461c49b182a615842478033097e132c08484c727261324315935505c64fc41068d5104e207cc07992b705a2342c0b189b1178e2b1405493aaa7e31584247848b0c5618bc03781ff25b2049433e8085001a00fc14e82d104de070c0a2918f18663c2c95a53ef939609f45d653ed92b609f454d539396664e4c4b953eb8b42180a9f4d3e117f9054e0a98032a6472d7c58a8a85028e4c8c981c1c52771054e24581532606020c2a182e127c63d3e7a780c8a6934f949f38bed15e2051c21e9348a7cf18ec797905f02522aba9f2cbe715d64f8460853e385ae1234245856302a603740ff9303253609ca0aec48b02b94f8605893c2a7bf02c40b49350a5db13dc9764d91996e36441988d7aa77304a40ad51df854a0a9c722471b8b422d720aec153277200f498141098066132426584bf098e123c245862f021201bc0ae871b2632158496c93cd23be07fc09293d9262219f41418085133626e44ea800d007e0fa414e8dfd13860fe44df85a9025e36cc1958df6a3bf4f349e58283139a477c4cd5319a6324f7613f8283130d4f6e423884aa7b31854240471b891600cc29084bf09961324084815d240a1c6a9ebcb0d27770fe4587520580663efc240456b8ad6459e13f828312f11c6e037871b22ce0a0c5988f2f1611459e4c68f2f135d1c6e8b3806f0a9213dc38d909f0ac24b6495a8d91047a3d42282c50504fe0a0c4be509fa13e0a0c1408b00a13f260c13f897082bb0424019848d0916020c0ff815d2772158c9dd85428d331a6465f415d82ba04240ff806f240a09fc5c48147232a427c5d753cfa48e402284fc1ff01064f5a5c4c62f16e62fa406e8125213e46524d6d1df162d0576084806f03fe26b413f815d279e020c7978b8927af037419b9302a7ab19ac9e9c76125e14f3e3178b67178a03749ccc125038605148c7415d935a04240ff8033099612fc26385210a9213dc976815ca6270b842a1415d8a9213dc38d827f0c7201bc3178b6f01ba04940e1814502b926b601985211b06152427b871b25da2c4a084c0330992132c25f820d02a60424988827f0506261c9e789b282134c4c0a98033099612fc10681eb0c7204249cc8283131a16fc71a86c30eae17342d285a1135a26d49e8c45509014e662a489670a0a2c249cc8847039615840a386c90cd6056c425812905c229ea084c1530066132c25f820d03d61324263848f264213dc084827f050625e49e7c56103e64adc68553c98b4217ea084c20d0ad6258c2b0827103e601e495b80f3021233741518d04a627054c01984cb097e08340f5852127924c4c9e6c9b305062cd2989c033099612fc0a98521041a07ac9e492a5099215249e5827f050635444c389cd0ac207cc98992b71d494f2e4ba8b5b162e01e48ef53c98a924f249e58283135e3eec4c653cb8c72469c9ca8b08a7934c849e48283132e07343af53c992c62c4c0e5875ea54f04a495353c5825e4f129e3c12b278b169499553c382d24eaa89dd13b06dd4f0618993b3277e1c5c0d586fd06dd4ad695a8e60a36746cc16053bf82924ecc9decfc302bd1c6e0e6931287d3051c18985c107d21c5c38d86fd0cda41e40d5815ea777402484b9247019135f617f84431af94ee606f81011e9e032484b8542a76f064419c8427084505762b68e611ef61d2c153866702b93a9695a82311d4a0cac74f53b5a5663cea95ad2b51c954ece0a4939e831706bc0c553b1828e4b129d7c1c921054eb631d9394a757051c9d2c12922794e8e2d28ad4a6bf2fb4557935f17a94e7e18985bd07d14e5e39d8758a72b07348d753918c7a11fa9acc14702b536ce7928db29bfb37f49ac513d838a44f40ad535f8b4a04cc9955351839241f621e907ca657) (q (ReplayFast.packedGroup 6 0xa6c14a40a780661a0427f848f27fa029a4bfc21126dd029e019807303da201c27f85550c56029c4bf89bb12be26740e280b10252051c9d5815b02c605ac331866513921bdc7fa93b721ed25fe31985a10f2a16fc297879112a217343b087590dfe1cec87b90f90c060ce49fc89569007071409487c9a43617323cac94b0f2302c409488028d0307b440382e900e600cc2aa862b0a921a0449c893f08d618ec35c892d05aa0b8449a89450f9217743b5897f0e651ae631d81c9016210f483487250e4e1bdc7fa873b21ee43e40c892930f920ce449e813302c62514211844f12751a060f680730066155434082d505c21ae44db8997139e11ac2df86330a5e4d2235cc1cd1f76262c8cc899c8d0307b440380730066031c2ab848f091a062c4ac8997016204a442389cf05ae089c14d89a5052b08441488d56831707347dd818b129507b6019880700e6159414686b912ea15544b487910f2a24bc2548963028e16fc0f686630eae0a5417092ff12ed0a564979303128d07b60a386c30dee38d496290f703da0a5419e8680a8073eec4b14fed8b7e47624bfc5bf1265201e03980330aae15544bf846b12c215244bc82e7130e16fc40382d505c225ec7f68988900f00cc27f80730aae258449888072806261c4bc8147129204a44238989274a0b5c0b4897aa80700cc2ab8961091e02c44a493fd85aa4ff2403c5571306261c0e68557100e25240c5c0b1087a062a32ec5bf08ce4942039c07304fa00cc2ab865d142e01cc13e80330aaa155c32e8a0b08d6152450282e70b7e500c16a82e1140e28647f6c5dd0c6616842978feca80709f450285bf015a27640639403251e2862a01ca05091e123429b82d7044e281c14d82911aea08d46ab528f8c661684223852f0c0644de9478770a0630b541708a072332286232ec07304fa00cc32e903109fe155c247913705aa2ebc9fec29b281144de0e585550aae02b49fe807922962a745b980f50252051c89b53fd8aae2e32818c65d00e640c403c81cb04fa00cc2aa855723060b541708777015a4f24334854701ea03445cb852f17154f2603c81cb02c2057c881812f02924cb65b683f916d5460e03c81cb015a44ac54880d11516434e07a90d3220544ae3e28129036206d489e503180e609f401985550aae152481882d505c22e165c28b8f16ce2ddc235852f0c6616840ae477796de2df48678147258a1b2c5d8852f0bba1ddc31993c8a0631974039827d018e02b4019855720622a3c01985370aae1234315812905ae089c6ad8d45099e185c21381910cea1afc99682a9219e25bc5c350cf96de0a445be5031951e04a45c788478c661684401c52f088e064433d86028cbb072c039827d006613fc2aa8557100601e42bd8537108e452c5db80ad087603d431b865d20d1211e03c88469007072c039827d0066200c818912b219d40c62ab82d505c240c48cc8b80a257072c2aa8557025244ac054914b087a03d48238190a25704a40e580f127f9433e2ab8a8ea17704a49b350318aae2e3a401c1cb00e609f401988071005211e0e585d90e56151c8c781b5015a03d2403c55705aa0b847dd8b6523322dd2401c07304fa00cc2ab8fbb23062a2a3e4c63b0a5e168421d86028f8b072c05481292255176631d847e8baf168459b4073806615542a4880313ea11ac03982d505c227c45018a0113de16fc31985a1050f476481840738066155440189f50f921f14423828709fe12a42a489d713de28042df80731406029e29b857a80e718cc2d085cd088e02ac0e3846b019e0ba43b087570cf2197c37f87332176029c0c880f506de175c2ec813100e60c540034803908e0a1c86780791006201c16a82e1162e2c945b181470bba0a446a88663220535463619402900f072c0678a87162e04a40a3940f02ad200e03c81cb019e0ba401985550a92200c16a82e1281a504433188070d862c9c6a88b18a82301e40e5910302c2057c097814927ad201e2d086330cca19a43358b8b0e76151c3b080f50b9a18741b0902690070ba401985550a9250444018a7d100e29dc0a385bf220602343318a890d860b5c962829114f1504603c81cb019e04a40b0940f8cd2151c05580f4a19f072c14390cf05aa0b84a0050cf908e00cc27f857b219e14dc54493ff00f2072c0ac8a86908f211c4f9540b802a03a2423c033108e502c59a540da80e2d72a05c2e10aaa15249ed54098af6120426384cb03423902a03c63316762c84589940588d61774148914f828e453aa00d401164a2d8c58b85dd052218dc21d814720d21ca439286c728071b341588261058150067dd8b19160e168421d85dd22a9211e01985550a922ca44238a7b08d604a45848147166a03b458d82d710954ffe7dd8a76a19f04a4055843d0396433a9bbd06108f1460e31d93148cef04a48c142878066159414386b30d1213fc33b857a831704a431d818b1d391bd60e5812926ed19de2ab84a9098e132c2648537160a2c0c2d08e651e7600ec0f041938162111c29781930ce219dc37b86f506de0cb41b24d098b4234220acc129211210fc39487270cce3fd40ac81af25294ff621e90cea7ef10f409480b1219f433c0c953f3a19e4a529f1c1a31b294f7e75a82611d014d0e88b90fc8e8b18ec2d091b082bb16fc9a141098eb61d12019c10927c627fc019848d0916) (ReplayFast.packedGroup 6 0x2d8c59b8ccb0b4a2d441fc8b4a989b00cc62693f78a6e343a626c033189a343e27f857a989b4fbc019855501e6508420194250aae123424584c7097e132c2648c4d18d6343c0ff8beb00de4b6484d81470b7e449c15382a302c244e68bf82b4989b00cc2aa80f327de50842018c4d28492d465a0919b16322d4406b913aa20305a419d913898cb430c88090f88213042409493ff150d3136200862b039a4fdc95f8be5085211e439286f721f231347dd8bd297cb31947dd8be4a7ef07349fb942995ea509e7dd8ab2a84b18ac2a4862d16c62d745a0863b039a11fc39487250e2a1bdc9d990f9217e43dc5a88b5706220ce41c89423884a06ec1fb4109839a4ddc23c81af028e1c9c0848a76a84330dc61e941f9f762f2a9f7c03309fe4fba96bc23f25ad4fbe07980330aaa155c246848b27de15ec29b8b97283e12041fc844906462e9c1a28bab20e62e3aa0fc5570af614dca0e4777839a051c3bb541d97622edc7dd8b74a7df03cc0198557091a15ec26584c90a6e2c145d08b8f05fe4fba9c4c1cd028e4dda3bbc12926ed12a639380b11fea4eba084cff5252903ce01984ff00661ddc2bd84a901e6120421385550a9204241fc93891496289c521941ba82229729c4c48b0aaa0c8c29086330b42332c30193891475504606b8a0f829644ea084c03300e61ddc079857b0996120421385550aae122c95192d90212295c52185a91995042629086330b42332c3018a1b02121dc2254c0f30066155c3bb8481084e12a42469017141e13c42b984c5142e1684a0881ec941f00cc07985550aae282c3bb848109521234245857b0996132450493ef05fe28341fc84490646283c1a2907314214fbe7258231047a4fbc74f54198bfa505633d818ca82308fca0853efa4f635ea9f1c5a10b522e7a079c03309fe03ca9efc5a91c2d3fb67f6876aa5af3acc1188e628e231c447c341ed8c6607b42e9505f82d64eaa752c16b01624eaa740c633171616840b08603025e1dc43ad919d0b9a16fc5e083f91785370e5b98b9f153a417c5c040f3806601cc3bb857b0992132c2409017095217d407585550aae123c246848b25464b640ff8e8127be426c2d48dc308ae0f5c1718e4101e60b1c07d92d727de3a940948ac69b8715ec265848f184a49248938e4104620a9c14d82c71b854f7e019857b0996155c5c68ccb224e16a41538b9f07ae448689093ee9d0300cc2bd84cb0aae159424693df05161ac47cc85a11d0232fc7a953df8b42426e73293df047a49ec6ca505f828e05a4058812b22791dde03987770bea00cc2aa8557091613fc2bd84cb25464b6482f9253199628fa82fc0730066155c27f857b09964a8c3bb843b0916155496c905f03fe132429084a9091a4f8c5219127199608f4153909b039250544f4509ba1364d9c2ee89e9282f0b5451953e38af6132c26385210b421d146658e651eee4f8c4ef505f8aae285c82f8a08a7c708f49f1505f8b42332a75ac5dd05811dde254803300e6417c3bb85550aae122c27f857b09964a8c96c81ff006615ec26484cb0aaa155c24685491d6a30d46238be919964ad406b8147054e064c576941585aa089ca09cea525ad3ad6019857b098e155c24686330b421e447408ccb1586098416a82271d691dde2ab8776a0bf01cc019905f0951449e2bd84cb09924ad288bd11723a1417e2aa8557091613fc2bd84cb254601bc96c857b0992132c31b912719964ad4153905ea547040c06d92a2a80314bc0e692b1213a17745c082d528022a72958c5a1256150467c382350e2349ec71543bf88820bfc09785a90c020efc3888774a81f11042d48602a44f489c2124d238162348a756c33b1d591dde2fa8baf0eee18cc2d082d50f222a620a9c5a102a5449e0e6852f213a187431b9127039a18dc23f87290d8e16845e48147056a0a9474e513b8626170489d480788820bfc09785a9100e056aa06c3c10849502636382b4a80302c485d53fd8b424d0a254c03309524ff4500848109fe15ec26484cb0aaa155c245854916062cfc59a82e901ae343c96c9401199616a45a4540188d60fe42248457169e2d545438149067605ac89cc1c522714ff625480330bea155c5818a0116b62c5c31b81cd028e500474e82d502522a1a9fcc147276f18dc86d52b393ea27dc1fc844913f20d1483989fa9997131c9598cca895300cc27f857b00e603ac2d084a8a7134e5c8ce536f8392496a6adcd5b1e754d0e319843b039a468e8aa861d23454ac63199127887607349a144a98996131c2b284a91996356e732828d00764e22687cd0b1a1e08326abc6330b3e4ac26a2cd5b1a89332e26384c91e751c3e2d6896e8cd301e406881cb025e169417f81610cc6199433486f70e1e151c87b83bf06ae03d2403c3bf0e1e1992340c1cd1996167c30e915c852b01e49df41eda72e180a053c21105223a62039c1ed0066201c03984ff0aaa155c247848d0a92029c4dc868127fa250c4cd814701ae031c4ae80b1025226cc0c989d505ae089c14a89a8832702c40e284470326449a340c943254a273434082d505c226a48cc89d48d0327344a192a512ba02c4094843d217606444ea86711fea0b5c3668727135241a410881690c320b12053c1ed0066201c03984ff0aae123c2468681014e4ff449985bf018e24b4058928f128a0b5c1138935052b))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac3b092f109ee14120aaca750502251a044c077011232b498c86390ad6051c2df8f5103963482044cafd050225aa03bc03304be01dc04480eb05121ac43598f9902aa155c433886b1b0e15f42b08b3d0ab615245af932916b22ccc2a0936d16c218cc1fc8b4d13fe0c4c4348865276625b438b84f509e61bf4342833d06d54ca62ab89ff039a155c5af863b04be500a0aac55700ee27fc2ab807716be2d1c0198b33162a4fbca0981c5150a4ca49e9815516c216cc18385a505fe110479f81a11bed4fbe5af863327dd504e2df81470aae01dc6908b46a8072c548d78f2f0b7e49b49324973881a0db214ac1cb052902262ab8077011225ca9fbc6330b3e17329f9c7610eae1bfc361836f0d320ada044c55700ee27fc2ab807701122d7a9f7cb6127a70b8499140898ac2155c03b8b3d01a2097c2a48b33162a16fc0a391030cc61b0c37b82b706de32fc0448696a79b004400f80c89d630e5c95e496987364af2437c2ff1e6d215e2b0862d1b0e0cce8eb8e8a80ef01dc4b4913b0aae156c2af8561006615241998b3f10de4de458b8a01028e215c2a0936d16c618d47588a8720ef0b541fc8b251ff62d3a758c1c50252056c83b8447211e06345aa8163165b11247f048578666280459a85570abe00cc280855b1692150442b82d505c22c945b191970bba0efa42bcb49140204bc09e9330866701dc4b4913b0aae156c01985490666150442b87cb13de27cc976852726da280a42bc07706660ea431c85610a92215c16a82e107f23ac45968b09166e3fec58d536da39625ba42bc5570066156c03b89690666150489d83a90c7215842a483f91fc613dc758896f239621444b688569d6313dc31c8eb10b7a25b4975852716813ac69eb8eb125d93f8e53d8b2d038a04a490e85970b4225bc59b43338c72155c2af80330a02158419989f513de27cc4fb846b0b7e169427b85cd0eae1d647f186bd13ae04f40998e15055a16cc16b89f0866725a4075825f050a1ac47cc85570abe00cc280855b06661504183936d05c216cc99793a781ba18bc384819d25923f3a9b6c639027a4bdc9b684f705fe37ca9b6cb0914f64c460a385bf038a3482199c6390ac2097c2a48b2b161a2ce427b932125e24e9c97687610db21bfc199835106d54bee2d29194a487152416a844d13e249444fd5195826602ac6a14b29829639da4b6d243276525a62ab855f00662ca4280856100ee152498884f70c7225a44fa892f13de11ac06885bf25e2283c3ab89f91fc60fe44b64fe38a920b5417089f123b2280a4b6c9f713ae04f40998e0a92d33f8c1fc919512d225b44b193b325124bc28cad19b00f2072c0af8fb70cd64f4c5874fe39fc6258c4b581471ea13f8e03c8e29224e2c32594c5610a922ca49e6896708d627cc584814727b60b8416b8a7b25f62c6a7a8c5bf1a4204bc2d281c50b9a251c3ac82d50d7a0ab44b24e538eb61c542cb919c9a4304bc2d287c890c3051c0e68fe290bb4074106464d872e107218bc64d25e10a4e80e810481a7077417d8593094d01de2b085491b060c5c59d89fd1626051c42e886104be2d6c27b863926424bc43b087570cd61b6437f86c322064b1414286b11f3232fc149836f066a01dc06943178802155c2af80331b0618f42ad856104be18ac2a4862d1a4227d450089ef09ee16fc97892650ec21d5c0d581a9039e1bfc361836f056e0c5c18a8e529a43073431e847f0e521d6c2808d211ea244ec9f7814726da46529f7c841162e129c27b91d70b9e165c2d285a1161a2c641c982d727970a642ca4f51a80625d2690c0eb00f24f2c7a884f71cc2081469053c18f8e1f2c253537990da21bc253486390be218c253509b8b7a18f493285d103561d8437f90788e2b17040a5862b0c5a1c54363909aa0c30734095906120714db603780ca9cab39541968e4ca48716f43899242a5af0e4c2015127825e449a89dc1db03b24ba2893c5a526f1448697b89f70266275a84dc3e722820e0414785948ba7161c2da45cf8ba6186c2e750878c2616ca82fc5bd0ba134a696b8d288b5b18dc2d64d0f81d2070a62bc63b0b7e17343b087570e5a1bfc361847f035606a41b78cbf056d0aae14885bf0556315c35d81af0e1d315e15586bb0d7a1b343ac82c30c32172a626c29123652b4611f8f448e4717748ec852f26d91c7e2df92f1052249943ab81a90e1f1b0c96242878b7e0a1a2d6c43b08ed116e2d2930c81e710ec039c63b0b4211dc39487270eb61cec2e6861d204d00ce0198d0f08b62b440798073006615542ab848d091612fc26584c90a6e28648c092a3148a4b640ff941288b72b4407980330aaa155c3158a0313da27d429b8c4d0e1e16b44fe8617084e113c22d89fb13ae43e419d81c90df21bdc38f8725210e1c8a626cad1006603cc5018555091a27dc4fa82e105ae275c09e89f1026605a462689fd0902112c1a289fb067637fa626c1c908724fca621c09904512d468b190f895c30bfc73a82611d3d2b4601993f70066343c01985570aaa01cc07993ef189a120480b848b0a9212fc26592a300de4b640ff8b51091a426c89083f90892115c7529127047a2b840a48ad101ae4f0489d8bf095a32b445e9905f18852b865708bdf20be315a752cbcb18623a945645121a492332c89382a72241332e61e85a5184d2d4625f85550a92) (ReplayFast.packedGroup 6 0x4c8a208c33b02de177c7eb841107020a3c95d4865889e3f82326c4271d6104260448077006618ac08489ff13da1f1c3e58a0113fa155481e863b13ea219417082d713ae27c40e4816926e627dc21e90690e4a1bdc87c90f713f60ce4227864c90cb042450189fd01e62802084c08900ee04245818b5f16b60ba42aa8465039a2cfc06b8b17028e21945b182e105ae2a1c8928b2490cb04245ad8b17028e03fc5a48637039a01dc581862b0a921c6c54382d5167a2c9207fc63701fd1c6e31b812920710426044807702122d64580855505d22cec23580d71626051c38d82e105ae2a0c59081c502d20a449b4866e8e372c04174855516ba18cc58985bf028e152438d940705aa200c54142898382040a143c1292435042631d862b050e042417082d510c904267dd8109087a29da143c63b0a920a2417082d5050d0a260e692f71d3a051c586828914ed45fe8bf9322a32f0704080515da2ba2d5c7f58fe0a2ff0b849fe8b60a2bb21cc43a84a6a2ab40bc942831ea0ef01bc0ab4f4f8c7632b27a1c4452831378e3198f42811302242a48de31e9e27bc50089f30b7e13dc7f193d114053f8e31c85a10a4e4b942e54f4f9bc6022431585491e9e0b8416a89fd13de280450189f108ca18f42df85dd24a245444fd92bf13f13d3e03b808913fa27bc4f689d7140218f40e48f4f14060b5c4f8816908fe0a4439487250d8e1b348e98261057d378e044856500663f8c6f182e1207e16cc4f789f7140628042df85a50c6a11042938f81195e490a6f1c0890aca00cc83b82d706d627bc4fb89d7140204f44f885a5088604cc2828291210e45ac6f1507781121594019903f13ee275c500813d0b66169409985049fc702242a48fe305c20b544fe89ef13ee280c50089f108ca18f417385bf0b4a17749554fe381123f8c16b89fd13ee275c500937513e13f8e4fe89d7140628047a7c6391e87072437e4b1182560bfc6f7455d8aba2c4264dc49f0ac52c9e0b49010960f18bc07e80bb032e02d47a140ff839a04bc21b9262811301dc2a4808916062c5c0a38b2705c20b545b18b25232e18d42ee829122a235445a7876b0bfe503c21d8b4907f22d6a044c08900ee03fc24b8565093a158c06f8b27160e12040d18100960f01dc2b28b2705aa0b8431c8c9b160e2c045ae871b164246a458985dd0522051c2fd8d510ed5326e04482d505c201dc07f84970aca12742b185490b66326c14c811702e611ca5a2c12916870a440ad917f25892c9e044807701fe125c2b2849d0ac62c4606f8103020200f47a7465da7aa056a07fc565006603fc32e8b17028e2c4417082d7150e2c941b581c502522c9c4b7859723e20ab2593c1690b6a2d2494c84432022112c8ef4b118cba2c5c07f85650066152481f8b630c6a2c448cb907716c62a1c17181c50252111c58f8b5502d650548be4b1f8892471c1e38e109623197401985b116c6159481f8b17169216a409785051f1204f416a8b25232e0a44793465d81fe00cc32e82e105aa16c419e863908b62c440a385bf0b9a18e43ab87590d861cec9628291164e2c74293940e962300cc2b2903f161a2c6409784410a4e14140d08f808cbb03fc2b2803316220b5c1b5865d12de165c1fc919b075218e47f184f70b9e1d5c3618b43258a0a4453c9309163d2d0e53b930927ad1976019856501fe2c441b582d70c7215242da92f7027a4a64282844b0b4a2c3458e865d16852c4601985b1162218e42a48b45028e45540e2812922ba056c2d0866b166e1d8427b92f0a2bb16fc0a386390f9204a48aad30525da29ea5a2c0330aca40fc58c8a770b4204a422385270a0a0f5c7c04b118066159481f92f7027a116c282c5651c2e159c28240ff80ee00cc3158549168a03fc17082d50b620a6c5888b0316b62c5c5b18b250c7a07340a38b3d8bba0a448a88d51169e1c9495f91c116a92c4616a82e100ee152431c8b3d160f18e416a82e10c5621960e6847f1f761ca458c88650eb6168495f9291161d219658c8b07162216842ee842b22a903fe5a2856500ee00cc07f8b0316b62a1c58b82e908ca07340a3812922ba0b5c59281690522482c4328597055a1b0435d81b90d860994158520b82d2109c227929523bf2d5433886cd22c14576543812916b618f45b19039887e1c5a07fc08900ee40e45808a83162607140a3812922ba0b5c590816905224b1436486790cd6482c0c481571676028c03780fea2bb40e45418129162616fc0a381c50c721c6c3e4514d808a04e281fc50f0a7d40e69ff8fc98c7232b6094843d0e2d2d1603b80330a922d1417082d50b5e0a6c64dcc9b16b62d245b18b250b5217748ae4c9b8c720a1c59ecb0116422c4c5ae871b05d20a442ee81470b7e326c8a64287839a0a1c5a58b3d16310a1e23285a10d022c341438b1c968b2d145ad8b49150e18f41444b458c722d140e68cad14fe2cf453b4cad8c720a248ef4b45968a2a0c9888b12967b051c2df8d2090d7146493d4869a076173a432c36b25311c5e0e290690e521c9c3338ff526e2056a37ec43f0b42468a342c167038515ae22291748a0b3854279c4df0a0110e60168fc9205d0dae2878540851307340949061087240e40d7903e811301dc98c8089213e05566568fbb0ad502260448077195a0a240aa833d88ae1202144c129038a15ac0a3863902b6)) (q (ReplayFast.packedGroup 6 0x16cc29485a11c2d13d60e281470b7e04a4690815b1342198c148870e831718e40288283132e25640e2812903150c562d087908317051c2df815b167a198c2d086c3139e0ad416b8291134904960c58125062a11d401984f5080207fc89d87f9279e215a27ac0cb0629049618a913b01d6062c23285570ac2097c019862b0a9218b431d81250fea29246c3828b144a1ac42df8f9918ae165c2d085a514e2295416b8a3124a2298c206c44f072e1c042ca41258066062c18a80510c76155c2798549024a13dc20685bf25da4bc4932823f0eae06a436182b703d612241028e60891321747e7440d8a92103427b913b0aae13cc2ad8561143a426c51080cb03fe081442b92471a96366c3af853f03920b844ed440d89ee18ec3e985bf25da499429481c910020b843e14125a2761f6c6c38a1b0c76037431780cb0102020c0ff92e9024a070c20681511476006c72990d523761ca416b89df21122912206ca1b0b7e1f6c2b08a370c76119412f862b0a9218b41f291d7029e27ec11185cd053228ac2cb85a524a2165451c839114790c560c5855700a20c54537828312850c562b0855708ea062c01984650a9218b431d861b0fea1fc44a08a410fe629243f78d87039e03442be847f22ca1ca43928731144a1b1c3ad86f705ce16fc507836f0e66296c18883150a1627e40a292f1258a173433984f50522168420684888c3718ec0c580510a920a0c49b84f7126616fc97692650a520724544418b8316155c32687c517da051c065806f21b6467c9db861b0cc631b436182d7056a0a4460b47c58ac2155c6258c3900a2274403c80d127261f1457849f9a5ae0fda326c18b0c9a032c31e847504be01bc0ff90db028e2e22326c18b00a20a0c31589f90c9a266a5e7c5ab0805062e0c580dd019618bc03781ff27312c2e0238fa6831715842ab8051031607342ec872b0a8e3eec4cc8bcf178e01e4068934d01ea0b8416a8241267d062e0288283039a176431d8fbb16162674170818a9afb3fcc2124317839a1764394875b0c76051c8d783171e5d35ce11f82311b8d2d5e0e6843d20f6348a5aac1c920d21ca439386c71fea0adc0d79292967341840d78b38968311447584b0b8e4e1cec394875b16152ce60959042961714a40a949c7828e16fc970464d828e073431e886108fe3a744ae8727025e0b8416a873b137e27544d485292316474432689c695132514170892c93f71d84396847f035606a49f949f98aae014401989f91b0e2a24028855713f52a2649182830f7927ee4fd88a51f761fd24fdc2830f3a3eec3c549f993f2248414187b893f327e44518fbb0fe127e6141879b1f761e2221bc1cd0c6e10dc83487270e761ca435f812f0b5243f411f82ae92d316242db84a7004635ca438cfc316511bbe189847f22c642fa22dd01d254504267d492f08113183c2a2407787361652028c10900a201dc1d4808913fe15542a9855113e60fe419192b3090101de02889f7011227fc2aa89f500661f2c3e3903d14020424315807705c20b54501845b13e2110431985dd0bfa1dc43ba875b0dde467486189f913f619a6226896880ef04240288a010cd202244ff8481202e275c4fb807713da04f409985a510e119a602889d713ee2804019813d0266169433490871c1d19a649789d713ee27cc18380c7015635f2028c10900a219a403b8b0301122d7c2aa8b3f01ae152459a83f9169e283c58b466980a22d2403b8b030cd20b8416a8b63164a16a42ee812f162e1aee0a382ad0522354435d466980a22d24543812b038a04240448b5f0aaa2cfc2358077160604f43348481084e421c43885a916c60b5c2258b2516aa4e14593487180ee15448c08dc904c236f40ff820110ab07e49514669969204ac4ba8b17028e03b459282d716c6111458b8147015645ea028c10900a20cf408480511512154401982e10a8a19a424081a310a715ec425c20b020919a60288a8905c2155403b854910a62c144388b41169625dc334884a90a7014454482e108b6155403b85490c66214c42a81a903963d444b1485590a618cc0978855167a258a42ac12f167a2c2c57b866927b5214e4298afd167221544b58b0d05d24e6a544c08915112d3624b849d0ac52a265a382e105aa2d8422d8b230bba04bc22090270ee21afc1568b1480a3042402893d100a204240448b4d0aaa2d5c53d8a7d151218cc2d083f91502467481cd28927652d5e08485510066449481c8129038a154c2aa855100ee00cc5ab8633243a2cf49dd51258902109c1fc8545233615ec105810501464c0281cc1290aa615542a88077006616845abc1c5160a2d0458c897705d211ac06b814716ae05ac33786490cce19c4989815696af2d5c224915c969b2a145b081c50c661684094921d07f22d3259dc18d0cf719ec8134051a0720b5c97b805114fe29dc53c85a5028e16fc14882ad24e60ad2028c10920724bdc59d81c500a2120421386150af613c410581050146064433a86670eb6056c2e781470b4a2c32028c10920724bdc09e80771676154416b82270aa6155401980c7238216940288cd1a10e1202028cdc9224a350c1308dbd03fe08040fb81f919a2385400480511b6e03c421c8f9b162147064b58b39161a2c74235814701d944968ca8960a073116c2d992f71faf04f47074b3d828e16fc3e44b3b8112) (ReplayFast.packedGroup 6 0x17745f491510522316c583820510ae475c05a82991aea08f472343298066155c170903f05aa01441418549139a27544d485290c6a17744cd91510522270c1fc89bf0b6604bc2d48f2722b2385a0c5c5570ab60144019818b22761f144c7836b065200cc2ab818b0f8a263c1b584f302e201442af8561158204a45638acf15ea14a455883f906462b7c18983e91eb201bc1988fcf1f3a3caa560c0330aae0dac279933113970374317931d0e1204e40418fce931f05c42ab8033254e04f41b5898e9363155c019903f131f13cc99847c582e201440928aed17d2263c0b8818b024a00cc48d82e3080244ec06581ff0f8a215a4c7c2d710e2304a0c5c051050605c40928033139a25744cd818b05ae26a4438c16909130a440d0c129028e07140ad93ab0cca08f435e82a8831725740948147038a15844dc8557207e2754294818b07f226cc4e1815b0b8221c20c5c9d5137e04f42d993de82e304940c5817109124384092818b02e2122419e818b02e201442b0855700660b8481f81250912156c2d98375060e12043db81a303420d144c7812f137a2f546118c53220614bc4d8498f9c2e3f9470249698bba18cc8a844898aae1584622846b17ce0a2e0a393e482e3272c019855709e6062c2ad8051158244ec0b8836b05160ca616b936d0022007c9e68f9504563512145c5570ac201444c785bf05162b145668af30c6616841fc85cd20722b72145c14705c6097c075828b0d623e64019855706d603742af80510c5e0714094815b0cc61b0c71a81eb197e4ba424483290446020c1028fa501922e246d44171958244ec075818b0aae156c2af825f00a200cc9f8813d02e20b5c183828b0d623e6456c8ac5155e2b5455c85a505fe0a446fb89691bb92b662ab81c515b230742ab855f04be16fc0a3815b0cc61b0c15a8e3503d632fc19482911bd60bfc6034c1d96222f5256cd3e9178d2b064e58557031615840288ac107f22b644ad8ac5159a0a5456e4ad987f2331c0e2812902b619947fa8481084e348a560c9cb0aae062c2b0805127e204f40b882d71582256c5628aaf15aa2ae488185a522b60ab2560c2d727e2120430a80c717122b040a38ad8939704942ab818b15d607146198561188a245448b803309e6014409489cb17ce16fc0a3815b0cc61b0c38982b51c6a4ecc14881eb18b2304497484890446215a4e5cc3313962f5e03c80a922551c3e319870e95b307146898ad8971308fc11e8d4095b326f46038c3f08d603b2560d3f113322abc5ea80a90b4a465422190171a79263e5578bef062b18cc18a4171806640fc02893f1027a0dd42d9861b1c2e40740b8461b827a16cc143cdb7047e385a0c5c18b050e00cc2ab82e1207e0b5406e84f3024a156c028861b09ee040c4b6c1ff040a4ba494d8d9a8c370b5417086390ac215248708bfb186e2f1460e82e528090a1e143818b0066155c279812500a2186c4c793d109ee0b5c89d86390ab62b044b6932103d64ba4244929b040a366a4b6c8a1239625b2560c4f705ae44ec31c855b0c2225b499081eb25d24a6c804496d8ac218ac3168bcd114225b46c38bd9157f475c1c993ca931f13dc019855709e601442a4813d06d628844c78a898b7e14ac9754a2180a200cc709823f04823ed480e8d3e931f04a40978aa68c370b5c89d86390aae00cc30d898f08aa0dac9b6929910320f7499b498f8ac218ac2a4862d17f623745e28c1d1b0e472c2df846b24a21034616461ba276155c0288033027a0dac29582d70ab6157c30d9337156a2afc148812f265e25a46f3461b95462f0409484430c364cba387c1c50256167c59e42878e1e00cc2ab903f09e615840288549131e13dc14389fb0a5613dc31c92ed07f22f7c4b68bd293f71b9c1ea8480850f18e409e85b3265e1b9c56c828717ad263e38780330aae40fc0c584f300a2263c171913b0ac218ac510852913f528864738ea51b0e112450ec397238d27ee31c85a1171627ec2df85cd0eae1d64361873b1c6a17ec8d281eb0bb6109c97484891f4601bc9c3816102522b024fdc7911545263e09e85b3265e309c55f85290b4204a470b470f8c720494028870f09ee263c2948beb15de0a1e0a392f1038a0a1a4c7c033024a18e40c5870f09ee155c81f84f30a9210044c78f830b424bb45f5498f85c600cc89d85610c5a16c425191d701963a2c0ff87c584464ba2387cbc5158630dc2df8147038a04a42d087c88c9b0a84791461ba02e38420c5c0330aae13cc0288283024a15842a4818b05c20b5481f864d067a0a0c2d9870f131a4c3c4ce418b824a00cc2ab84f30316014430d82d727a218e4141813d131e13d60a384f50f8a25344a992c50b4a04bc36286bd0559263e141898d129626444c584f7038a04a42d281691c2a173c30887611c2619e412081888c370494019855709e6062c81f863900a20a0c2b0861b07f2263c2df89fb0a5216842e687590e76180c213848093f718e44da89bb13f627124c7c639131a263c4c989fb89ee25b230dc283027a16cc99789530252186a42ecd870b620bec17a83e28fe716fc23592508fdf16fc7f147c589ea0a444a6470f8b7e0a0c2d9870f138226ac2d2932f0a560a448ac8f268e1f18e429485a1195e17343ab875923b21ceca0789a08c9b0b8431c89b7132e273c23585bf0a524d2230dc9c1027a))) (q (q (ReplayFast.packedGroup 6 0x1fbc5d88a99172618cc16a846b16fa0b942ee8b6f219e453a3f7c12500a25004a0e46e7975a4ff45da461b831604943738183024a014401982e30fde071430d47ef862a2ec230dc63b0342186c6f1888d111640f40948717084e10b450e8baa8dcf2eb438d8bb48cd3271c39a464d887e41ec8dc461b974218ec37e41a18c762ce20c5c18b024a014413f82e105ae068454e8b8102d212245b941a1831604940288565006606841b5863905ae0b8413f861b15162a342df814705224b1436286c30d9e1d5c8b085cd152e165c22592988c37071431c82e104fe04a430d896f0b2e0fe459e921d16d9186e09481c50c7209fc09e861b028e4cdc0ad84f127a9186e5b5852b0886169470890171c2d06860c5812505c2014413f81a11532157e7dd8a8a83430b5c028827f1f922df45b790cf02d206820c5c12500a209fc2b280330c56152481f818b176e14a431a8b730abe2ebc1f4861b153a0b8c22381291a462c7c33c937f1751186e2a482d507f22e047fd8ba487d304945db805100662e7c9f185b307d1157e5b98147176e18d407f8b9f0abe2d5c54e455f8c6a0b545c085dd22a22e9495f8ba923163e2c8b0418b824a014413f854903162dd429592ed171d062e092803300a2159481f818b0c7209fc294832909e60cf431c85a113f613dc3c88a8e8653049402880330a9216cc2d08caf06520fa61f482d5081a141675f8231046639ac80e8d9e881b146411343e9827a04bc70b43298b422dac2df87910b9a2a4c3ab82d523b22de20c5c1250c72014413f818b17622dbc2df81470b4217343ab86c3056a433c16a88031531062e028827f283a14a495841718026039486a41358256110c8bd412d8b7a052490d85d0824b04942ab855b0abe158402880330c5605c420682e1207e062c89d861b026a1fd45248a6914e2361c1fc84571d622904191812d14c60d1429783e8826b186c0c5913b081a00cc2ab82e1207e0b540b881250ab6157c2b080510c56152409a87f914d629cc6c383f908ae14a47588a4306460d14194413580a2186c0c5913b081a00cc2ab82e1207e0b540b881250ac218ac2a4850507f2115c27986e7026a2174758863913f613dc51b8a1b14561fcc51e461b806610340c588570aae0b8481f81710ab601442d9864d14de29c41ba93a70a5e186a326c40d05c216cc019818b10ae155c81f81710ab601443268a7314ae4e9c29485a90c351936028840d05c216cc019818b10ae155c81f81710ab64e9c279852b159a169430dce6b046208f46768d9e8a0b18e4523925314da28bc23585290bba1414511418b881a05c4092803303160b5417085570ac218ac2a487f50fe229bc5248a6914e228c46c3846b0c66177451285bf24a24544531866914b514167f685fa881b05c4092855700a200cc49e913b081a1fd45378a6913ce14141fc836b14b64db42de928f14e114162ab893d02e210344f38a6f0066215c0288a550b4a04cc28282d7146202c422181910cea1afc1568a248a0b0144019903f0c35103649e8171024a00cc326850527a20b5c89d85610c5615243168a6b0fda291c51786391b0e472c2358a230b7e49442068a608a0b01440b88557006604f41b5850513d2295c099852b060e290c17f8df48a0b00cc2ab893d0c9a05c416b813d09e60c1c28289df13c213dc43745058066155c279836b02e2156c028850509ee25b40654505a2761f6c50d8a391456361c14885a5026614ac6f385890a091936028893d227605c40928561006626c4510864d0ff2292c4f48a731b0e423c56c8a648c9b24f44d8803300a204940b88a2110ae44ec4e5864d0dcf15245228a2909ee2a22326c5490c9a277c4ed84f70fdd193602885290066155c279903f108e2c1c27b86e71cce16c42c4864c960f158451b87db1b0e423c51e8ad99fd62cb2423c0511f6a08f44234a218a9229ac536852914464bb451f49b182e204f451089e914ae04cc4d84a2182e200cc2ab903f09e616cc09e805114422b3409989df261e27aa566ca39261e2962510c5b30066141451085a109ee332a49ec171024a155c2b08051031629bc5248a6913ce25040e380a901a22894173893d05ae28c40b48291223a296c560c98f07f229524c7c1690b4a04cc1569345031124f62ab818b02e201444a08a25024a29a42b08a4901a2279c0548549127a0fe45208a0f14b524f65378a710b4200cc81f89e700a2295409e85b30266350c80e861a831705c4092856100a215241418943127e24e431c846b126616fc0c582d7126a494449e87c5889612020c5c9430a92251429492ed126d05c6092855702e2062c63387c505c243849aa47c58aae04940b8818b18ce1584625846b12462484028803315e207143e2812910ae263c16b836b182e4db48c8816918a204f40c484430ce21c748618c630896384411f8db0931f155c5788129006604946338051207e31b44c783f918be4644223814922f5263e6368c510b52186a42bd01d040a3f3a3e2c9d117da4d540a3812905ae03b460b43e986763d22194c635226a0ca417383e908d217048a8873521be30121f4cc411ece3152194cbd117ba3d545f1413581ba18bc0ca8135263a070c7e7805d02a1062e092817103160ca401980510aae0b8481f90e12276037416a82e10ac21524316891b18d6304c6c385290c6a) (ReplayFast.packedGroup 6 0x9f44d38999042205a414882be85172dfc4c2816901520622053c051051609f417481a1024a00cc2a4862d052a155419489bb136a1efc3e0899d01ae40f41c0895f05aa10344d58a0f138a0fe48eb85b313820a642d280a68703051c2df89bb08d626d4315862d038a04a40ad86630d861c4c32493b1165205ac14789c513920fe41cd90fe865300cc0d08051051609f414a8551024a18ac2d0838105aa1514206852f072616c42d9858907f22d041948431132a25fc4d1439380a200cc28243818b4218cc2aa82e90a920e041c9879508b6254406b8a0f07f225521c9c6330aaa15242d983930b7e116c97f878d0f1e25443ab903d08d61b0c39983ff2762176c147895707364aea1c9c5a10c661e521c0c98d08b6253a194c6330b42180c3b8875b25fe46742df8992852b0144145827d031604944e989990b7e116c97f93ed0eae0b5436192048517152402881250342062c145855507020b545c2832907f20e4c2df848925fe26245cb8295174d12263b087570cd61b0c9e493b1052225ea1c9c97916d20a545b643298a92014409281a103160a2c2aa803307020b542a88545170a16cc1838393028e0ca44c48ba10396169417f8ad11a250ca61948050872704940288b75065318cc2978328870315541c08a9f12922a2c5488633039616fc0a38d2115262a3c1fc829515290e061c0839308b704a40e286330b422cf21c9c98917ae2e3a1c0c97917ae2d9a145cbb5130a2dc431981cb0b7e051c6908b9d062a4fb416a83f916fe3fec5d141a1834206b416b81430aaa0b842af8051006618ac316828b155a20ac4178acb15862adc2df8291207a4ec436486c50e321b3c594916115b62b8c8eb8bcf07364f2a145c129051605a42018489025207142aa85490c5a227c4508bcd207a02c40c493a50ce205140a486f717b242fc1c9831107ed0a2e0e2855505d22eec46288c71806051c81e846b01ae056c331864902c605ac60688650805068631d81cd024a06b40d082d702860b842af80331e9e0a2c2fb812f15a60e040a3829127621b24361866b0eae467c978806f09e2116a2fbc28b0c7607342018381028e2d0a1c0c5550c561524316880f10222a94551903d0dde16ac55f8aa885173eec55041a1828615540d680510abe09f40d089b708d6035c170805104fa25640e282e905ae26941088169132e051c14881b90daa0afa0d0c1ad05c201442af827d1e9e06167dd894a828706b417080510abe062c16b814315d63044108816917ce0a449d891b5057d050e31d81cd08ca0b5c170854903420a2c2df89c70da21ca48348427030a2ae4108829124a24ec415f8ae50d92058c38c814307020e448db8adc830b073431d89c70e5241a421386a5028e16fc23282e902521e440ad85970cc64a6436185211c6a4ec41308265054619bc0c28246851718ec6568aae834318ec0e681a10b7e051c6908ad510e2301a0d0caaf03422f520d6c28b024a157c2fb80510066200c16a855500a218ac0d68c4917d630dc60a85bf028e084414893b10d921b1438c86cf27660b048b082bf18ba186463081a7257e348462741ad824a10342aa855105d20144019862b0a9218cc2d0840310de2174423903d035a15145a083450cd216fc2e6875723b21ccc2ed8c0c90bb008c25188a1118e0a7c42e486f83ba129444f88c510bb16c405348478b4218cc2aa85510c5640f42a28b41068a19a42df89c70b9a1bec3ab86c327620a4460190f9181919a65dd8bcd17c2084433448038aaa1544174862b05c6200c61b8aef123a247c6248beb038a04a481e846b01ae051c0ad86630d861c4c32493b12766058c0b5828f18ba3184168839b22321092401c2e90c6615542a485a1062a2ab4415882f159616fc81e846b158617343b087570e321b0c39993b32762176c56d828f15c60e6c8e390172575116e22d81048f93176c21a816b16751e4609481c50b9a1f243b08759035e19e435e8189047a0aba334c52f1d590a2e2fb80510abe062c0928033207e2f9c33482d50516103460882112352324a334c18b18d2168431980510f222baa2fbcf4f0abe062c40185f705c64ff42a985550aa200cc3158403108e19a47dd88a8908f3eec45546698c7607342538b411f7611fc5f28b5117a517de0c588030aa215542a9866900a200cc315854905aa50a4340863b039a119417485a110ae211c2df8147138e2cf42e68cb90d4a1cd43ab806f0bed211e4078811154e211c25348578b4218ec8d14847884e10ac555817f072e1082334c63b039a1194028827d006618ac2a488470cd2257c3df87c11356267425385bf028e494469089c916822702334c63b039a119413e82e9086e168433491a30c7607342328427085621742df89c70e6a17744d0879f0f42215c4d1485d8f361e744c8899510af3ac42534669929a252c2ee85bf0cd1211e31d81cd08ca09f4174854905aa1e344af878f12a2129c21b80d712a6252c2df8147138e1ca439a866f20d2176c0b184271fc2255a401d3fd0fe73eec5f745f78bee1b0c0828e352762028c13082a1048d186e05192dc8abf186c170812500a2157c54c81c502522dbc0a382d716fa433c0b492c50d921b1433c86bd031208f4154455f8c360b840928f4f0abd1b9e3738da28fdf0d2420e46e7846a36d230dc1250316186c37385550a92)) (q (ReplayFast.packedGroup 6 0x4d409280d302e600cc2a4815d05c20b5c206818b142a284c4ec8a07140a18e423281690b7e0a44928937314222834227870106d614ac21e8f1e83170b842a4827f144a29a44f38a310b7e0a44232863b042205a4928937314c6062c52a417394de09fc50b415d80a204d409280d30a9205cc16a81ad142a28645098a07140a18e42d0852908ca05720d6c2e904fe28945348a71146216fc14884650c7608442ee91b282e7034c0288135024a05cc50a8a1914264dac4ec417384fe28945348a7102e6279a0c5c43d089e1c0474a4173887614bc31b81c9211202c48d89367213a1c9c153861d0d46091c1308b548287378c4ef4135826a0b840b94135828604d49e88172826b04d40a1c17301a6062c028814305ae2bc45f68871182d04d60c580d300a206b45788bed18a2051c0588134835b04940b980a705ae103401980d306d6062c09e805127e2064c2408d45084e421c051932b26be051c8bd93a282e700cc069903f02e60ba40c5812500a218ac2a4829305aa103421b84e9035a319c6368bed182e11940e686370bba051c148821122a20b0462f86d10daa4afc3638c63056205bc13281b889d3029c028803309d110de069818b00a214140d68c6718da10dc6284505824a0a4c16a840d014e00cc069903f00a213a60c9850509010a4e05382e30066034c81f812509e613a424a849d0a32014401981931a8a0a4c081820d01b607da149c62b052513a602880330c56064c8c08d450aba158c24b84e9041a0a4e04180fb19be4e82069c0d305c20a4a282c1a31a8912263168401051627e4208c29b1c810fa6739840081a7034c14982d7024a029c2a891810066064c9e8855500a218b420083e90af6351410581030382036c06c92b7019227e496843e9a7a210040c985530aaa18ac317862d1f72184430a92a323b6020c96c83e903820fbc7d283e287d310044fc83f705360f1c720428ba35a1002069c403014e0a2c09e848107fe00cc0c985510aa6155431690870c2a15ec10580d28517100c2a8828b014d0e6e2a985550c5a040496a81050382036496c838187ee0bec1c040d38206070406d92b707ee034c72043818aaa18bc316903d029e475c342431587aa0f0495d4295839a215a0d0c1290f9105ce0c5812502e60a5454d82e1024a05cc0c5803306d60a5454d8bb300a22ed4319852f03420b542068b7f0bba16841c985fb0b661dc41fc875b233a2e8a14ac18b024a05cc5d98051052a2ed418a80b103420b5c5bf812907f205a489e814917450c560b9818b024a01445ce80b1026a051c5b84295831604940b98bb3062a01420b9c12500a200cc31585550aa20a544448887172a40f414982e105ae2a745c081c5025205a405881890ce23fd4366871d0e4e0e045cf85ab08222ea422781728703071422190c3175211e43e28bae865318dc38b4295814e15440928051006606842409181084e405c14982e105ae4f44225813d03260a549e28a92852b1554028829517222e645bc93851a450a569e380508527029c09285512302014401985450af6081c694428b8066120409291810aa61554028862b08c215141718feb03260b446a280d31af9064e102829282e70e5c82787ee814f049402880a702e609f413f894312820a2c170892d032624fc16b80c7126a10349e880b1042224ec09e81331a61064e170819312590a2e0b980a700a209f413f894112860a2c49689330b7e4a3c4a2428b928a18cc2aa893908d60ba42a482d5126a177410889330b7e31320c9c555127218ac35c4173824a029c0288033142e24c41418a1502e6284c502819305c20b5c4ec80ad140e071c9e8898f1419064e50285bf0aaa282c23585510a92286431985a10326276416a8723140d064e50c8545052905ce498805100660a0c50a817305c22764054863b05ae4d440b48a0682e7073c50c8173206227620b9c1cf0aaa282c06887cd0f9e40f43158549015242249b387250e4e1bdc7fa836d245e46e419c8a1102c610941cb81331419029e0928051006618bc2a4818b0516029c93c85550aa20ca413e89b913aa035c4cd819312ba0b5420689a90a8a0844148852f1d2e0a6400d801502e6045c68741939336051c09489d5032626ca194c12503160a2c0539279130e04941948b730aaa452c0198bb7172a154402885490a8a14bc5c683e907f2283c5d24329824a2ebc0928bb70c6e15545ca8033110e222481e81cb22961544028862b0a92151421d852f20d21c9437b836d06762ea437a8a9d16820fa214ac52f030602c40638d928517062c092828b24f20a544c38555172a11ac1708a9d02522dcc0a380ed05ae2e0214ac28b00a209f414a82e112ba04a44e692a51336051c21e9376852b0494145805105c200cc16b93d1027a0c1c14a827d1b850a564ae89bf162226ca145c2e10342049416b840d27a204f4145805104fa0b8406393d105ae00cc1838295129e25344a982ff042204bc6e0429584fa0a544c88b1113190a560e28129028e056c33186c31c6a09840588d308517029c17081a1024a0b5c206805103160a2c06393d1027a1554019829512fa0c1c4a48b1113010a5617080ad05ae04f41838295028e0ca48c18a8e865304a46988c79046a03b46a08b790c224bea14aca8b16d62c445b3428ba7da071409492050d921b1433c86cf0516) (q (ReplayFast.packedGroup 6 0x2a645b7845b17611c560c09237229a1aee14e8e408d6718ec03c90dd036a4e3a337c9cf127e265c22d89588abb168435d45058cf20642274c99b12ba4f0c4d4439393d20e4c5354437944a0a0450244178c7624b49b78932873729bc50b828112850cce49b8a410502282218ac00f003a030a14bc00923fd0a2e4e8895b13a6116c4cc418b939a275421f895c8303029c16e855d03020a2c053818b0102034c14b848101064d741fc831503b61f343ec8ae10fc10c561fc848101064d741f480810aaa4adc2a8839b016e3fcc20b83330fbe1f6c3f490c70fc50a5e2ae81810aaa152414b87dd0f9a1f643e894110fc90a5e2a4818b03021554053828b0aba10dc337848107fe0f5c1ea93d101064d741f48081256e1594075822f062a40f438a810102ce0a5c274828d2166082c3598505276910de3ef87cf01ae10da38ac715062919be5218a27142e506c525455d8e2e19bc0c58081014e0604145808307d2155495b87ef05be0fe424085510aaa11842ae841707351fbe0c0828b0e2e0fe40c580a70902020c9ae80810aaa4adc2a8856501d608bc16f828d2166492480b820b08c21acc9da8505082f18bc07d8ff30f2a0fbc20b47958c5618b4a1143338aaa18b4199903c8e2f1fbc0c0828b031619bc05384890aaa12041ff844927a2109c03785490e2e1484169825b1d0204045e58c2b180230c45648c21019a0b9c23491008e2b03ec19a90b48a0b1a24282466f814e06041f485550316020c040862d0cde1c5447188e10f291c56337818105161c540c54795873640f48eb90b48e2b0fe4053848101064d740408555256e1594075822f051a42cc92490170f2919be0c0828b014e0fa4240855507fe11241ea87ef11c623845e48b8d158e307c2448c29185e40f417381c508d6035c38a816b0cdd1fbe0c0828b0902062c1ff83d707aa029c041935d0102155495b856501d608bc14690b30f2b082c359857b276a1a2412d8505a56a12ec15381e11a7600d46f743e989fe14e42bd439394e645b4519428b831602040c08555256e029c3ca853904ae096c8cb862d08060e4c1f4828b0a091e560c581810e2f082c2bd4265955a2fac3428be08303029c0c0825b211a099428782df0a791c461f184028db310fc88b46bb8252177435d46b98bba35443ab46a3898e14f219ac62f022e48f20c0c18b014e0604169820504ba465c19a4685838a068219ac62f0a3206b4822417782f605da0d6c09d0a3106060c58083014e028c05f80b701f606b416f82d32166082c35188d910ca0cd42498021094a476c0c085b10d0a120422487108d0b124c25285b10802100c1c883e3084e1a1435c88710fe2228c0a389388d73050c44981470d711a1649089190f2a1fda19ac18b014e02dc0d688d910ca03ec05f80830d46082c85982df1d1622a40bc862f023206ec0b180a300de18b422f840107ee0c4438b83350286278c3428a6901e629c2342c4f71ee50cd619a93e70fde2f9a19acce726621a1427b88710b2e173c3b086d906691a1609482a70d091c5e22f871719ce4cc41508f13108e217246cc18b01f6029c05f80830d4642cc16f88d9092612942d885049273124c25285b10d7224e40ee88708ebf149c3af49399062245438d892491b3062c07d862f0386029c05f80830d4642cc0d680b71d16053c08b84011153120480b8e4090e313dc6d9486f839a32e2432c1dd02363a2a2b1c49b0942158a2aec55d11b106b617b81ac90bb45c46354847a2e249d2401c1150275062e0c590b9014d1fbe9d58aea8fcf0d4c6fa47958c7a07343ca8abb15ea17748b88c808f2b218438d8bf08f2339ac391cd771b6906b617c81ad0e3b037c1bc471798ce29bc578871b18d91c4609e8e4080db036c03646f589aa4832377c06701a51ae69808ac9158e168434246a38c5e3e92342cac926862b0a0a1c143147d146628c822c89e713042794265891609920c5c18b014e0a2488a810308e6036c14990b301a60832334c2df014d17de5148a3522c2299a2d5c5a50b4229622afc45b186d12260a481471785062e05381050aaa02dc05e80bf0aa60b4c12a857b02060a2483384ff040206f403284890902405c82985050315157644988170e1e2392282c1dd1c81062e053822f01d6159414484890902414c0c583ff07521032274ca45147628ac4b48a1a881b0a3435986891ffa356c20682a703c237bc0178cc8891318b420183e9091110de3e987e70fb6283c3ef440d9c36085466d93071c950e4e200862d07ee27e417d903c870304a48ba41439486050c52242c983b6075c12e42c1897e13ca149c62b0c5e4b1c2798265891a158a0dcc16b02d2303a0d6c4991935034e315862f01a5064e28b8348831718b41c04173812602440e1415d82360b2414c406580ca0c9209ac291228103be0778231047e3aec754832f19d5049604e81c281a713b40fb40a780a2049409a80d302e6029c019815d03160b8416b836b0326285429582d7081a120480b845507261694506419384fe28944f38a31016208440b48291057e1b443639141258a296c0d48ac0831700cc81f8193143228142df818a8327014413f8a2514e216fc2d086330a5e44dc30185fb088e17744f382d51461062e31985a100a200cc0c98481084e405c97f87590e76180c11a823f1c561464388415d80a2) (ReplayFast.packedGroup 6 0x4ae09581c51679157e007801d0191157627b85708a331df46e9450ba0de11e21cac403072a100223ec5dd02d20ca20dcd13503720ca6a0a85fe85871bcc39342658c7619120d6c2e50b7e0a4431386cb0dae062e96281af0585050e0e78142815f029c16e80ae823b35e408e874f06c20d7479840af8cd202ba0a1c0ab20f902be0c580af0aaa060405382d30652050c12b848120a640547204143815e062c05382d30302050c13280a702860b240c080af0aaa0b4c194862f090215ec80a820704ba06b428c80990026006c00f81c325760fbc0a842658a72099221bc08504190ca614c801b0abd0a2e2d081291c1d09962a981e509fe09740d685190dde14c4106418b815e1554053818b04ca29ac5238a1308d60ba41698a6d13ca15245178a230bba18cc2df82910e721b3c8e14265815e062c145832908fa099454c82e9086e2ab2046c5bd0292023221bc555159620a4416854927350996057818b05160ca42aa893908fa18cc0e5850b0252168490e845b04ca2f642ae84370df61be43338ff50d6e03c40b0455d8722100a285c45b179911f65768555188e11ac09480a717d2051c07682d318250ca6053855515de3124235812917d6051c07682d318290a2e0c580a7030227344cb82d30ab9062e0c5828b0652211c6f18637237e1ca43ad92ff0b7e276a194c28b015e15542b289eb14e6286452682e9019e1fec3ff8549145218ec8df87250dee0dbc394875b22ca11942df92f10e66173426a850b0b36168c341873d24560cbc055938e8517029c0c0892d1286251431d847d05a624d20c5c18b051615ac05785551bc63eec55280d1039a176439286f70c761ca43ad85a1233a2aa442b868108562a9c1948aaa8ad750a4145863b262a062a145c18b015e15548a5856b0cee2a7417485550cee2b3c31b862b0a92459419c833b15ce0a2c0a38ab08517073431b847f0e4a119407f864905162b5a2b5c0a715ea0b4c60d81cd01562192194c391086d062e0c0818b030b21746f18184831706044ae89d5031604a419444378a920dbc1b6831106721e52145c163244d06de7e591be815f029c16e80ae836705247d9919c815f050c0c080a70a920b4c16f828b015e06cc21b82e70b7e15ac4f38a3114e20a442ee8633036d15ae140876c8367072c0d9856b155e2fbc09486330b42378c90e8be717b60fe409e85b3232a2f522b5c1cb0c720a045458b6516ea04a40b485a1243a2db46f18b6f07f22dac2229365202106ce2a482e70b7e15ac3108af3157218cc14885dd27621b1436386cf0e6a06cc1614621839604a41cd8c190c661c3c7dd85a1180e304490e83f918150e6e0948147073515ae0a385bf0396152431c82810ad634847dd87d915260fe454c456b8502116c0a38b8302520e6e148816901da4ec4310924b0d8902be1cd80af0d662fb2057c56b050202ba2b5c14717022a745db82910252470c07686d10c4a5022145c5490ad60a2c4a08933125a24d44a2863905ce16fc14885dd036f470c36886cf0d8e1ce40db92c4851715242b586b91332252c4ce8639038a1bf409485a1132e48744c983f905151ae62a486b892a3149c8e8455d939e26944ac855d13051ae60a3856b0b7e25444a4895f129a4bfc14886b892a3116c0e28147168a26aa2b5c39b13a2266c4ae89a913aa071409482910bba18d48ba856b22a2062c4df83f91385157e14c80150abd24f62269094927303440678b928647051c7d592f103d61d84191820c8287029c16e81428edb276450c8a070eda281246cc75725fd1a6634c8e848287029c0c0825502860a5c0699201041922a60e2917890e3073c2ec4865887a434237ec1cd0c761bf442ecfbb1339211e05387f185ba27a431b847d05a628ca377c62f0dde415c0fb47ef84b615ea38bd38d20d11c5682380f48d670a045b9455f81d20cd227ad237229913ce2d085ce823f047c1d344e98896185a1c9cf3b1ea60cb469243238cd64412190c0590641056601e808482870604053820b0402081c27982dd0646050c2409053202e0b4c3f74143814e0b742aa84f101460b7c0ac814307262a8c5e58de317890e4e1c98aad14462fac09480791a110e4e35989db1bc628a20a1c0a705ba0e4c0a18fbb0abe2b0a1c9c5bf0fba16fc16e80a30a920e4c5368a470c664bfc235875723b20b4c5174393839601e438b9103019e44a20acc0a705ba0e4c5588a2717e22f245f481c700f205621c9c0a705ba0e4c5638a43187a30d40e38129028e18dc74e43938aaa452c05382dd01460b4c1c981cb00f2434a20bc63725810c8e05382dd09e2028c20b848105a60b7c80b84e906460fe420685cf0ec21d5c33c866b0d9a13d449986b7129513d627a892d126a1c544a244f589ea1adc319895e8fdf48dc337c2991c8110362d085a513810c8e05384170aaa120416e90530aca08bc2b984df07fe0c8c1d483d3081913a62748942882f029c16e80a30fde105c4a589971bc60b7c4ce441785ba13c416f866f1f76105a3f7c943254a25744e684e921760b5c4ea47dd839e1f723f2c72d237d1f7631d926489e7029c16e84f28edb16fc97f81690bba0a443b687568fb32a2c5468a9f1ff62a52145c28b0c7213d44a58991133a262c0e2844526ca2c9a35bc1c502521ada38ac291238513ce26f8501091e13cc10387148e2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e56d89e10fc21f8c50f814b14b20b7c4fb818714aa04f416b8a2d02d20a4415f86d10da61b1c3569141149e11c40d482b5056606d40a281eb209628340928a57048e09a431885c50b8641442ba84f1040e0a6c1488e871d2e08fc4d182aa84d315240538268848f182c4b741a9943e16fc52b418794ae061c27b8a38830f052c52c8a57143e061c516829115b627840b482df13ee0afc36886c7258a06a436986a70daa19e43ad86390b7e172c058852b048e0a9c0c4418782960b5c52c414b90ba29540a589f7030e091431a82d312a228b20c3cadb13c21dac36690e905a628b20a5c24510ba295431a8a1f15b627843f087e3045e14a40c3827f141a037452b80a70b7e062c2d08279145a07ac9b286030ee21b1c15b81a9035e052c0c781770c35091656d844713c1061e50f885d14aa2b6c2fa8a57030e04f42d985a10316376c7468a2d05420b1c763418794ae14a456d89e1048a1a9435386bf0ee614a42fa85a1055e16cc8d28efb1c72061c12c8d6c90bb17d40758adb14a62174171813d14ae16cc2d08ddb1d1a0b1c76382a11c7208140fc8207009e33e47378ef91dae014c5a1c4af0662193a529ca1f05a628b40c58a5690bb43940f6cadb13c202bc52b85a110ba12042bb8579084e148427881ec90bb295c6f18a52829705140a5885d03852b6e52b82e114b2287c0c582d5145921762388a4e824b089404c8124882b071c86543a1882a0e820c0c48108ae444c16e90e1212e11b40cd81a3202e2b6c33e820b1fde150c2bc818110ba27ec7764b3b967636525a0c2f515c23fba59ed0071cb52cee79d835f1ef92ce6289834a965b4d1c0e14b298942124c2a24b1f8936124c2804b1195ca0b22583c1df141e3c0c1508df695d70d7c7314ae78a5614bc6294ae58942124c29e4ae1893e124429e4add81b20d1a56dd08d221a0d1a56cc495091a140213dc1db04f52b4e00d800b02712b460d4938a800f074c0034acd81e2255a1c6c10b076a15fc1c6417982f2048234ac695042d2b2e258902f21de13ea46cd23b03c1062e14885bf0bba236436186cd03152a9681e857882fb05f45524ac1a26617f255fc3f90b652aae3b8875b27ed2aa626085ae954f123c1834aa582f20092550d1db02090de61bb83790c5a2a5e0e083f68bdb05fc85e45e98bd217b42534a958aaa1baa548c0df06f9293625c8a4c9513027c1a54a6989c2170c2534a6787d60f0420992cd093a0e82531c049012e030a530c5110a261072178c2a718f5023e2358467011e14341784a5b892a15021b9c113027d01961b98064879b0f348194a4d87620c148118a4988ce11a42bf8386833f067c829431988d611a418c4a47a04628fe233846902160e22187c3db061d270625e81e08ddb1bb432086910e7a40bc295922a809f013c2688f94905b14d485b44efa0ba40244e08fc71f1a032c961882d0a2a1512035c06b09dd28f66a7823d0462357251dc00d248128de007801d018928867c281f6943b127c2488544941f283c15382a31bb9285674d8ea1065e338a509ca131c923952277c4ef0649284e66e8cd706563362508cb370b422cd228ec2cf0a39283e6d382a51c7527162ab8fad138a09d2505d0f5053528260b490e9225e473a4fdcccb0b52168461249f993f223fc2d2892a93f316a42d088fc93cb08047d649e39c2237d41a78e0293a3093c063458b8b1e162c31849cb84b64bf24e4cd8b13923662242c23d090a49ba4e4c34f1b012716070822a8b0b3f1c2ab89c50af1160e2c285830c6127162ab84bf090208043bd82749387071c054818e9383417488d9008937714ec2bd49b9849e41724dbc1cb18fd26c631e91be88a7037c229810093474d6c70f4453a146037c7c985550dd615dc2bc920309c647dc22949a18aaa037c7c68577247e1baa275c4eb0c61266e963850084f7076413d455d8c7215724cad3970bf525564aa8e0a93271534399499189ee1742426c849109a00924c7c49700c91e063c08ed11dea0ef46ea498b8916125429f497f809a0c224bec5110a7d25be31589690ae925b687990f70dfe1aba4b4c4fd09fe17924abc0550ace12ac26a832f245925566f7832b1bf125067698d6906a63b7a49cc28122ad219613f9070896b12f425a46d7833e1b5a312c5210c490b062b982c0873f153c85f414d829a0e7a416c03d10592176080856b01be4ada416d097019120a62b082f91052064a3b6c04326b908e611c876d1b2608dc7314383920624341c188fa905300746c3480380c24ada3ffc4bf0a811fee02191ee8fb313248ed437189ce0dc496c46b9869e361228cc6b90a3240da3cac35d1d991e063c08ddb076e37323c0c3bb07723b5a3becf6d1e960cbc68e476d84723aca3a7c0d71cf9142e31e850a847718f49739068847308ec11c90a08477352411d8e228e6b351c11c8e1c8e1f13241b5400780b2001a37ec4b11f0512d625a84af1ccd1bee25884b7097a3d0237cc781097612f476b46ef80b2074c04780068daf01141e688028d7340dc1da83bd1d9d1ace00692448bb33b342ec8cf28d073bac11c8e888d0333cc77483311d9919de1449115020611cc032411f8b26047a322c0371985189625a84b28c4301540298e788bb30cb476c45a3a69e08fc6c9823d269d166e71882431ac915c66a280508ad73b3476c832b1dd1) (ReplayFast.packedGroup 6 0x12f436a47499b0e129c28a82768e434fc409989e68e3f143c28a908a8e03123490946fb8a3a18c21a1c587074d038e0718342896b1bec25a8e4f0956393236ac03b0da91bb699a8f368dab433418245098316304210bcd071f45000e11a82610a124abc001821683ab075474f42278a2a089a369c2512309087e24e821e8d5b029c2bc46738aae02ba30dc62d0af1089e9358227013209e21a1c3430dd517fe0a493bd22a516ee06e82788a5f1c84184444581be2a521f3d16313610db62de81490a9603441b6921f07cd106676382a11bb50f2e5838e50870b104c08f426989ee09a210fc21f20490bce02a82f30c8218fc1c2831e87230f2c1c8400586be001477f402980522b32207c51b08320d2a03dc497091e1402002c00506c23c4c8fe8de0800b001420783d901aa01ea207c3d3000901ee1b08e43054e3c82002c005001a0c22002caa700f601bc8f4812306b20d8429080a30a5e1114237840f060e47cc18480051e2111162978aa700f6048c1ac8361014601bc8f48521088a103c278830723e60c240028f1a8a5f2a9c03d835906c2103c18384cd1e320ed4788440fa3d240b41f5840f088a0adc786846f89864972222d06b1e39103e207832f1e0e0adc782440f895640b41f2840f056e1114721440f895638fc2078f04888b3c1c207c6ed063d01ee1ac836100f50e462c382b788260e9a03dc30722260c242468d0319fe002c03d92cd1a010ace2de899083db051c91193b0834b0adc53781ed0722069406e8277041e09e40f581ed144e0b8416f82d7056627a40ff8a3302d20a447e782bf25861b4428e86c70c6246f42388a5c8723250c14183908567069406e8277041e09e40f682e105ae27a4519816905650e4616f8a00858711c487d42b7856e07b416182d720ba412c06e81ff040203f482a853325350ace0f585bb144e0a4415f91b505650b0e0f682e10b0a29ac15b82d71f8e289c51982911afe27a40d28615018e10f46b882b9a4aa282a15bc2df03db07b415b8a730b5a29aa15bc1ed14d629cc393873b056e27a415c82c305ba2802161ca730c6e14bc21d85fe85731774a0b42b78e4e1cec39286cd0e521b1c0d282c31286037413b820f14e607b45358637087e43a451982d3140214bc8be85ff14ca05fc15b81a501ba09e40f5861d0bb6299423781c3028a0ae451342b794e60694161894301ba09dc10787250d9a43a451982d3140207b4535843f0e4e09e431b83910c3a176c532846f0386051439486c703d60adc51343918e763fd42ff85fd04820a940c842c394e607b45358637039e0b0c1698a330bba0e4439287270d9a3fd439d82dd13d210fc0b491c3031a0a942fe4391858607b45358391211229ca1c8c2dd13d10b0e0f68a6b039e29cc500828314de0b0c4f482d5233228ca161ca73030642247fb8a73140227a421f80eb1afe069491793af032229945198fd30266295c1c882c30b8e13f49129054858711bc21f81a50b160b0a1c8c43f07220b0e2f6833921120b0c7c741ed83da29cc2c2867283db07b44a18a73081e1614537440f8c6a0a0c50082d305ba28cc4f48a270522470c36886cd0d8e1dac8a091d114ba11141fc8a5683db069406e81ed04f106962ab8a6f034a029c16982df05ba06ae5198a7313d2177431a861b0a4e17fc3b586cd23860a4451341a5835629ac2ab8a6f034a0b7c500852b081d156e1d4813d0f01103e24086151dd50696539840f01ba06ac535855714de156c2b08549034a29bc53986350c3640342938a650ade1d2439d91d1281e28cc52b82d30892150c77941a58c5618bc2a4900d14ca05d449e81c303263fcc00581a4881f06ac535855714de158452585491286103c17082d505ba29cc5198a01014e18d42ee8529253e1d443a486ff0e764a742fd85a914ae0fe452e83131485103e2b08a4b128603442ab8a6f035629ac2a489e9038e103c81a80f70cae1bdc1b6833b14ca1ab43e28a728d5b18d43a9440f838e06ac535855714de152405382d305be28cc53985dd0c6a289c14891512386297436a867907f2295c2228b26834b113495e81a5078e103a353c48f0a7919a6263854083571a9c53986690aae29bc2b08a4b0c7a18ac2a487f114024a7c29487510e921cb437f873b2112462c4f48a6505aa28cc8e88427212a0ce41b681ab20e91a9e353843d05be28040e486690aae29bc2a4852b0a1519a6423866914e51a9e17089e88d4b05a415f46738a4e29ba30dca73088e27a2207c709027d0b0610182c104f109a631e871e84930b9c0a38672848b41a4884840e8297295c122814b15b6031c1248a55029624ec12289f705062b6c4f080a90a5635ac2a18611027a185416b8d6d1a66359c15284331abe1c045284249829624ec56d89e1048a27dc05480c708061614506827d1ac9091e13e80cf01ed091656d89e105be0b4c52c8a2d0b4205a42ee863315b627840a5893b038e09140558ac08297052c4fb82df14a629620c3c2a51c71052e0c3814b041e4ba40f6c1ff0195061e0a58a0d042228b452b82d714b216cc2d0824703da14bc16b8a59048a16cc52b85a11dea08bc4d0863302962b6c4f086030ee61a9c0c38adb027a376c1178237054235b476386b31fa2118414e85ed093a3fca123ca59045e2954294827f0a863bea0d4c63512a1061e058852f0491)) (q (ReplayFast.packedGroup 6 0x16c424c82d5141e287411c9379108a062c4204a0f85ea0bec0d18a0e93ef11444d149018b7e2282411c46908ce240240cc4f71c5113be17484ee867b063417b82f9067a120440e881908920fe4413907310451cde06880cf0e6d1ed617c82fb0f6927169e68fee937311d42004993828e22aa49ec5bf115520ce41b880d104e20cc40882e90bb6264a408c5bf1021240e07a87ce91cf0ddc3ef48bf803e004422b80c2916749dc171481581be0dfa3ebc2e901ea22123d3c313073d1e8649e825c8f03152c2a6873791d627dc4424735831a14f211dc54b047506fe0df8630871f11a4233838e8e2b06440e3871489df03d443f44a98a421cd20d7ca9706fd063617b82f913c103d607a818d0e6e06ba1b4c55709dd06be00880230272128c25482d3053e27dc24882f505ee0bec2d881af11e220dc49588d10ff20b940b481c50252229c1489179028e377c21383e308d6128c24885b105f227e470283691cf906be0088023027212a416981af0f0227e425184910b620b4c51c84a300460b4c14f87a114a220023d0c169038a04a46f48291113222ac2ee8633141506be25482d3035e200452887d6835f128c24885b10022008c09c82f505f60f8c21384a905a606bc7e7806f0f0204a451c816102d219947fa916e8f032054194c83b031620420d7c011004604e417a82fb07c6109c25482d30146096c4dc824f211618b40d788331076149c99941af85ee0bec0e28129260205140d7814907ee22fc48289030bba18cc2938328895303743c084a904f11e069e687811f9e0374008862f05c63e9416384911f2a128c17a82f7041616c41e58dfd1b661e8419588188f430bd417b83cb1bfa36cc195889511c6239c22d87da8f034f3406e827303fe3f3a39bc18d01ea0b5c00f82df01ba4354254c1ff279a3f3a0d0c44b0ca9063607a84a30922007c24f82f505f60b840c689a305ba0b5411585b120ba422c50f80a707c627e43c0418d81ba007c16e91bb03fe068c7e740f5945a03d40c681a109520b742488011003e127c2a080c50b6d1c5e17c8b40895312a40d08833003e004417c88370f8616fc31c81cb028e3eec690882f103e11540618b40834316140d0882f0f863eec41b41a18922127c17082dd05aa27120c6c0f5145a06341708810831b1244008818d1f2a20444208491003e127c0d182d50456151411c418f85ba20da0c6c2dd102103d651684a9084e071c3d080f505a6063c0d088ab112204a40b485dd031a19e43ba9027114d06860c784a9028e071c2138129214e02ac0c8418f81ea1f4c16988010fae062c3fc40f58952071c07a88750306128c248849f09320be417d82e327824de42f681a110b503d60c78585095202a40e3842713ee03d43d388f50fbe235c31b80790c9a06c438b40f591d61fb439b80d111ba01e407a865b0cce057a3d3c1c70f4e0344054842705f20bec31b90890e2e1c9c7fa9083245e1eb403c87b58fd217b43eb47ad85f20bec45985ed11b51e9e2c28491093e22ac48f854520aa13c4495863b24b5063e25480a90306007c00880c1084e27dc248849f0a7e063c141852b1ad5063e054818305f20bec47788a5031e24342f682e2831f0b9c068846b038e05ac0c786710c92051c3fa47a1945a0b7c0c1801f0022030417a82f90f2f18547f7478fa08e48ba39bc147114116de17a82f91fdd12a625487b10b0a27dc3d38491003e127c00887a10f2e16dc3c7845905aa068c2a287368b6f1e5c248801f093e00440c180c10b6e1f0416b86150e6f08ac7ca82388b6f00440c187970f6a128c0118491093e17d429487370a7e1ea40a085b702664f7a3d0c4a90f6216143da89f70f4e0b7416982df0f1e1e843e0816914ba18d439b87a9141607143c547378892423c3d644a9949e1e3c2548a5905a645b43d044a989521ed4527801f093e00443cb80c10e6e08ac52a861505c5295682a820704711cde39b8727149e1e3c17d82f90bda1eb416b87c10c6e4a5a39bca4f0f1e1e5c17d82f90bda1eb40b58a5489531ef431e8427149e1e3c0e489f70f4e41a4396854b08d6295c3d082e509521e5c52e87370b7e1e7252ec5dd14b30b7c3e044a994ae1e8431e8427149e1e3c0e484a920d1295e527878f05a61e5c17d82f90bda1eb40b5863d084e0724834872714ab3fd421380b12525293e3de82e105aa1f043ce818b0f411e8e3d1801905ea004417b80851a1528b65278a2c94a7294c48d863d1245294e31c863b122d29460c587d2943f124424f82f505f20b7450f49c58a8a271250fc19d143d293e16e82e1149d1e0617a82f905f61e047718ef51dde101c47b49c5a0aa08044e24a4f8922007c24f8011018a15144d04a4b86a23d7a516c01f0022030c5164a3991221f5c468845b11a9195617c82fb0ca928b617a82f9023a28b4248849f0a82151416b89c50402418a516c2df1342094457085570ede08042bc4a1f8a7e0472507c19d07c5282e09985a91e85113622689a293ef158417b82f901ce0dfa4f0c55506ed268e0ba914493430bd417c811c9323441c86490f28a17149c285496f8b4228f24a8cd07256e09e2304c6090c611d262638748927b0b4c116485d839210b482048479c1e0ecc7b843818522071422383808fe3155440143cb941e0f2a3f1c50f0a2218c23f0c147233d1d4e24592208dab) (ReplayFast.packedGroup 6 0x32425684ef0c6606d433c87750bfa06a42cf88fa836b01f431982c1005606444fc85fd0ee21d6c2e68133036913be16082e500fa00ac47f893d11ea249c23586390a961ce47fa9382895b096c2bb447b80560bdc17d919707ee0ffa214c1830946124401582c10b5e01f400f82f500220be406184290f521f042cf8d951e760d4c7b244298156109c0b484a3092200ac16085af00fa0bd417c8fef0a42473c33c877504ce23fc31991d084cf0bd417d826688130bdc17d81bb07ee00ac1ff440780560b040c1846313410e7e31d8142867b18e440c42c182760b04240431787ea171a0dac07d005606d2160c13b212e0bd417c87810f2d099e6bd82671b1906d62df8898831f16fc44e407d80fa04ee015840280fb00ac47e818f005623f4251802309220bd400882fb00fa243c0d0844d0b5e3cec79983b5027637ba03ec07d031a23c417a82f9218901f601588fd0946007c17a801105f20bec240807d1256425c41b81b50f7a030c0558fef1b1a35ec90b8267876236520dac07d12560684487802b11fa0bd417b82f90e3a23c419d8f2d031f0bfc471407d924600ac47e84a309220bd417d85f50a4e16bc5708f7d1e720ec47b7402b8056189c48d818f00561fe4203890f067a20dc2168777114d00ae0c7807d05ee1d3c17c82fb06f2189c23d863b04ce101c17a81b509e20c5c075802b073e4c9c39487250eb61bdc978889d112e0cec87c8f471e5a21e419680dd1f8e0b0468d439f8c761fa43ef842908ee1c9437b8408862f18ec00c8011010a1e2c39487250eb61bdc18b839f0fd21f7c204d0f912050e7e17c92f1113a1e7439b8896862f4bc444a41b58c4e0bdc3a782f905f60de40c7807d0aca11ec31d8267080e006417a8011036a02143c58d0b0e521c943ed88db112a235c3ad86f70b7e4e549788f2f21f217342568692836b0bd417b80eb13761ab42b5802b8fb600ac993407d85ee0bec3a7862708f6099c0c7840705f24ae41bc84ef01d618ec203807d264e11dc21487e880fb18ec232840705ea0bdc17c82fb0e521c94333802b1a1601bc03e87e90fa61f2c3fa87df05ce13dc2a58f6d1ec21024399407d880e1f8444e88a5036a225a015c7250dee1ca43ad863b0fb6225446b814725e23cbc3cc802b062e01f41cf44ef8c76119400c82f500220bdc042878b0f46342c39281cf0fb6237c46d84ef112a235c37b81470b7e152c068864912e61cca0d7c2f705f20bec314862b035d1e2e99388710f151e660e68e9c8f030b7c9e641b5a64e1c9437b833b212606d48c7474f8c4e100239bc0790676346a313d3d1031d11ee0c7890111421fb423d873714a6245c3c08627105e1d3c33587610ba213dc46e474f8fda071445081472771189e45084071212119c3eb890105b6231c2ef82910c4e1b2c9d847378e9e071439b474f85f211144758147080e242423387d70f321b0c71a81eb2096221406b864902d605bc3a7882e8f33198c0ad81290e6f0b84417447b8fda22840a3840712121ec40e5847b0cc6440c46e447b8f621cdc23387d70c9211ec0b7874f85b6231a38cc6730ae9195617b82f9102911ee41787d70f6205ac39b8648880f113c32a426784ce0cf6170818e84cf063c133802305ea004417c82fb02720f8c16f93cd0c223fba133c3e5031e1154200418f894612442d8818f125620044c9826710ea03d444682e9080e2414234847b0e320cf448f8457089220ec4898129101205ac3a788f48e33063c4958801080e26e223dc02305ea004417d83e305ba04e2203c3f911563eec48f4267892200441178f95031e24ac40084a30b62008c00c801f093e0bd424c82fb01ea08a4455829d03ee101c1f18427067a099c20581291076115c48f863b08f6271c394440b9b4636fc1518dc884cf03d4446899305f20bec10888d50bda244c23382d5107604a48bd823704cd101e117801f093e03d4114888d092200447ca8023027227dc48983d7080e084416a88d4880f0be417d840b0f321ed420387188f6b3adc1518e928f333abc1518e8e8e333a541518eb888170be417d8e251c420f5c2038e2684cf0ba417c82fb1b5636846d7840b04ce39f219ec1cd038a247c22b883a831f1c6417484a30922127c24c818f0ff21f2c31992ff0eae0cf43f683f9255211a43da873323b21e623dac54d0a9e1fd40c687de867b1f2c97f87570c660ba417b82f908ca378c3e189f70fd2176c39985490a9e239a0c7c7c9094612442d887b5031e0cf40e682dd0c66008c17a801105f604e440883e325fe109c801433d8f921c643da818f0c66097c25184910b62008c17a801105f61f3c09c8811105e0f8c97f83f908921d5c411833d10651f3e16e87c88f6b128c24885b10022008c0c181390f920bd417d83e3084e1c6c09481c50f6a18cc2d0845b243a22841fc889a8f6b229c8bb82d311a11e662ed87b48e3321043e480f50f9e168431982f705f221fc406888507f2220c0a4919d0ec21c6433593b3136e220438e8798901b03d46f182dd1019210607a888890130bdc17c818d0e3a22fc38b47cb8b7e1f4a3e4c4a3092216c4011849f05ea126400882fb108204e41f18a0f0f964de44048de3038a04a443187c90892216a507c491002221047ca801f093e03d41148491002215140648238908312440088f95003e127c07a82290946))) (q (q (ReplayFast.packedGroup 6 0x20b20bbc01102ed117600885b882cf00440b344598022472222bc0110bdd113600890508887004481e444180224092217c0110bc910ae0088768829f00440a7442980223a2a012c0110049109600884a6881315b431185c8880f05a409481c50b7e051c14882b50d921b1433c86bd0d9e06241548237057d10169ee92f4846708cc1188d588467388c1198d48847b08f47c3426d84da09742b8423d847a08fc6cf4187830e38b21fdc1dd03ae07641538e18874307740eb81d91b7236821c1c62b0af10ca631a8328856718e4159437f807627021bcc58f07410dbe1ec91f28047025401140e38ab2038a19dc01104be039c82641538c66054a194c28121d50c4e2c38cc086070b9c88e43018d0638c20b7c16f225909263988249107d0bee06f86ea85f30084007813885ef0be421f82f685f32094215882a85ef10d448342f58baa176c2ee92bf11810b66249800f1f2d0af6436818b108509ee0b48a0a835b18dc23f40e781ce0b640d6913b04cf1e6c3c48fbb0f7107b629f8238835b0b648ea81db03b218ac317876f01d6075c249826713360832073c2f505b2039c474827b122a152c23581dd03b2076c89d91d504e61ebc31580cd037a0b4444f88c505ce1fac48c81cb0c7206b41488e91057a07b213dc1d903b61dba073c0e70ac209ea17ac1db03b20b6413991d5019a15243b7913b094a075c249882905ea0c5424082f708aa0be217bc2d9227607640ed876f23aa09cc252849310520bd42408315019a15240eb82f708960be65728b110472219c402879300a23ef443942f7801e124c7cd82d9227607640ed876f23aa129441482f509020c543cb846085eb124c007909709022b9422b8f9b03463fba175c1d703b608e2172c53b062a0b2216dc3f1064d0b6643b87cd110e0b6c16c887b0522062c9d8888b0d8a0b8435e880b02520ab216dc2e505b6222a172c2e505c2202a172c7cd05b6222c0c1859703ba00840eb81db001e04a409c840b05ca0b7c41e8da50466157c69642e583b607742cb81d708160a8c16f883d0462372a16dc5a1110d0b6616a82d705a620f40eb81db0abe2ca411c413b82fe04ea160c6030c32180214fc3130dee1c4c1b786231ced099e0078017010906d610b92e8835f18ec97841a1a0be4a248a9418f9ba206361538e3082833b6c773834f1d9904ee0ee81db0be20b4207acd631d960d7c770407d897e14f2015c4b90609008e127851c803f02a41088d5480330cc47534011802206bc01584a30922007c2da8018803f0bd417c82fb1e5a0ec47ae401985f23d92008c1af003201f401584a309220bd417c82fb0276004420285ed034216bc46a859f02823cea008c023031a06bc03e802b0946124417a80110b5e007c2cf80f5031e3df41a88f3a831f124424f81b481eb0bd407a8266803f244c19d88f480230064011813b031a063c0d7802b0946120422c80110b6e0b0429d92170676209c14f885a8023116400f801105b20322160c023031a116440e81af0056128c2db853b242e214414fc0b104cd063e461833b116d050617f87ac804706bc00c802b05f20bec01188cd0bda24340c7838305ea0bdc17c82fb06f223bc19d8140831f01f40d785a50056128c24885b505f63dc20a0c8df05fe3cb207ac3531e75008e07a8491093e0a7c0c7853d05ea06bc17d85190056008c00882e102810a7e01584a3092216d20c7c1af00fa169417a82f91dc63bec1a88ed681eb06bc00c807d0056128c24882f505f20bec14f85bf112217b40c780f50b5e2b8449e859f0a4e3dac1728f44853f03d438b81af003201f400f8011053e235416a82d301910a7e2938aab1aad03d600c829f01ea21f413f82df10890a7e248849f05ea0be416c82db0a8227120d7c02b035e23fc00c82d7117506be0158019117606bc16a881e835f0a7c0158019117617d417d82f90bda06ba14fc02b003222ec2fa82fb05f217b422e84a3092200ac2fa85af05f60be400c88bb0bda23dc21889f9053d06be0c18461090100660d78019005601f40c58898853f124424f82f505f23da479f835306a227247c081b584b6151200cc07d058206d40d783290576008c251829f0882167c248802b0b5e006400f849f05d60bd424c82f705f20bec07a822d03ee0dfc7b48f7f1e7e3d5c7908eb91d06160408683010606137428686ee86ff124424f82f505f2068c7f782dd0a890b96248849f06760d4444b87351ef906be16081b510760dfc03e893d05ca101c22689a3123e109c232863b035e23d423b87250e66153c07a888c835f0b040da883b089a0be417d83ad005606bc1fd4407858222ac0da883b005623fc03e8913085e244c2038639124e03d40c6888d18ca23d2203c0f5111a101c2a7854d11ea0634493440788ce06b41bfc2f905f617542ef83ad122506d620485dd0582060c01581b508c20dfc25184910b5e01f42128481081201f43198169005623e40e486d90c9a14840518406884b18cc17a82f905f6167c7b48f7f1e7e17f41a983b30a0a1dd20dac1b50bba10260c184a3092200ac16085af0046004447f814113f204cc707437f888e110c47f41b5830601f4015801f00220bdc17c82fb081218a43168425083a06f4213842906fe06d496a440985f20bec2049145084a18ac21484270caa060c03e802b003e004423d81b58146) (ReplayFast.packedGroup 6 0x3c00b808501d2039c0ee802103ae1fdc3dc817511c1060e07480e703ba008400b81d7001e1e6c3e88085112605d603c8cbd003e04e413e816a81af1e6c3c480d70f7e0b7c16b82e10f261e7c203878c81af03a40ee802103ae003c0c585a10f3e38e416a80d682df1efc0c5879e82d70b8416e82d5057904c67618eed054638c200fc1dd03ae007a07bc01703ae124c0ec849b001e03da074c007002e075c24981d90936003c07480f78a0210da074c555094a40642bb401f99a645cc6774007800e007c09883e70262001c074816b210a007c073863d01ee1d44898835506b240120b5c0e711e60b7c17082d7109e206c20a88b4826303a4003801f01ce1e943df82e105be0b5c3c687930f3e072413f821121e61abc396939081d3001c00f813101ce03a43c690890e561d343b2879305a645b43cf4131800e007c07382810a9a073c27540f78e5a26c200fc0f7000e007c00e84a102620b741a48a3705b2142a098c56502620c5458841318aca075c249801d0942076c00780c103da201207bc0e701ee033c0038281003e097c2b2856305c20b7c16b882b10362014409846d02de0844412896d201e179c22583390d5e18c420e86ff07da208483c881681ef007c003878d01d20b843df40e981ce0b7416a84ef0f25007e073825f000e15942b1801d002e03a400f80f70f4a1ebc3cf813102d61efc3cd818b0f7105ae16f8792826305a423680e70a9a09fc43282110f7e25b487983390d561aa43678747058a18642ea85df0ade1eac290844b083a18c430b83ed062503de003801f026200740c1800f018205ac0ba80ab038e039c06782810a9a129424984a1093603dc32f87510aba4de20bac1c701ce0a042a680a9082a091c32f87510aba233a0b5c5650042005c249801d0942003c2a082eb109904c616f800701ce0a040988183094a0084249800f02721ff42d8816383ba075c094813b9bb6372c1518da4826324e407340ff852204a46e540d78272106200fc2d3003e035c16b887281af007c06b81c701ce04ec05482470cae1bdc16b88f321f2244206bc2d70f7d007e003813b01ce0b4c49c863501ce1eac3c985db086a14a48008764800f0b2407f801f01ae001c09882d3118904c60e7813105be0b4c469843f10ae233a098c2d31025001e06b801f01fe0b24073800710be231441580a902760b5c0e38247120e247432c816b05ee049e7fa89c2800f007407f800f0182039c06b801f03ae076c0e78007100a204c13e813b05ae209441c84a92341001e0e780e7000e049c05482470cae19642a386f71fea1cac8448131116a234c46090f7067210f42f392930322058c0998423089e22e2098c13b05ae2442093c84302762162003c1cf08ca039c06782e902d610b40938843109e1e1c16b854f10e6422431b91a10bb6105c3bf8725048a217428387330b4e001a093c1cf01ce02a43c7824681af007c07f82c901ce0ba43c687a50f0a1ebc3cf81c908d6035c2a7813b0f5605ac21682d30f260b5c3df90890c6e46842ed84170efe1c94122885d0a5a149439980078b3a0fec19f8131024e1364003401f803e03fc16481b702ea0b7c48c891d0316227a0dbc2df107220d40c5880e82eb05d400f816905be45b41cf892882eb007c07f82c90f1a1ebc16f916d0f7d007e07f82c903ae00740ed800f0182007c0ba82330f2505d607380cf04fa2014427885f038e05a4235886d0f8e0924993401f803e03fc16480e70f1a1e943d78793039205a410890f30d5e1aac39686cf21c6186423f401f81fe0b24073801f11d2217c4158211038e02a487990c9048d007e00e80ff001e03040ba80e703b6206c00f884e82eb05d44028021002e0074007886d0f8e18ec09491c5109905d60ba80e681ff0b24073826705ba0b5417080ff0f7e21cc46988f3123a05d610880ad132103fe16a82dd04ce0b2400e80e704be005c07482e501fe23a442f88c5042243cc35586cf1d6a0a4444f40ff85c20b5416e82f9116a0eb445e888f01fe06dc2df88ce81ff11c42ed82f5118222e40ba81c30faa051407f43ad85aa0b7417082f9116a1294010801d09420f9428281b70baa176c4608349212a0eb4228902c8a0b16f446741b781ce153c31b846505d206da17cc1cf0bba0be484e884e85f3039c17c86af21e6084415e42f98c6e1f92172c0e70f4a1ebc3c9879f0c6e177410890f30d5e1aac39686cf21c6069c23f42678592039c16e82d505c20af413e82670f5d0af643982bd107d0b2628282c90f6620c4172892505f22324490818b11450be60e380e702760b4c485886702d610d405489c3208e091a172c2c90f66141441881c711da039c16f886704fa02a412386570d5243cc10882d711910b26282801d001e0be416481db03ae007400780c127b208e4402879305ca02ac6b242e5803a003c17280c103ae076c119805127b215da164c53b01860b2217cc505094a124c2d881dd03ae0be4720450585ba1412285cb291fdd141600e84a1069228dc249800f05c22ca47cb8fee89df21943cf406980d24ab2114c0a10a3e08a213dc5dd04f509160b581c9048913ae21d850a89cf072c03c86610ab912b627384ea802300443a444a78022451a10fc011043d128e00885e8893f0044534417d802205f224cc011154912460088ff888f700444b444778022)) (q (ReplayFast.packedGroup 6 0x168411e43bb88c6117c1e085ec87731acc8a641b7836e08c411fc2a1054e3a620dbc23f054a338473481b71cb108fe66a8e3d036e3912113c22707760ee47a2823f1ca1089e24d82271f010fb628885eb084908d661b823518790cfe16185c5084908d6a0f8a448457100c1f183ed08010046831801082e3062c61a40a1948a28ac0c58a1a80830c0c1f14033803208d42b140118066004411785a68067004411780a105aa05c402081fb006505c6117801101420b542b78fcf009e0b840fc8d07006605c4005822b092a0c946858276862f16dc18b82410bbe3e0a18bcd811b3a135c65d40a1845e0044027854f03f2029c2dd8b0b01420be480f82d70c2640a408e40a1845e029c00881f904f2038419f851d0b762c2c8a48d07040a013c2a7825f0bb609042778563062e173402590f10066122c24782d70b8e02841f285188b9b17342ea8ccf09ae37d22efce851e8a135c69545db845e029c00881f904f2038428e85bb161645246838205009e153c2ed84ef1a160c5c2e68d3f1962135c69b45db845e029c13c80e10a3a2c2c683804f009600cc16b84ef1a1602846ca4077894601da2eacd3f0482384a23fc3c5250d00ce12f80e71f2a1234019847f045515be2b790208b9b34bc1208dba8b7b1f9c70145b99a6e35041a88d388b6f3a141208d528a9f08bc00884cb1f2a002c2a785a783f2167605382748a9f153c292c2d724d513be1d6832481df03bc6f98ccd065a37ea077c0ef06620cac66240ef99860cbc6f540118a4a004407781ff09de168a18bc31702522b14141894e89df08bc05384ef04e9146634c8f5a862f24dc1418a4081df004407785a2814302842d0851883eb181c12340ef841a07d411780a70a4a0044961859d032e0b54170831701de09de05082770a32062c5fe8283133d108e251817d084506de02a872f0c9e1b7c14181b6862f09ac19f929b0386127418b459d845e1494063459b9ae61b9a0a8ca3b018a05440b9451b8a36091a1b5c36b0801149629280ca8b2b0fbc2ca458f81060322077d06d00d603ba2c5c395024115fe509823f0ac515be246929a8a532e2469682411b69089e1de83bb1e790046008822f03fe029c9fd82268a4b08bc05381ff0b75089e1138274862b14542124277978e0a0c4c6422380360542060c12f02c1004600880c1041a08bc0538315044609da18ac4c90a490046060820d03e607d411780a70022088e1358232814326cc1418c388023097c0738277013a00440e18fbf062a0fd41f7833f048e088c050860b12fa107c809431583860ffc18a815102320f8a1b5c25f01ce08ac0a7836a813b0b3404e926a86d70b340e140c1845e0304264852906d5030611780a7258615bc4e58fcd090203042bf82d70c22160e15c8e408aff14fc3808e411fa21c42060c48f098e390414e829b001a0b540604571a7e21c840a5456fa49e422a0ddc60b048d05de0dd81770249158e6938fdd1a220cac68b4019942a158c00c8ce48ac70cac1968ce88ac315142f1842487170e841c585448a1b3e8c7f744d78a1a09fc26b4559813e02ca2a7c4cb24cd151e22f8463094650320ccc199038514b66d18e2b054a387a294c71f01d1149628a822f0a8114664da82831875004617c80108a1b135c14192da8a1705440e14089898e0222283c2c308990dae283836b2585141e02480c48a0b08bc93d8495012a089410681f700124d4a278c04321d9135e02984d7005e12bc34984f904fa1d02277c03d25c513b6298877889d7296c28044d9859207da20cc22f0a85061e20c8186895b12b40978133125912b649d812912a512a62d1859b1dd51076251841c894b18b42bb4419854e106224dc23f046a389a24cc117038511fe00d84a686030a9c6e842379a520c02119d0af014608cc71882371d1111de172829c88e3128c211446d897e47b2228c56b10061a02227c4430af6419c8f58104888749842648aa0886f19dc2ec442b88a210aa21ac4e3267510b61da8d2480cf0b9c0a387ba80c7019c03181c2882f15fc00f4415803604fa1f0c3e11965101e01f826687f70fa472b8b3287d314ac68c434986920d1c28d842087cf0bec1924069a4aa01a21d6d25509590e8692a87e287174954304433fa4aa1bea18ad2551659049692a8124862749544cd4173a4aa05ca181d2550b150be692a858285ef495451042f5a4aa3452175d255258d0b9692a90f48233495408c42d9a4aa19f2164d25509d90b1692a8fb8857b49547ea4267a4aa3e92124d2550e11091e92a8630838749540e14245a4aa01a4192421187b647a20f6c689036f190c9154191a2fe27fa0c1c3d30a5d05b60b6830282eb03c44b0416f801244fa0b1c03f027103de24e848f0a8103a6264854081af002491c408b87d2110c24c857709fa11da010c723054e022a00fc10b07660e2a00bc0a92245001e0c1800701ee155400b81d703b2003c042820d09e205d42df801f00421e243ee87eb090215dc21385210c2a1ff42d092ff272e0b02010c0e90042003c06b807902de04e40b1881682df0b5417088af031623920b1c0e702c60e6c13e88af05a6212206bc0e901ce077401081d703b6003c06b816f02721e34094840b04c20e820b7c2d505c205ba00fc0e901ce077401081d703b6003c65e801f02720b840b5819d04fa28f42d087be82eb) (q (ReplayFast.packedGroup 6 0x2cdc598871b14f50af624a849d0b8e0af2034c3ad00d1027e00d809f092112d60be8a8889230b64285441985f216ba202cb3d1a910dae6e882a51d8502d600e80b4848b40ac75e8244859b13347cb428789c2171a0f3c0fb1f2611148fa82cd20fd03860948dce816b02cc76e409d81c2027495080e1013a011c11784ff1f29027605a809d20ba4a8c14380e124c202d488a84ff013a08bc0f38545093a14441d090190482068c0ce84810455079e143857301c2498405a84fd01d6004411786110c2a1be416b82e10cee0ee42ad82b903cd0a1e070844f00223ebc141c5770aa23fcc7f8423d95462b1c7dd89de816b08bc04e80e1041615ec1c180fb0106020466f85790a1e08f45948545091e090405a81a3092209de240840084831acc459423d8aaa486493080110c2a0502070c10501c208bc885809d046508960c58a2281c3041404e820504710276070809d230e0da4065918701ba025428a822f01060daa04ec0e1045e08947e785e10139089611780e10a2a07fc82584b4807300e46d240e181c2412c2ab82010ae90386117885310d615da04cc1cb12b10046117801101320e5407041a785ae439a04cc011040e069c11980e1002212fc117823d13ca0264112926a847b03841178011097e439c112c2d70835070679d90911bdd069e1178011034e03847e689cb0902100c93084fd0ae612fc0038041084a0e8480c822a81c3004410380e10b450496163829b093a4a6a070c22f034e04940538011040209e4070911f04ea081c20c8ad925360b1c16b8282824b08bc0d38419002209041038d45047a0b8416b8125044a070400582670a0a14a211ec1a7080a08bc05380110a820c5c11e4241834e1064202822f0022081c7e68241050e166c28282e105aa09dc2a04287845e069c7e6840524f6478c246849d05aa0b5c2d885050a821684143404185f20102284c5450d661274288927689db10948558166834f069c4258010834f069c0ce822f077113ae31c85d0897318ec3198c68834f00440d3884a896b310c0804283862e3902099c133096a052a099c12f026627620d3c283045e00440d38394880f12e425e86251cd50fbe260860706250c5e26082f90b610a0e0088207045e029c10085bb034e34a411783170021069e11780a70022082c27e84ff034e0b8405a81a3032e02ec833848108322ca42a28289093a0bd414141a7802213fc11780a7040216ec10581a7090215dc88a91870c2a0fba0d3c22f014e101c171841924c2184430a860b034d106611780a70aed101e008820b09fe08bc05382010b760b5c2bb9187222a0fbe359855f08ee09f21f6c3a903cf37f41e58cbd03ce37f41e5832d19790e5625f84ea862f2b6493d428388060094226839505060f8a04ed185013a03640e14023807a008a16dc16f22d10b3605a8b290921004611780a70af20042154c3ef0bd9055e05a84908033100496a9197020211cc0b392d9072a0fda008c1570032081400885a282ef0e540b340118022006401e822f00474c2c16c815880230064102801902ae08bc05380111a5203ec01e81db004605dc93d8095048e070c24a849d029e171a118c5f12679055e11882a905c20b5c0ab42a9802208c400c85310da600441188541055208bc20280a700320814141896e855308bc118801908320b842764231846200641028419045e004416b90e70465019e09481c502d2019a118d261003203ec11780a70a861854308860b05c2120412384070455069e115824683133e9c04a82d50449055e00c806f0022146420285050482051c0c4829127621b24362866b0d7a1b3c0ab82a9034e08c215fc4c70e0214fa157c17301910a0e17c90d88447004c111427f85b60e820b8cbfb02e22f1200cc019045e1ab213ec2e3244a0fb4168401980320b8416a80110a3a09042a0840504ef062c0c4c189134e09f45bf4189850609fc4bd40198022147400c82d70a0a14641208189080a09dc13e895b27c2269a13bc98515360e6c5bf4189850609fc4a4897b038a02c40b48291031219d433886bf0d9a0aa4118c231057d09068b385088033004428e8541045e0b8c2a18019059a029c20285050a32077c02781f904ee168418b82af0d821afc35e866b0ee21d640b081530b9e0cc41208d808a834d5c141827f1311147600c81048a334d2c141827f12611416282934b02524fb2166c019002208346a282cd059e135a284c99904fa2dc2282c28304fe353213bc2f9203d006600c8049002208bc9418f9d19be122c113c2f7041900ce5388a6f1462062c5124019845e089c751822f0032011c113930b25c6031c2a180c505aa05cc8108277091600cc1f98068896b04a45494227844e0062034c069064d089e810848f045e011c66f81d70512040c0b9816701920b540d1819d053612042c541b798ce14245f34019802208bc28c820d241214147e6851d03ee0b240db860b0c0e00620dbc519002208349048505045e3f3428e81f71316122c24b85b10033166c25a8019045e031c51d92fd05aa0a6411381b707951476004930b00c51466008822f041a146416b82e1240e46340fb848b092a150411b451980220834117911502060bdc22f898b046d00660088a130afe08c48c3801889af0b2417b411d8692047224dc3c323d1118e306824688bf310c24a82f6847b) (ReplayFast.packedGroup 6 0x6f4135421f885e087a0edc1db0629091627182448a7f14fc50145699f16470a2a7c011160a25dc1408b608a7f2d8c58c8fbb16b910ce2198a828a3302ac4b541c38386088c59c4229839a146210bc2170451070e2a781c31671117658b8a0127122d6a1f3c11b05310cd62238334804f32dc0138d1c85970b2c0ae84d685b736b472e83b51cc90b6668e8e5d1e962b2c7b6423d83e6117206cccf31c623b648aa8ee880fb01f410582df08f601f410283e70ad208f42b580af01b20b4c2c140d987ce0b642b4823d0ad602bc54881ef04b6040406c853e847b01f416c8569040a08f412d82d3211a154c720423d85be148416982dd027a089411e42d980fa08142b282d305ba0a6416d8e40832b065416c456980fa08140ff825125d209cc02d916905a619bc2b2c00d27510f9e1f3857500fa200c12d908c87cf01f416f857507ce15a2287c50f1c9508f611e817087cf01f404180610ea62b9419283e705f6123425a8565211915fe2df8147196915d603e806105be114c042803f001a081486c86ba8adf11dc720421d843a0cea2b4c75323e90f9e3a991ed07cd159605b814f08e5157e1f98400830f01ac904407d80fa061c1288d0b00d6157a2b1c32b19f9157e12b811880d741b403545579bde382c1988cc880d7155c035848b26c5061e0c3807d85be2b6403e4335886631820c2c1850abe2732189c6050625061e0c382d304ae08341388481202e07bc7204271a4220ae41388334830f0b7416982df046a09040b88de3030d157e4ae89d522da26a2220d42713d506162ad81850abd08f611a823d0e8a1c6c521414d8882053419dc33b04e5157e4e78997031626922adc933128624d40c589448aaf41b40358441131e09ca0f8cee70f2a3592059c64b03e1026e04d80b2886f10dc31b863d18d9105600584148aa70a6c5a682b88aa318a4316806c8a9f144c5444541875a109229fc0b30275005e0e780168a5b18ec977863b0b9114a61ee91e48a3b011c2628f948a2f3d341968f3486fb06f41be415187aa145a062c0c5002605420e1c09b0385146e0e3893e8a33073c0e4892c824b1774092451785f22aa2058c0b1015a254a14ec11b05391426175842488170374621423f881608fc296422587ae120209dc2250a1204ea287cf3b05463bfa284c35d0d71065e0cb81c28a0f122c82c44f981860b7406244ed8032150a124c249027d12e635a8284894f16e42de835906be37b224cc0110da90ade966849d056d1166946811b82361262123c247069503d67d1845901e912467258aeb1a91121e11482d3241d091e28b851a8327064c1234161825205821d1c413074511ee38086a2827735ec1ab8f2c81e703cc09d441d8036107222fcd651db60d64775445988b23b546b542478db6091a22cc35106b2358222bc5bf028e21ba20ec16702010e5e1cb841c88a712743534189849e0622228c011246509ae135845e889f4754253421f891a087a226c447141111162178458888310bc220428580220a12146c01105190b2e2c882ca886f18e425c437f80220dfa217d13b000d106e20983c9091a0d2c00d848f074d101629b85330032001c21242f3890e0bca1fbc0110ad10e0e31993ea86d33b3476d83531ac90cfe0088da51bb2090c69942d186b63b9a112cf5f1b1e0d4c79a417b84ba027411640e19aca3b341af8eea813b0b1c12e406794d628bc1128a6c80a3006c0bd92768033014416f8051003202dc22780670416428c04e8577032619cc7f8409d84b60142033c7ef00a10066082820b0af600642409017020a01bc08080d9019a4b54846836900a214d429c841b01661fec860820b0af20e0c2a982d1013a02bc64a845120a609040708eed0b4230045228067179503860708a4284830904563401980320412161caad03162ada00cc20b0af607fc825820b00310a1e31985a10b9505c60b88c3684fb0a1c1234119a412083205ac0830852053c08c83f6803342343ec80830102186c1c191970af213bc2a980af26c202d400c412588760492120cab51592062c5514187987a2b1c8b68bfe824b18dc7f385ac813b0b7402840898a6e113421782c280db0cfc123405180a207fc10090e510a9014604e8089041613f4036812509024f44082867720ce1854843857700a213b2092c4fd020a0b8404e844f0abe11ec6c18437014e1004283857680db022427f84fd040e082c04e806d0902041488a906703460b8c092816b086e029c2bb855f0d6611dc20d827c82d72cd45848b3708b629ea092c481020a068c8299015222a02744f984371c82029c09285090aed03ce091818680db022427f84fd041619dc144806d01e6027424882e3222a0414227855f086e115c0538401058615dc20d824081e70a240828173222a027416a819d017605ac22780f3004a10dc2c580a7057102262bd8089020a09641064335866a0a620f3c18b13e10226202857b03ce4864930809d0af215440288451166a05040448eed0c2a02742eb41e78af6020c040844520fe114c91281e6880b0814080908d01b215ec04e8565089e02cc2bc80510fe2114420289411d9a4b4c25884f921de0dfa276c5d9166a143c59540f3966a2cc40798b3685a313b40ee82d085970b2c14d450f8b4a3bb2282cdd1092b0a9c776429f8876280a0afc14902be0a7c331449193e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2262b98019000e13f4940848101121002020c481008206741038121037e4a0400c80c705ea075c292823283af075c16541bf897e13f4090849d0bae12042b98019000e06fa090c19d09fa120420282f5062a39fc090419d8902100c00c8007097e13f418b84250a2608ac7c8819d027508ae2408019000e12fc27e804106da0c5c1a582c5080a4194115434b87b212fc7cb800d040e15cc2b7431780820b84940404185ba175c00c8007011615cc18b9261215a010218bc019000e022c29a8573090213f41a58317008106fe0df855108010d2e29a84bf0ae6006400383c31f2e002422e862900da0d2c1cb837d08410d2e2b991110695117625f85732222006400381bf06970c5417a43178ae6006400384bf084a3e44200849f037e0d2c09d41bf894606fc7f0412189fa12fc00c8007084a101409042f58032001c18b82f508ba081c2b9901b092e3ddc72f82a31e250c5e2b983171eee11741038e5f05463c4c24bc11308ed11761038e08872f125c7f08559072d0fb60ce83ec8857175459a43ed84aa031a189c3db22250bd626382f506250f8e6fc83b51ea50e66172829c81d3144c07443958eb613aa1b6c5110ac10c7e2608500863b13ec915831d063e0db490a439380c20562129c25300d507b6258902f065e07b21bcc4b103da4df21a6c9cb0c2a13b21a4c20500c501b603683ac862305a40a1430387ba4b2217bc869264d01a61f8806884cf278c2d78df106aa37b208ec11d04cd0bd626086050a6615cc17c8508859706844eb42c983d6341a0e1c4f709e50686543814905922a0a0a4c2f507fe29ec5438149128e01e40e582f714ea0bd454081a1150a4efc2ff8a7d062212044f08faf0892070a0d0c0cf0a9a0a04273414985ee29d417a8a8102920b2c00c8a85150e13dc31c830314fa2a4418881a086074e7c90f87a685ef0b2c2c28a85150e0bdc4a380dd04f207ac53b932114f50bde2c28a85150e29dc19e8a7a85eb2a1c53d83f905ea2a1427b863905ee29fc53b92f725e2449c2d2875900de1af411382ad05ae29e217bca85128e0cf453b42f58032251c03c83f914fe0b2c2bb85790902497c10590172492343469283bd19910b2e0538a7b05962a1400c8555128e29f44eb80790396362432d8667220629da165c0a7150e152453d855d0e961d6c27b863925e229da164d3ff13ad0a4e31d863716c50a262898668826f0f1c8ee411d826e0a2401f804525ba1784239813d20a60134022800b078e0472144c03f009a006403e806304fb184415f424580fa150a09bc03f05c204dc113c5b300c507663ec807c803b128400e834c80b3137402c41779e723cb41aa8f3482df0d6c52541678a7601f20a7c9df088e2912090ca610629044619e8b18821f0f6c09e40b78c7602da05ec147038a18e432e406380c6041205dcb4709ee2d22031c063033a04f48a683b915a60454088810f04aa0b4c16f8473044a02f4100819d0772096c12a822f229a044408a816f15a603ac833902b03de0d2418a80bb0a2e347a05ec4730196083411384d70be607bc1a440b78c7a2d7a03aca8313fa2d6c22d8b1280e7493413084b90d2d018e08280b700c6081c00c807b00e60b5c208407380320e5456c9067017a4454144810301960bd42398c43205608dc29f8d83042a0e4c03a85f9235201cc153845c817b419c00c8395080e2b6407590a3048a040c24080cb1886068c14982e30d6611dc11883ed08c102de12780b7017a018c1008019163e01ec169829b024210040a791150206162c0b34121803201ec14d82df163e4ba405f80bd21460a4c88a8289020612040b38121078205dc1ce846082ef0c0c1bc827c8177347c72f86210b71018e08282c905c20b240658177041a006405f854301d6018c165811907c5018e16480bb02ee08340ec8103222a018c0658019017e150c11382d509b20bdc2f9842b1f350b261cc81770bb6083430582c9044f445406582268bb705dc10685df01960b2c2ed45df85be0e661cc8177041a0b2e06582ca873300641cc84430a850e660bb83990196176e08c828901d60abc02483e2873305dc10681d90512445486082d30196040c113806309b2059c2f9812107320e741ff44438032110c03e45d1899201f2219c01108650f8e0798011197a03cc1e5802f07c50bde24584d326720bda219cb09166a2cc49d689f287c732f46d98dfd1ade255c3c841d7887a10ca0bbc105008e075c94185d10bb60f8c24081770205176e2e885d78902100a2eacb371612062c58d45d18512041412a804703460aba02cc26100b21a522e6c2c707cd0eb61d68326896701ec8f2402180423c9c73582a11c2d101e20384b28b932d6427b8b5a8237046c14e8b4d08ed171e18a8ee68b8b01f412e45bd89a2476a2dcc7670b7212dc7c045b989761d9a219c43316a505ee04e923102f516de7bd8e61054e382a218cb2f08622cda28dc1c50a3516c60ce84f481eb004407a82388b5f0d6c1a88e008b5b2d645af89ff1e5e2c522d3c9750b47004497c8b5e8b3735246ca8541854e34ea1a4c349083d0e861d085408b07131c94085b08aeb2c345a48b4b03162c7220cc4c7083111f6223847c827f011409f443787b247a218ac31515d22bbc2188ae2866b18e431a8af485eb0bd406b40178022005a18ac43d066909ae23a8436837b) (ReplayFast.packedGroup 6 0x11e1d88de5193900ae074805d18fa32ac0158c9d0092011c6518a490e0e1bc486b83df190a05fc0d18c91011e328496782550491011e074805d18fa00ac64e804907920c22015ccab00ba31f40158c8b054e3214151927f193100ae02e8c7d01d200ac654804706a2328404b82551f8903a60158ca9194a032c1ad8c9c819732ac02e8c7d019632147ce84d10491032e1ed852f0196328a02ec02b195201741b08ca480bb32ac0158ca901d2328c1e0805d1916045464e835319420e141518c98822b03a4651819906b2328202eccab005632a40748ca30782045402e91e9193901760748ca30782028c17e805d070a0a9464c4115805632a40748ca30782321408a92ca81d30d7c64e836103063292065c3d112fd01de2358469064100d6121902e805700d4015807700bb31f46508353193900d6264802b00ee0c3c01a8c8318f20d5c92e8c86806b32ac03b802b01aa497c17882a719120d5c646402b819601dc6558c7d00563274074805100b900ae1398ca700560d7430a8ca4805700d4289835d194a151494084cb19160a2c0158c9f192a0574346926e85170ef41d88c85079a328a0aec64714920572139c51300821ffa065ccab0196132418580d5190a09261538c8a82bb057465140cb80ee032c113cc7d194a0d7464e40cb80fa14d464a822700ee32ac63e8c9d06a600d465080cb0826328c5248a4d0e1a1a441248041194d0926198926f18ea081464540cb81960d12113ccab193a089c1db8ca4844f0ef40a5c1ef190900ae195802b02873f0418c407784b601dc23285430286480c7ec8c9500221f1465385c91661050e9308ca1193a0d3c0a18ca481ff0cac18c4077992a096c053807681f311ac2348055065a0c6a079c01103c1039e685852f0ef902ee33980d281032e1c5068081130202ec5c880d101ce03e432d866722062daa073ca0d173e004457e82dd027a0b7c2d98a9305162e8205dc0bb173a032e2aa80d281772e1c5cf808113022dac19e8a0c8103020410580190966018a040c0810296039c05d82df05c20b5c57e8a9316f2045c5b5801101fd02ee07380bb003202045ce8b9f0c72052c2d98ba10b42383c5c384f71cd20a840658b6a81cf02040a58b9f024604f417085b300c601bc0c0937b173502ee05d8081173e00645ce84f7170d02ee0ef8081173e02ec1a482d70b2e2dac1558b78817716cc1a4408181ba022c04040b58c6a4292045c249007e011407e40818296022c04080bb044d020606e80e7029603cc04081ff0b7608744a8862d016a0ffa079c08b0176089c06e808301e607fc19b40f3a22600642a1827305aa03cc8904273a22600642a1857501e708140ff8d0701e902ee16f82e122420b5c06e80bb040a07fc8898d0704e64fd404480f481770b7c1709121003215c416b80dd01fa4fd435981f900c614ac00886111f3e38dc1508ec48117022c00c80bb080603cc2d984051c1d03ce00c8b4700220b5c668833e8177006407982e10816004405d81a1169202f4586440b85ae006419f84b30c22375c6ec852b01750cfe06e801907c2375c05d8063069207fc13993f501120cfa079c5b31c1e4c3400885b301ba089c1a481ff01e61734139440586ea3142045c2df0b66022c1f0c20b00c5022e16f85b31c1e27ec04580dd07c2020488981ff12a225521f0c24f1f9d022e04592e8879f08cc6e284a8824b149c09243bb887e07248448ff721050e8e50084f713fd02ee05d8b2a873b004457d896705022cca07cc1cb01f10e660e29358872f0b54165423d8016006c11e421d801608720bcc39d02f10e2e0b080f10d6d087600d821c847b08f4227437d8a4249621bbc291019506063db818086db13dc17b434d9fb617ea1a5c2df018d0afe03e82be862f2abc17ac18b15e10b962c3847e857b044c1f0416f82de3d8c1a78f7480071a747cc8002856f428c90c8104816302c428c82ca8457406c07d806283d3011c0f48348837b08bc00c823708162b6411b80fb045e06f410641db8b0e1cfa0ebc5931f1106fe1e785d2834f0f548b5415d87d605720cdc05509ba49320aec3c10746006c533411780320a640ae8553022e11ca0ccc41b07923e6c005800d056d05fe04a81a3049e03220a8c1c90a35050e12d834c828314e42e8408980320222090d07700c504262f384e881c706c40a140d38af201042bb40cb82124ec2045c1ff00c5022604580890886034c04a858f0195034e804808b9b2e0b7c0d3408985c2365a03bc0410af101a61e9848080bb132491f405b80b639842578e4a80b712c425e8f3680b30564900805b00ba0662028c0510a6e010406a91db041a3e5c004857920c6034a028c615008214ec0288579014e07c2028c0190a763a8a020c04103de15cc02082070c2a0544720805900a20b5414d4051808212fc3bd86150ae6016400c8007011613f4212836d0a2601dc1c5854700d20ddc171858508ee0e64028940a80ef066c17183bb02fe11841fc82bc80b3010430a857305ca05441038e4080830064003857309fa1204020808b222212fc17a82f905ca006400384010b8601dc16e83148083010400584bf1f2e004c04384fd0032001c17a8089084a076c202851301c6108c81585130a060504008843102423ca474f8059033b080473a412180220d3c7558f47065a016468d82031cf5)) (q (ReplayFast.packedGroup 6 0x3b200fc01f1ba200bc761804b22b20b54938402f803e33cc6e88ecd0e5e012c36e8703026e07bc77291e107ca09da00fc123003e33cc766804f066200bc776404f899e069c027401f9ba23b34679872f0dba1c0c1b5801e805f1cbc37286530dba1c0c7cc802f05da0a3c0fc8fd11cda3b940e9809b00a649b4085838d082e2d0c31f807f019e072c0b6401f9d9a3bb400f83d5009f495c027401f9dda0b9477292870afa007c1f2901709020ff2059c01b088603840cf802a813702cc397404f9dce35940f8804f04ae026a05ed0171dcd027e77682070319026e1b08eea810702ac05682ca803b0b54592401b8036026c105806f0032007404185ad013e0b2c170853f0a4e3de42e483a309ee4fe458b409f803216b404f85c9162627f45ad81290179027e00c843d039211e439486670eb605844f78a01074606ba041c2050136020c07d84a88107004400e801b0202082c041800f0ad6157c0cb82ae803b006c6c182050136020c00c80111dd6007417083e8803b12a48d58236803703640c0809f027a444c102809b0106006c84680f52242129c240908d08960d1c00e841c8037020c15780c9090203141fa801a81b3027c8898181040a026c041848108c20b8c06c82af21020aa406440d98b66118409e908d01ea448470784a7261a27ec20982ff0381027e1fc8481089206049e882e303fe026c04180c9211a027c9ae8fee8193032411182ae813f2b7404f40c581c242047f8409f80323e8c0da809f023608c41a3409b8032150c9ec809a8173089409e409b8fb202e400c85430202423430a809b027502e600c854305c2020c15780c90772100c3ec82230c2218548c940958b6604e2049c0030d0d01260e281c70ab5004e175816e801f003c7ce8013091e024c024800e812703ec14e4049809216f418982cd1c81004e00780490a6213e2007c049059a018c06a8013001e1002009cde5001e031486b8097012a024c00983e520ce083402482cd00120f0c1ed841f24c23e7424581f725864a6411b80d91c12029c05c8314818b012427c4065844605ca007c049001e48dc06182970126024486b83f90a15003e86b804907f20b74062400980ca13247cb8009001e03dc06f81930f06064c95b857881ef182c1d684ef07e206ec1d0855505be03da06fc75304fe14f2032c06501aa05fc731406580ca0c4c3b6911309e201848ed849306de14840ca848d09160c941f983f901be03540cc40df81be0184021847302ae12d40be837b05f64a6405785c680cb0dbc06a80650a5e0c1c245830900120c9c1f5897f0405019603283d301aa089c72f406583b63e74245933b00ca089c06a83551cb5089e0ed8f9d09160dbc1ed83d326760354704822704920d547b242499f3a122c032422781aa3e74704848b054e0d546ff806580ca065c0818a628407381c72e82a71ee1076e1b780d507b60f4c0ccce0906c2166a0cad1db091647d20c9c4c30307138c0b7417f86de3df40bf83db054e38320bfc307061214bc245800923f63dba0bbc25b25b905be005850082bb34ec6f7835f1c19052e30a846c8287002c18f41398b52383a08ac5a105ed04360d686370699041e2378480808f443c02340ff84da02ba003c00712c503e6047928a81d30a9c7be4041805a1912005c0bb0082002c7d780e901c1002e020869f0016419c27f84fd01f2129405d819308bd03e60208fae81db065409c40e981760a0a065c16f02ed023e16b91e680ef13341ec85b480db40ec9924001800239f202ec00101d9011e000867e8073011c01c8e2e808f00ec01b8dcc80573bac1688ecc8037029c2314007925e07340a380070e52006c4bb82e1059604a40ad86630d860b5c9ce93b08037422416582d503162592003c63b039a271a000c001011e00ac26084e30a0202ec64a40018002327c065801b00ba00ac6458ca7000e32140368ca3078a0fac1d282a11931001e00d8ca70662017464580070056076c0238fb119460eac652401b80ba01dc015801b011e328c1e283eb07fd023e0008c9e803700ac645901b190a325400d870b06fd01de0158077061a327203bc00700564734639406d8766291c397405d800e495c0154047895e00bc18286dd0e06001c23384690932325c1c4810724f9000602e8001000e00ac64e8ca3008e12342638ca906a232841ad91f91949011e015800119460f142e94001800e000402482cd0055000664e800107560ecc023808f0e0a1ba40364047990a001c0158c99057a3292000c0010dba19043818a3f00d90006015846708d2011c51f8389070e000408384830afa0c14195832d00ee31bc2948c7680ef3214181802a808f1c14374804700db03fc036820b194d01b607c8c6f203600aa023c7050dd201dc07c804700da31dc1008c7080db011c38286e900ee323c1018ca680370ecc51f4007800e052c074400798fa032c003835f1951001e0038ca301960bf411380cb005631f400d83531941006e28992cd00360e42003cc7d019600ac1d98a3f0c8e1b841af8ca9098e03a43078353194247b42898019000e0434653872f20b631d464f853106e20184207806c821b183c1ea8573083103a606582fd044d032e015836f1939023e2c0810d071d01761b7802a808f0cac0a1905a805701746558c7d01d200ac0238ca3019632741de86d71909) (ReplayFast.packedGroup 6 0x15c000806d0036007627b807e8037006c025806700da00040178057003a0b74169808f00c62ac455d8527052217741df8ad700de2b3c846825b1e2d01be2ee86350a9645441fc8ade80c7006c025806700da00040178057003a0b7405c82d30c6a07140948063177e233c0a38527088e201c60481b900360b7c00c84491c2205040ec82b70ea605dc23840638252071431a852708f9007616e806317d22bb40a381c502520b4c60985dd003a1b4433386bf0242165c156406385ba070c3b086790cd6018c16982c280c70b7c35b8161014601bc07e8fcf00c6083406d850703ed015e00d804b05be015c169817080af0004036806700360b7416f801905a602e412081c50252015c2d086851c1e16cc23d8527088e3844044844917f1015e5e4838117fd000600d800105a6023a000c01b05a601b403382dd05be000419a8af515662af456484f706ed000600d802f00da019c16e804b05be0714094800117d62f2c5f8863909ee04b45ef80b9157e36ca000c067038a006c169802f00da0b7c0008c1b180218e427b83228003019c094801b05ba0a440b4814705ce071407583990002198c06686c30d9a047415882b50d4a372c26d805700e5023e08b80dd07cd01b6033806d00360b7c00c82dd15e60b4c60c8c6d17de022e09481470b7e0a4489c839880db006c16e801b05a6019c00c806d088e022c5f688a9182d022e09481c50112116c5de40898bba19ec824406d862e2ae2033c01b05be006403382d30065019e036804b00360b7c017806705ba0b4c04484f7035502260448a73145216fc04583950da1022e51485bf0c72022c36187570566172c52f83f90b55022e51a8a29052227ac352820f0bee1ff48e98135258a07ac52f8145041a4ba41fc87550852045c09e8178811301fc4f48a271466111c1488569035101fe29386350b4202247f1856d0c3a01fa044c5a10c46187c4ca828680cf0b4c033407fa01617ea036c01b05be00645208a4505ba0b4c4ef814f145617740d4876b0d9a007450d404b80360b7c00c826b00da32b400d82df009601b403f82bb003200cc8b68a7304d228a203fc2df05a601fc5198de3146901fe16f801904d632b2036c04b00360b7c00c826b00fe0b4c16e8abd1572277455d806d038501fe00d82df003209ac03f80bf01124c94393873b0116110457a408b88760a540d48af0811300644f5812513cd01fe00d82df05ba01fc4f489eb0316276a03fc01b05ba012c16f801900fe2bd45798269156501fe00d82dd00324ff4578807f0b2e018c558806f27f101fe0e693910e4a1b342ee810d0a4209741078eb505222ac2025c01b05be012c03f82bb05ba090203fc2d305ba2ad2025c01b05be012c1698c011bc62ffa025c01b05be11d48b68234803b05a48af401b805e006c00e403f85c2068201cc039135a2d7a01cc45706da2c52017c01900f60f841f79064803b00bc025801900c608342cb81eb007200fc044807f003a0bdc5ac407f80fe02264fe8a0113de173c2df875715a214b203fc019003a18e417b91a6803b2d6c58b80b7264a051c430872905961b1c1588291003900fe0f58433003217241d181cd007e01fc9c884f70e522c5c33386c7028e4c6c0ad407fa2fe2d7a01fc1eb0866100c1ec93168073012c031803f007238dc20192f307b238cc1ad8e2e8073012c01f806300fe018c017840108064bcc80d83c507b20f941d4803904321a1c34787030dc602243978cf506b633da044c0eb19e23b3c6b791e11d923b0408c80dd08b101fe77b840325e60f64778835b1da5013e96f930c8097120480b801b00c500be117802f00360412017c02f011208bc0de801b020500be017804b047206f4081404b805e08bc01fc063003209f2017c22f0035007e017808b003d00be00f804b007d007e6e8801f00fe063480b8eec803f00fc017820705ca3ba4776804f1d9a0ef400f407f807e01fc24d802b805601fe01f809b1dda0f14718807f1ba20a842d9808f1d85027e26681be813701fc0c7404b809604da045c03f2036075c098407f807e0f1c2eb404f893600fe01f807f1dda0f6402783d5005707c412c802a809f00fc03f8eed07ba0f641ea804e80ff00fc03f8e3101160f6c180408b80fe38c42cb803f0a0a0f5c2cb813124fe07c203fc03f07520354017801f040e3ba201fc03f00fe38c4282802f19e601fc718802d007e3bb40458ee901360a8c10c8ec3045e044c20a813f079d026e0458ee9007e3bb4772802f19e61a3c3718fa124d23b32045c07f007e04c4772803f00fe022c272809b03ba3e4407081f106d212fc28984250b1a1644162814a81173bb47c88ecd0762022c04dc04506e5022e0178f911d9a38c46b2835f1dd612fc1b4808b0daa060c2ec408b845e085c119407f80fe374404d809f0a4203841f6822b0115027e775807f2452374204dc07f0422374203fc03f013e00fc7768ee5076a00bc77491e9003d00fe01f8ee5203637441d780bc807f00fc80d8dd0807f01fc260906b007e495c84381f080ff048c0178ee90136007c03f409b899a47a401fce31054245ac761402f805e0814718803f0a0a01fe80b804f9d9a38c46e88ee705423b0c2c4901906b63baa01fc02f1ba20814718830d092900be01783db01660052017c205007e406c1b98130802b00fc0428015007e))) (q (q (ReplayFast.packedGroup 6 0x51c5b38281178d00be4c689b3133e062c4da402d929e2b141408a8e80532ff44cf828116ed002e7d080038052000c064800b00f63cec725850f054e3e246f74029840e000e014802f003e000c01680b70dd900b600180291e6e00b46bd806b04be007c02084851c950106125802e805b00a40008393005e01041268e4b00063cdc00f802904a61bb479c84ab04be343401683f6808300a40358003808200a408c81ff003e01443768f391e6e00bc73a80031d3e121c1278fee8083007c02886ed1e723cdc01781f91cea015c001c45100061ac2014c02900823ca4000802f003e00440288205041607fc79c86ed1c963cdc00d805b1cea48ac1bc873d0e8637bc0018691008a3a7c93781891af500a6014820700a20104017805f01463fbc243825c80bf014479c8e4b096e007c0088d0d005a07843438f9900523ca40178d7b049e3a7c0cd819c8053014400f8f371a1a3ca401780111e721bb401481ed1af6095472540418082462412f8f29005e007c008805f03fa082473a821f1a1a32fc34b86a10d6a018c1268ff300f9018e00f80631af5017e017804104aa3ca412f804100363cdc26a802f003e35ec06081fb1cea32fc7cc873d241a017a060cf37005e0104794801f1a1a00a402fc2571e710106725825f1e52007c0288f39096e017c68680410d0e1a247cc8643197e030473a82011e6d017e0288f29003e082c0ff8f3700361bb402f8e7480c703c4142405784963a7a029c1eb086500be0698201003e029c0088e7501a60314725802f04be341c13c80e500a203241058ffd1a1a014c01688d909ba40ac794402f803e034c00580c5005e392c0648f3b00ae0a9c0318dee81a7034c0288f38818b002c10484c501ba03141b38f3881bb34342628e75003e029c74f827504c2407400f80111af6212c0ba40c581a607f4290851d0189034e290801f1e6e15ec07640c5842e3fba05fcf7b1eda0ed470540b387c63d2a057c12f027102a630984808133177405c40958c7a0c42011c09901be025456a8001137a02a4008813d0ae2008a04cc09905be314a04cc5f5012a10142d9813d0ae2383a04ac09505ba2d1a04ac011045e0b84573854305c210142d98efa811f0fc41ff407d9e5a075473a405180a201be05d801e80a301bc06a84c906de0c2c7cb8051001a114c35d406f80fa0004122805105c2183c14480dc80a34f64037816700a2022601f801e80df0b7c02884c91f2e003418580d50e1e15ba036c5f5012901660a882290131013e027806e806f00dc2b18d04806f0cb41988f08804b0a040994023818e34ca00bc43f002d006e2b58d0b040a008c8c48037004a006c03e80be804b342c0ff8023231200dc01280a700fa14c42b28089007a016419d40259a1614c42b28023231210bc0ff802504ea00f405990a90046342c298842f0aca00940478037002201f401f895500da0afc03980c5276901b600882e127a2448201bd063004702bc0698d0b040a02bc000856508ee4ad401182dd02c63904079853103fe0b7c1698701045a00dc1508954804703cc2b280af0022037c03684f7004600543ae8477202e3c92079c565015e081403e801504fa15ba05fc0bf0a1a171205fc0bf0099016602c8fa3019503b62b380eb8022037a071c4b70df9037e06f82e105962c5416b89ff16be022c59140df96c22c544ff8b5f08b6062c98f40dd818e04ea06dc1c70156024a06cc66d260503461b790990211033631b80e3228503260a1850709c2137c0fa4025804a07cc22740c5942216840038a008167145405940c1865e1bd205ec0110291010601680f2807700ec0204017802e42240d881270e4d02e621d8c80816b363472e82d904863dba049c527016900de6f08f151ce23c5c748803701260d02026c0012401011616e813d07ae023c026804503e102de128806a8167147c7f7409b987626d41408b8e811f02ec03a804d008a01f40f7875c8113087c68390a880ff051c02e4075814e034c031803e80e725dc5018b3716c204445b1406383de120202bc06d0022015c031909e80db00442d340638022055201ccfbb15ed006616982df0481001e008806300da16840e680190c66001c03c91bf00720994393800b0e3218741be406d8032018c2d08633002201cc4b881cb00f215fc589401980c6004403980190596378c03a401980320044039805700c61684319801100e617d40e187590e760db416a8b210bba3ffc2fd406380e601b4008801b00c501ce00885f5003601cc0368b1712ea051c88185a30cc6199436187130d7a02245a783f9009e01fa044c5c11cee46f41648b3e80ff16cc5a4806f025e0b541568b2480e7006c00886330b4201cc0e58079036615fc58783f9161a449c06084f717162c54290804a80e700444b1818b08b60e5c4b2406fa2423f5a036c00b003200444ba807900da0b2c0948783167e020c22380d10e2901b6008801912ea17d40368b5b05264d0458b406d802200644ba80790396002c02587832502160c59f82d501a2057c58b829b164a2d3c14883f9009e3c62033c03f00161ab201fc01b0022360c02b80630c7213dc01f897116260cf44fe403f8022001c00887dd0b7e27bc08a91c5163204a401f406392ea2d6c58b8a01016e4d0202bcb5903222d7a025c00b0e31000600090b3003700040f490b10003) (ReplayFast.packedGroup 6 0x4401a829f1406149c01381cf035a1c9c379836306720d9439286f7065227b402889f300160dec06b810113ea3fa494e832f047500d61708031804e00be06380830015009e01382df01a602dc16980ef031602ea013c01101e500361d4805c80134f44170813d011e0024001800d01520112006c00900a2003401386130eb9009e17080f70f8a0d0a006c00905c204f4047805100b6014c001400985c204f48f487c50012047c04f8e408013003c00582e1027a01348f4803120d60024006808f00a2009c26682db017e02cc0178035085a332201ac2ef00aa02bc01a808704861a1c17980a5087100be177800b016a3dbc68e8f710b32021a013c00f00160b8409e804d23d200c48358009001a023c0288f9b01520b6c05f80b3004e00bc1778055015e0d6401a808704861a1c3478689087219043288643014a0bcc01e40af81d23832006c08f009a0bfc0018307061241ac004848f001a039c06883a6811f0b84047800b05be02c2047c2e100b50136170805109021154225876d01f60134105801f1fde0064123808f0035022600880ca80bb030c707805d015e0222012c025021101be0378116804701bc01140cf80de03aa065c06f01bd031603781b680e701bc03940c380de15c2019c06f006501ee037807a818301bc08940af80de0dd2051c06f1765017e037805e814301bc5bf409780de2eb2049c06f153502460378c68811301bc63640878486074426a84ab006a07b42918686807f00fc008c011003d00fe01f80870112007603780df00320074039408996c628040038018810f0214015806900e102160378088807f007c03793d1007d01c602880e080db01bc53887f318d9019607f82f880c7014408a8fa101c101761d4806c807b0cbc18e402d84ba00f4016405989ee0062025c4c701f10126998801e808f02dc2fa813d0b6602bc060403d87ce09bc15c403b8d3603ca01bc09b014200ec01b806f00c500de3b185bf006e13aa01dc6cb0142026c0698147276200ec06c805c80770b5414880f0806f13dc062402b805600dc0d1805105ba012c240803e805700dc00781a3005500de00f80c705be003c08580c704aa041407b803b007a0b4c14c8047041a00640c38036808f03dc06382d30532042c12a80c91c8100ee06382d3018601940618097001e014402c803b202e032a01dc04d001e042c01d80970122021c0638255045e04140518051080e0784343868b0d3a1ad40b983e7028a012c0388047047a040c316862b0b29011e0428049008d02160498281153e021454e818b1515024e02e807d0232062c03f4047819e0a1408c82e90126011c06984270252099a08cc0f10a4e0082023c169008e098c11f40cf850202140498b75176e0e6c50c4085842608fa038c4070076074404380a3051a0fdc17480cf022e02140248070810b111c21e808518d1045e5578af305ea2ae2038c04702d205944658a310c7e01c465e410380a20874222820109a502161fc802300320bfc0014059801e030c0818173010a00640638255042a10d498b40018002016200ac001002901ce00080728093000402440b1800202c208ac0010b61044e000854e822300042b2410d80020612085c00109e9035e00080d682130004256410580022742081c001052d0406000815881fb000420640fb800214c207bc001246d030e00080c2818f000406340f5800225ea042c001010903ce000892e81e300044d540ef800224d2076c00112910396000896081c700044bc40dd8002262206ac0011305034e0008944818b00044da40c1800226fa05ec001130d02ee0008932816f00044a140a18002267204dc00113a90236000894c80ff00044a5407d80022572031c00113a5017e000898480bb00044af4037942603bc150803680b700041a54037806e3c0477e832f19f5014e0ae83bd1675011642383b1077a381a005c05100b6014c00582fd008a1d7202dc00b05fa014402bd0170eb9014e00582fd040e007c1028d91003101160f7859a801701146bd800b01aa3522005cd9500161502022c36f1af5010600c801e805f12ec071402d82f6097411092348033000400c402987f2020200cc0bb005a004400c82d305ae0b540b54019805a0114008802900a600640e2802f16362ffc5fe8bb9133e22c44568bf305be18e42df80410a960b9c0a38d21011a2fd41fc8bf6805f014c00c81c500ae0b7c017805d0912051c5e48bc7179618e413d83f91781015e0088967166a0e6c584405380220b8416e842a8033006405e4029805a00a400889af178a2cc461a8bfb05ba015a016c011066627cc169802c8053014c01482d3005a016c5e48bc7131a4c9c39487270cce3fd402f8bcb05c20e2c551405fa64e1c9c39d87290eb616840a9856705ed016e23a805305a6016c0e681471f7630e44d9805d158e0b8404c823480bb04a402e405b97fe3eec5dc405388ea019a022c045073a341c0298011008a27cc1ce8b09028e341c0f589670396037c59a86390b7e38d469086c516561cec9e883fb166e28442ea82c105aa111c05e40458052086c16e906d041e0114016405787362b0a022c2df003200bc0948045179201fc5ff40458252010422680ab088e4e045fe404197960e6c600402d834a0b7c050402980520b7c04d4029866617d416e802d05a604a4014802f00ba)) (q (ReplayFast.packedGroup 5 0xac3ae400580a200ac00a4003805e0144007836f03be000c78780211c1e0a8c0028d34802b000c78781df0042383c1e582a306be34d2001c0030026077c00a820d002209c416b82d305aa00fc00e4003805e00ac001901700961d72001c02b000600c4028801901c100c60088031003d000e020800300a2077c01a83310b6d00d600a8fde8063080403d829b058e0b4c16b859d006100560178015061a00543ec81df006a00847878e0f054600dc0158d34806f0a8c00240358056005402187d903be0c248ed803f091e027414d4015805607fc10580150022077c0388019006a019c0048073000e002a01ac0fb00a20b7c28387010f42341c96c801a802b00d400a8f0a806b044423b829905a6029c00f4029818a024200bc03700fa01fc0c5808c80030004169804500020b4c00880cb15f6015458140018052000400880351432005c50b403580120b8416f82cb1602032c04a80e4802f062c50240018052000400b8bb7009e0b7454f808b16e9005e00b80090075005e01c803d0099000600880350002005c16e8b00800300a401a80530bba000402c80b915310166014803500a6026406d80d480a7025c00880cb05ba45b40494035805200d4051863300a6022201ac029006a02f40088b0305ba036c54e40358a4e00d202ac0e5067a2bda029c2dd0b42062c0718a8b039604a413d921d265900d6014803505ba062c07180db151500d602980810c6a0fe400880e5006a2bec57f84f700f23eda029c0290bba00442cf86350bf62bec3b9874d0ee21d6c27b84088053014c07a81c71702015401c8b7d1706028431c8a07025216845b2921d025600a45bd40559702002401c8b7c80a72a3416e801115f1013600b8bb6807b00e416f804c8073005c01c805305ba2a7c1698b8302d20e7c01e40538072005c027c011160900e616f804f002200e2027c2df008900f600b80dd00220b7c0724017802e00f400880e4807b005c05e805f0a4e1d1416e80ec802f005c16e803d009b0044581403d807a007a022c01113d900f600b803d05ba033a01ec03d0e521d6c02c84f2807b073c0d64017839e005c54e8093151e13dc2d0852d0c461d7a00bc1cf015606b400b83bb0e4e1cec066803d008a2c0c1698b80808b149c21f8382807b033c16980a080770b7c0088b00806b03940e589ec802700d400780c91f22130c028820704ba01ec00982cf082100d60838084805f018c01780748063032c0608007007500be028802f05ba07bc087875c805f0b74085401d8b66013a005c089004e00bc008800b13fa002450182d51402079c4f7400b804e00c400580ad003e0b8400e8a008017) (q (ReplayFast.packedGroup 3 0x814103801f003207e40f181e504960014000801d0036100403483fe800b0b4c16e82df0032014400680050092155c01980690051001601680170502009a001c0030192000c002801900623902002c02b00a2004c07040038006003c001801f002a0c34002401580423902001c051003e006400d801500c20404001402180a20092006c00d00420a0470780fd008e026a006c00d004500a6169802905020432014c06f00521c6c0364017805a04a41408016805b00cc094806e804b0b4c016402184be0092000c06b000100760a680008007000c248401580064c5a002c20d00a2019403b4003800600bc002901700a2) (ReplayFast.packedGroup 1 0x1003e00640028006800300440018009003e000403340078002002a002c001000d000e0398001805e0004001843700a2095402b40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32406 : (runProg 6 (evenMask 217) (s32406,get4 s32406 0) p32406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h84 h88 h90 h92 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32406 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4120 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4950 u76 76) u124 124),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z5671 u100 100),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3202 u30 30),Z7148,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u84 Z173 84),Z4340,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1192,Z5082,Z1192,Z1192⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6095,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3463,(R (R Z7382 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4676,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u38 Z1729 38),Z5323,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6812,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3688,Z7594,Z3688,Z3688⟩⟩,⟨⟨Z669,Z4806,Z669,Z669⟩,⟨Z2083,(R Z5452 u124 124),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z7000,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3885,Z7851,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,(R (R Z4985 u76 76) u91 91),Z1057,Z1057⟩,⟨Z2344,(R Z5767 u100 100),Z2344,Z2344⟩,⟨(R u63 Z3239 63),Z7194,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4456 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1296 26),(R Z5115 u91 91),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2536 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,Z7450,Z3521,Z3521⟩⟩,⟨⟨Z455,(R Z4722 u124 124),Z455,Z455⟩,⟨Z1791,Z5359,Z1791,Z1791⟩,⟨Z2753,(R (R Z6866 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3739,Z7629,Z3739,Z3739⟩⟩,⟨⟨(R u94 Z716 94),Z4842,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2130,Z5493,Z2130,Z2130⟩,⟨(R u26 Z2978 26),Z7037,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4264 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1092,(R (R Z5018 u76 76) u100 100),Z1092,Z1092⟩,⟨(R u38 Z2365 38),(R Z5826 u124 124),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3318,(R (R Z7220 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z294,Z4494,Z294,Z294⟩,⟨(R Z1469 u30 30),(R Z5152 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2569 113),Z6735,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3569,(R Z7491 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z510 u90 90),(R Z4748 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1897,Z5396,Z1897,Z1897⟩,⟨(R Z2802 u102 102),Z6899,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3799,Z7766,Z3799,Z3799⟩⟩,⟨⟨(R u79 Z751 79),Z4888,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z2163 108),(R (R Z5610 u91 91) u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3037 63),Z7072,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4299,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,(R Z5047 u76 76),Z1130,Z1130⟩,⟨(R Z2399 u102 102),Z5865,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3399,(R (R Z7275 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4582 u100 100) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5182,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2622 113),Z6763,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3637,(R Z7544 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4784,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u38 Z1944 38),Z5416,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2852 127),(R Z6949 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3863,(R (R Z7800 u40 40) u104 104),Z3863,Z3863⟩⟩,⟨⟨(R Z887 u20 20),(R Z4914 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2181,(R Z5643 u91 91),Z2181,Z2181⟩,⟨Z3149,(R (R Z7100 u40 40) u104 104),Z3149,Z3149⟩,(R Z4094 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1012 84),(R (R Z4956 u76 76) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2312,(R Z5691 u124 124),Z2312,Z2312⟩,⟨Z3211,(R (R Z7154 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z200 1),(R Z4364 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1205 u20 20),Z5087,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u49 Z2524 49),Z6203,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R (R (R Z7404 u40 40) u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z411 1),Z4696,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5342 u91 91) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),Z6817,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,Z7602,Z3703,Z3703⟩⟩,⟨⟨(R Z692 u30 30),Z4812,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2105,(R Z5469 u100 100),Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z7014,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4173,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R (R Z4990 u76 76) u91 91),Z1072,Z1072⟩,⟨(R u38 Z2350 38),(R (R Z5777 u100 100) u124 124),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),Z7200,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z261,(R Z4466 u91 91),Z261,Z261⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5121 u91 91),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2541,(R (R Z6647 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3536,Z7459,Z3536,Z3536⟩⟩,⟨⟨(R u26 Z471 26),(R Z4730 u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1817,(R Z5374 u100 100),Z1817,Z1817⟩,⟨Z2768,Z6882,Z2768,Z2768⟩,⟨Z3760,(R (R Z7734 u40 40) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z727 15),(R Z4847 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2136,(R Z5501 u124 124),Z2136,Z2136⟩,⟨(R u26 Z2984 26),Z7044,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4274 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R Z5033 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2375,Z5834,Z2375,Z2375⟩,⟨Z3325,Z7248,Z3325,Z3325⟩⟩,⟨⟨(R Z298 u102 102),Z4502,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u94 Z1479 94),(R Z5156 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2573 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,(R Z7522 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z519 15),Z4753,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1920 u102 102),(R Z5401 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R (R Z6910 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3827,Z7774,Z3827,Z3827⟩⟩,⟨⟨(R u15 Z762 15),Z4897,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2167,(R (R (R Z5615 u91 91) u100 100) u124 124),Z2167,Z2167⟩,⟨(R Z3092 u44 44),Z7081,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4059 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4303,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1153,(R Z5051 u76 76),Z1153,Z1153⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5870,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3436,Z7291,Z3436,Z3436⟩⟩,⟨⟨Z349,Z4634,Z349,Z349⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5186,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6790,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,(R (R (R Z7549 u40 40) u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z621 15),Z4791,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1990,(R Z5435 u91 91),Z1990,Z1990⟩,⟨Z2874,(R Z6956 u88 88),Z2874,Z2874⟩,⟨Z3869,Z7814,Z3869,Z3869⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4919 u76 76) u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2214 u44 44),(R (R Z5648 u91 91) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z4961 u76 76),Z1025,Z1025⟩,⟨Z2321,Z5702,Z2321,Z2321⟩,⟨(R u94 Z3221 94),Z7168,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4424 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1236 26),Z5094,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2528 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R (R Z7416 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z437 65),Z4706,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1765,(R Z5347 u91 91),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6846,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3713,(R (R Z7612 u40 40) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z696 u30 30),(R Z4831 u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2110,Z5481,Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3985⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4178,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z4999 u76 76),Z1077,Z1077⟩,⟨(R u38 Z2356 38),(R Z5782 u100 100),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R (R Z7208 u40 40) u88 88) u104 104),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4475 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1362 u28 28),(R (R Z5125 u91 91) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2545 49),Z6713,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3545,(R (R Z7471 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u26 Z476 26),(R Z4736 u76 76),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1834,(R Z5378 u100 100),Z1834,Z1834⟩,⟨Z2775,Z6886,Z2775,Z2775⟩,⟨Z3764,Z7746,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z732 15),(R Z4865 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2144,Z5505,Z2144,Z2144⟩,⟨(R (R Z3013 u90 90) u124 124),Z7049,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4036⟩⟩,⟨⟨⟨Z88,Z4284,Z88,Z88⟩,⟨(R u94 Z1111 94),(R Z5037 u76 76),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2381,(R Z5850 u124 124),Z2381,Z2381⟩,⟨Z3357,Z7256,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z309 15),(R Z4508 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1499 u95 95),Z5171,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2577 113),Z6747,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3593,(R Z7527 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4760,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u38 Z1930 38),Z5407,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2834 127),(R (R Z6925 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3831,(R (R Z7780 u40 40) u104 104),Z3831,Z3831⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4901 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2171,(R (R Z5630 u91 91) u124 124),Z2171,Z2171⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R (R Z7088 u40 40) u88 88) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z4070 u76 76) u91 91)⟩⟩,⟨⟨⟨Z146,Z4309,Z146,Z146⟩,⟨Z1174,(R Z5055 u76 76),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5967,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R (R Z7325 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z365,(R Z4644 u124 124),Z365,Z365⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5190 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z6796 u88 88),Z2647,Z2647⟩,⟨Z3665,(R Z7561 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z643,Z4795,Z643,Z643⟩,⟨Z2015,(R Z5440 u91 91),Z2015,Z2015⟩,⟨(R Z2884 u40 40),Z6967,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3876,(R (R Z7822 u40 40) u104 104),Z3876,Z3876⟩⟩,⟨⟨(R Z941 u20 20),(R Z4940 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2223 108),(R (R Z5652 u91 91) u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4152 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R Z4965 u76 76),Z1048,Z1048⟩,⟨Z2329,Z5706,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z7175,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4444 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5098,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u113 Z2532 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,Z7422,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z447 65),(R Z4714 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1786,(R Z5351 u91 91),Z1786,Z1786⟩,⟨(R u113 Z2739 113),Z6855,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3722,(R (R Z7617 u40 40) u104 104),Z3722,Z3722⟩⟩,⟨⟨Z706,(R Z4835 u91 91),Z706,Z706⟩,⟨Z2116,Z5489,Z2116,Z2116⟩,⟨Z2968,Z7033,Z2968,Z2968⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,(R (R Z5014 u76 76) u100 100),Z1083,Z1083⟩,⟨Z2361,(R (R Z5786 u100 100) u124 124),Z2361,Z2361⟩,⟨(R u63 Z3269 63),(R Z7214 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z281,Z4486,Z281,Z281⟩,⟨Z1367,Z5135,Z1367,Z1367⟩,⟨(R u49 Z2549 49),Z6728,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3551,Z7485,Z3551,Z3551⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4743 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1871,Z5390,Z1871,Z1871⟩,⟨Z2792,Z6893,Z2792,Z2792⟩,⟨Z3773,(R (R Z7752 u40 40) u104 104),Z3773,Z3773⟩⟩,⟨⟨(R u15 Z741 15),(R Z4881 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2154,(R (R Z5588 u91 91) u100 100),Z2154,Z2154⟩,⟨(R (R Z3017 u90 90) u124 124),Z7055,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4294,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,(R Z5041 u76 76),Z1121,Z1121⟩,⟨Z2390,Z5857,Z2390,Z2390⟩,⟨Z3393,Z7264,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z328 79),(R Z4562 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1535 94),Z5177,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2608 49),Z6755,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3613,(R (R (R Z7532 u40 40) u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z587 u44 44),Z4764,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u38 Z1934 38),Z5412,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),(R (R Z6939 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3859,Z7794,Z3859,Z3859⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2176 108),(R Z5639 u91 91),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3126 63),(R Z7093 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z4320 u91 91),Z159,Z159⟩,⟨(R (R Z1180 u88 88) u95 95),Z5076,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6031,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3456,(R (R Z7363 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z378 u40 40),Z4660,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5315,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u20 20),(R Z6805 u88 88),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3682,(R Z7565 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z657 79),(R Z4800 u91 91),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2025 u104 104),Z5447,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z6993,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,⟨Z3880,(R (R Z7830 u40 40) u104 104),Z3880,Z3880⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z4946 u76 76),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u108 Z2269 108),(R Z5667 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3194,(R (R Z7138 u40 40) u104 104),Z3194,Z3194⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4125,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1006 84),(R Z4951 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z5683,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3203 u30 30),Z7150,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u84 Z179 84),Z4348,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1198,Z5084,Z1198,Z1198⟩,⟨(R u49 Z2511 49),Z6139,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,Z7394,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4684,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u38 Z1730 38),(R Z5325 u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2700,Z6814,Z2700,Z2700⟩,⟨Z3697,Z7596,Z3697,Z3697⟩⟩,⟨⟨Z671,Z4809,Z671,Z671⟩,⟨Z2084,Z5453,Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3886,Z7852,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,(R (R Z4987 u76 76) u91 91),Z1063,Z1063⟩,⟨Z2345,(R Z5771 u100 100),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R (R Z7195 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z247,(R Z4458 u91 91),Z247,Z247⟩,⟨(R u26 Z1297 26),(R (R Z5117 u91 91) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2537 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3528,Z7452,Z3528,Z3528⟩⟩,⟨⟨Z459,(R Z4724 u124 124),Z459,Z459⟩,⟨(R Z1812 u100 100),Z5360,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2756 38),(R (R Z6867 u40 40) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3756,Z7630,Z3756,Z3756⟩⟩,⟨⟨(R u94 Z717 94),Z4844,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2131,Z5496,Z2131,Z2131⟩,⟨(R u26 Z2980 26),Z7038,(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R (R (R Z5019 u76 76) u100 100) u124 124),Z1095,Z1095⟩,⟨(R u38 Z2366 38),Z5831,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3320,Z7223,Z3320,Z3320⟩⟩,⟨⟨(R Z295 u102 102),Z4496,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1470 u30 30),(R Z5153 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2570 113),Z6738,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3572,(R (R (R Z7494 u40 40) u88 88) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4749 u76 76) u124 124),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1913,Z5398,Z1913,Z1913⟩,⟨(R Z2803 u102 102),Z6900,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3800,Z7767,Z3800,Z3800⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4892 u124 124),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u108 Z2164 108),(R (R Z5611 u91 91) u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3056 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4300,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,(R Z5048 u76 76),Z1132,Z1132⟩,⟨(R Z2400 u102 102),(R Z5866 u124 124),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3432,(R (R Z7276 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4584 u100 100) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5183,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2623 113),Z6783,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3639,(R Z7545 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z618,(R Z4786 u91 91),Z618,Z618⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5417 u124 124),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2855,(R Z6951 u88 88),Z2855,Z2855⟩,⟨Z3864,(R (R Z7801 u40 40) u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u84 Z902 84),(R Z4916 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2187,(R (R Z5645 u91 91) u124 124),Z2187,Z2187⟩,⟨(R u127 Z3151 127),Z7103,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4130,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4958 u76 76),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2313,Z5695,Z2313,Z2313⟩,⟨(R u94 Z3212 94),(R (R Z7155 u40 40) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u1 Z201 1),Z4366,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5089 u91 91),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u113 Z2525 113),(R (R Z6207 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,(R Z7409 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z415 1),Z4698,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5344 u91 91),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2717 49),Z6839,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3704,Z7604,Z3704,Z3704⟩⟩,⟨⟨Z693,(R Z4826 u91 91),Z693,Z693⟩,⟨Z2107,(R Z5470 u100 100),Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z7015,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4174,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,(R (R Z4992 u76 76) u100 100),Z1074,Z1074⟩,⟨Z2351,(R Z5778 u100 100),Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7201,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4468 u91 91),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5122 u91 91),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2542 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3538,(R (R Z7461 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨Z472,(R Z4732 u124 124),Z472,Z472⟩,⟨Z1821,(R Z5375 u100 100),Z1821,Z1821⟩,⟨(R u38 Z2769 38),Z6883,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3761,Z7739,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z728 15),Z4848,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2141,Z5502,Z2141,Z2141⟩,⟨Z2997,Z7045,Z2997,Z2997⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4275 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1107 94),(R (R Z5034 u76 76) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2377,(R Z5835 u124 124),Z2377,Z2377⟩,⟨Z3328,(R (R Z7250 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z299 u102 102),Z4503,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u94 Z1480 94),Z5168,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2574 113),Z6744,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3579,(R Z7523 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z531 15),(R Z4755 u91 91),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1922 u102 102),Z5402,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6914,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3828,(R (R Z7776 u40 40) u104 104),Z3828,Z3828⟩⟩,⟨⟨(R u15 Z763 15),Z4898,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2168,(R (R Z5616 u91 91) u100 100),Z2168,Z2168⟩,⟨(R Z3093 u28 28),(R Z7082 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4304,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z5052 u76 76) u124 124),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5871 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,Z7292,Z3437,Z3437⟩⟩,⟨⟨Z353,Z4636,Z353,Z353⟩,⟨Z1659,Z5187,Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6791,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,(R (R (R Z7550 u40 40) u88 88) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z622 15),Z4792,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1998 u40 40),(R Z5436 u91 91),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2877,(R Z6957 u88 88),Z2877,Z2877⟩,⟨Z3873,Z7817,Z3873,Z3873⟩⟩,⟨⟨Z917,(R Z4920 u76 76),Z917,Z917⟩,⟨(R u108 Z2217 108),(R Z5649 u91 91),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),Z7128,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R Z4962 u76 76),Z1044,Z1044⟩,⟨Z2326,(R Z5703 u124 124),Z2326,Z2326⟩,⟨(R u94 Z3222 94),Z7170,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4430 u91 91) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1238 26),Z5095,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u113 Z2529 113),Z6343,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1770,(R Z5348 u91 91),Z1770,Z1770⟩,⟨(R u113 Z2732 113),Z6847,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3716,(R (R Z7614 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R Z697 u30 30),(R Z4832 u91 91),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2112,Z5484,Z2112,Z2112⟩,⟨(R u113 Z2958 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4180,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5000 u76 76) u124 124),Z1079,Z1079⟩,⟨(R u38 Z2357 38),(R Z5783 u100 100),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),(R Z7211 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z268,(R Z4476 u100 100),Z268,Z268⟩,⟨(R Z1363 u28 28),(R Z5126 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2546 49),Z6714,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3546,(R (R Z7472 u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4738 u76 76) u91 91),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5379 u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2781,(R Z6887 u88 88),Z2781,Z2781⟩,⟨Z3765,(R (R Z7748 u40 40) u104 104),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4866 u100 100) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2145,(R Z5506 u124 124),Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u124 124),Z7050,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4285,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,(R Z5038 u76 76),Z1112,Z1112⟩,⟨Z2384,Z5851,Z2384,Z2384⟩,⟨Z3359,(R (R Z7258 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z315 15),Z4510,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5174,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2593,(R Z6750 u88 88),Z2593,Z2593⟩,⟨Z3594,(R Z7528 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z567,Z4761,Z567,Z567⟩,⟨(R u38 Z1931 38),Z5408,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2837 127),Z6931,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3832,(R (R Z7781 u40 40) u104 104),Z3832,Z3832⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2173 108),(R Z5631 u91 91),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7089 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z4072 u76 76) u91 91)⟩⟩,⟨⟨⟨Z148,Z4310,Z148,Z148⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5056 u76 76) u124 124),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5991,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,Z7330,Z3452,Z3452⟩⟩,⟨⟨Z370,Z4646,Z370,Z370⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5191,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,(R (R (R Z6799 u40 40) u88 88) u104 104),Z2655,Z2655⟩,⟨Z3672,(R Z7562 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z645 79),Z4796,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2016,(R (R Z5441 u91 91) u124 124),Z2016,Z2016⟩,⟨Z2886,Z6968,Z2886,Z2886⟩,⟨Z3877,(R (R Z7827 u40 40) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z4942 u76 76) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z2224 108),(R Z5664 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,Z7134,Z3175,Z3175⟩,(R Z4111 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R (R (R Z4981 u76 76) u91 91) u100 100),Z1051,Z1051⟩,⟨Z2330,(R Z5707 u124 124),Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R (R Z7181 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4448 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1283 u90 90) u91 91),Z5099,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u113 Z2533 113),Z6447,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3506,Z7444,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z449 65),(R Z4716 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1787,(R Z5353 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3724,Z7619,Z3724,Z3724⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4836 u91 91) u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2121,Z5490,Z2121,Z2121⟩,⟨(R u26 Z2969 26),Z7034,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z3998 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,(R (R Z5015 u76 76) u100 100),Z1086,Z1086⟩,⟨(R u38 Z2362 38),(R Z5787 u100 100),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3270 63),Z7217,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z284,Z4488,Z284,Z284⟩,⟨Z1447,(R Z5136 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z6730,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3563,Z7486,Z3563,Z3563⟩⟩,⟨⟨(R Z507 u76 76),(R Z4744 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u38 Z1873 38),Z5393,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2794,(R (R Z6894 u40 40) u104 104),Z2794,Z2794⟩,⟨Z3774,(R (R Z7753 u40 40) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z747 79),Z4882,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2155,(R Z5594 u91 91),Z2155,Z2155⟩,⟨Z3018,Z7066,Z3018,Z3018⟩,(R Z4043 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1122 94),(R Z5044 u76 76),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2393,(R Z5858 u124 124),Z2393,Z2393⟩,⟨Z3394,(R (R Z7265 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z331 79),(R Z4572 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1536 94),Z5179,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2609 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,(R (R (R Z7539 u40 40) u88 88) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4765,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u38 Z1941 38),(R Z5413 u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2847 127),Z6944,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3860,Z7796,Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4908 u76 76) u91 91),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2177 108),(R Z5640 u91 91),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3127 63),(R Z7094 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4322,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1181 u95 95),(R Z5078 u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2477 u44 44),Z6035,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R (R Z7370 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z380,Z4664,Z380,Z380⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u20 20),Z6808,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3683,(R Z7566 u88 88),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z658 79),Z4801,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2027 u104 104),Z5448,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R Z6994 u40 40) u104 104),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,⟨Z3881,(R (R Z7831 u40 40) u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z999 84),(R Z4947 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z5668 u100 100),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R Z3199 u30 30),Z7142,(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4117 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4953 u76 76) u91 91),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2295,(R Z5685 u124 124),Z2295,Z2295⟩,⟨Z3208,Z7151,Z3208,Z3208⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4356,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5085,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u49 Z2515 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,Z7397,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4692,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1736,Z5326,Z1736,Z1736⟩,⟨(R u49 Z2705 49),Z6815,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3699,Z7597,Z3699,Z3699⟩⟩,⟨⟨Z680,Z4810,Z680,Z680⟩,⟨Z2099,(R Z5465 u100 100),Z2099,Z2099⟩,⟨(R u113 Z2943 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4170,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z4988 u76 76) u91 91),Z1070,Z1070⟩,⟨Z2347,(R (R Z5772 u100 100) u124 124),Z2347,Z2347⟩,⟨(R u63 Z3242 63),Z7196,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4460 u91 91),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u26 Z1298 26),(R Z5119 u91 91),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2538 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3530,(R (R Z7454 u40 40) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u26 Z462 26),Z4726,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1814 u100 100),(R Z5361 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2762,(R (R Z6868 u40 40) u104 104),Z2762,Z2762⟩,⟨Z3758,Z7631,Z3758,Z3758⟩⟩,⟨⟨(R Z719 u80 80),Z4845,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2133,(R Z5497 u124 124),Z2133,Z2133⟩,⟨(R u26 Z2981 26),(R Z7039 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R (R Z5020 u76 76) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2367,Z5832,Z2367,Z2367⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨(R Z296 u102 102),Z4498,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1471 u30 30),(R Z5154 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2571 113),Z6739,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3574,(R Z7499 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z512,(R Z4750 u76 76),Z512,Z512⟩,⟨(R Z1918 u102 102),Z5399,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2804 u102 102),Z6902,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3817,Z7768,Z3817,Z3817⟩⟩,⟨⟨(R u15 Z759 15),Z4893,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2165 108),(R (R Z5613 u91 91) u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),Z7079,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4057 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4301,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,(R (R Z5049 u76 76) u124 124),Z1135,Z1135⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5868 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3433,(R (R Z7277 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z343 79),(R Z4586 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5184,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6784,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3641,(R (R (R Z7546 u40 40) u88 88) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z619 15),Z4787,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5431 u91 91),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2859,(R (R (R Z6952 u40 40) u88 88) u104 104),Z2859,Z2859⟩,⟨Z3866,(R (R Z7802 u40 40) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z903 84),(R Z4917 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2189,(R Z5646 u91 91),Z2189,Z2189⟩,⟨(R u127 Z3152 127),Z7104,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4959 u76 76),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2315,Z5698,Z2315,Z2315⟩,⟨(R u94 Z3213 94),(R (R Z7156 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z212 1),Z4368,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5090,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u113 Z2526 113),Z6219,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,(R Z7410 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z426 1),Z4700,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1762 u100 100),(R Z5345 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,Z7609,Z3706,Z3706⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4828 u91 91) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2108,(R (R Z5471 u100 100) u124 124),Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4175,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z4995 u76 76),Z1075,Z1075⟩,⟨Z2352,(R Z5779 u100 100),Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7202 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4473 u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5123 u91 91),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3540,Z7466,Z3540,Z3540⟩⟩,⟨⟨(R u26 Z473 26),(R Z4733 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1822,(R Z5376 u100 100),Z1822,Z1822⟩,⟨Z2771,Z6884,Z2771,Z2771⟩,⟨Z3762,(R (R Z7741 u40 40) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z730 15),(R Z4861 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2142,Z5503,Z2142,Z2142⟩,⟨Z3008,(R (R Z7046 u40 40) u104 104),Z3008,Z3008⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4276 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5035 u76 76),Z1108,Z1108⟩,⟨Z2378,(R Z5837 u124 124),Z2378,Z2378⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩,⟨⟨Z300,Z4504,Z300,Z300⟩,⟨(R u94 Z1481 94),Z5169,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2575 113),Z6745,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R (R (R Z7524 u40 40) u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z551 79),Z4756,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1923,Z5405,Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6915,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3829,(R (R Z7778 u40 40) u104 104),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z765 15),(R Z4899 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2169,(R Z5628 u91 91),Z2169,Z2169⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7085 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4306 u124 124),Z139,Z139⟩,⟨Z1168,(R Z5053 u76 76),Z1168,Z1168⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5872 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3439,(R (R (R Z7313 u40 40) u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z356,Z4638,Z356,Z356⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5188 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6792,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,(R (R (R Z7551 u40 40) u88 88) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z633 15),Z4793,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z2001 u40 40),(R Z5437 u91 91),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6958 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3874,(R (R Z7820 u40 40) u104 104),Z3874,Z3874⟩⟩,⟨⟨Z935,(R Z4937 u76 76),Z935,Z935⟩,⟨(R u108 Z2218 108),(R (R Z5650 u91 91) u124 124),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),Z7129,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,(R Z4963 u76 76),Z1045,Z1045⟩,⟨Z2327,Z5704,Z2327,Z2327⟩,⟨(R u94 Z3223 94),Z7171,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4432 u91 91) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1239 26),Z5096,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u113 Z2530 113),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,Z7419,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z441 65),Z4710,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1771,(R Z5349 u91 91),Z1771,Z1771⟩,⟨(R u113 Z2733 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3719,(R (R Z7615 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u94 Z703 94),(R Z4833 u91 91),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2113,(R Z5486 u124 124),Z2113,Z2113⟩,⟨Z2961,(R (R Z7021 u40 40) u104 104),Z2961,Z2961⟩,Z3987⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1080,(R Z5001 u76 76),Z1080,Z1080⟩,⟨Z2358,(R (R Z5784 u100 100) u124 124),Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7212 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z275,Z4482,Z275,Z275⟩,⟨(R Z1364 u28 28),(R Z5128 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2547 49),Z6721,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,(R (R Z7473 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z492,(R Z4739 u76 76),Z492,Z492⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5380 u100 100) u124 124),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2783,Z6888,Z2783,Z2783⟩,⟨Z3767,(R (R Z7750 u40 40) u104 104),Z3767,Z3767⟩⟩,⟨⟨(R u15 Z735 15),(R Z4867 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2146,Z5507,Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u124 124),Z7051,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4287,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1119 94),(R Z5039 u76 76),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2386,(R Z5855 u124 124),Z2386,Z2386⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z318 15),Z4512,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5175,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2597 49),Z6751,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R Z7529 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z576,Z4762,Z576,Z576⟩,⟨(R u38 Z1932 38),(R Z5410 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2840 127),(R Z6932 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3854,Z7792,Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4903 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2174 108),(R Z5635 u91 91),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3124,(R Z7091 u88 88),Z3124,Z3124⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z152,Z4312,Z152,Z152⟩,⟨(R (R Z1177 u88 88) u95 95),Z5073,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2454,(R (R Z6003 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3454,(R (R Z7355 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z375 u40 40),Z4648,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5192 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2661,(R Z6802 u88 88),Z2661,Z2661⟩,⟨Z3675,(R Z7563 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z648 79),(R Z4797 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2022,(R Z5442 u91 91),Z2022,Z2022⟩,⟨(R (R Z2907 u88 88) u128 128),Z6969,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3878,(R (R Z7828 u40 40) u104 104),Z3878,Z3878⟩⟩,⟨⟨(R u84 Z950 84),(R Z4944 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2225 108),(R Z5665 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3177,Z7135,Z3177,Z3177⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1052,(R (R Z4983 u76 76) u91 91),Z1052,Z1052⟩,⟨Z2342,(R Z5764 u100 100),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7188 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4452 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1285 u90 90) u91 91),(R Z5100 u124 124),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u113 Z2534 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7445,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z450 65),Z4718,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1788,Z5356,Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,Z7627,Z3733,Z3733⟩⟩,⟨⟨(R u94 Z714 94),(R Z4837 u91 91),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2122,Z5491,Z2122,Z2122⟩,⟨(R u26 Z2972 26),Z7035,(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z4000 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4254,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R (R Z5016 u76 76) u100 100),Z1088,Z1088⟩,⟨(R u38 Z2363 38),(R (R Z5788 u100 100) u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3272 63),Z7218,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z285,Z4490,Z285,Z285⟩,⟨Z1467,Z5137,Z1467,Z1467⟩,⟨(R u49 Z2551 49),Z6731,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3564,Z7487,Z3564,Z3564⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4746 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u38 Z1874 38),Z5394,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2800 u102 102),Z6897,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3793,Z7764,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z748 79),Z4886,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,(R Z5595 u91 91),Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z7067,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4297,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1125 u88 88),(R (R Z5045 u76 76) u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2395 u102 102),Z5859,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3395,(R (R Z7272 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z334 79),(R Z4576 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5180,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u49 Z2610 49),Z6761,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R Z7542 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4766 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u38 Z1942 38),Z5414,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2849 127),Z6945,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,(R (R Z7797 u40 40) u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4909 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2178 108),(R (R Z5641 u91 91) u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4324,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1185,Z5080,Z1185,Z1185⟩,⟨(R Z2478 u40 40),(R (R Z6075 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3460,(R (R Z7380 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4668 u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1712,Z5320,Z1712,Z1712⟩,⟨(R u84 Z2680 84),Z6809,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3684,Z7588,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z659 79),(R Z4803 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2028 u104 104),Z5450,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6997,Z2912,Z2912⟩,⟨Z3882,(R (R Z7832 u40 40) u104 104),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z1000 84),(R Z4948 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z5669 u100 100),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z3200 u30 30),Z7144,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4118 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4127,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4954 u76 76),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2300,Z5690,Z2300,Z2300⟩,⟨(R u94 Z3210 94),(R (R Z7152 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z194,(R Z4362 u124 124),Z194,Z194⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5086 u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u49 Z2522 49),Z6155,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3488,(R Z7398 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z406,Z4694,Z406,Z406⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5340 u91 91),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6816,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,Z7601,Z3701,Z3701⟩⟩,⟨⟨Z689,(R Z4811 u124 124),Z689,Z689⟩,⟨Z2104,(R Z5466 u100 100),Z2104,Z2104⟩,⟨(R u113 Z2946 113),Z7012,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3911⟩⟩,⟨⟨⟨Z35,Z4172,Z35,Z35⟩,⟨Z1071,(R (R (R Z4989 u76 76) u91 91) u124 124),Z1071,Z1071⟩,⟨Z2348,(R Z5773 u100 100),Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7198,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4464 u91 91) u124 124),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u26 Z1308 26),(R Z5120 u91 91),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2540 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3531,Z7458,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z465 26),Z4728,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1815 u100 100),Z5362,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2767 38),Z6881,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3759,Z7632,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z726 15),Z4846,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2134,Z5498,Z2134,Z2134⟩,⟨(R u26 Z2983 26),Z7043,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4273 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z5032 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2368 38),(R Z5833 u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3324,Z7225,Z3324,Z3324⟩⟩,⟨⟨(R Z297 u102 102),Z4500,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u94 Z1478 94),(R (R Z5155 u100 100) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2572 113),Z6740,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,(R Z7500 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z518 15),Z4752,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1919 u102 102),Z5400,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2805 u102 102),(R Z6903 u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3826,(R (R Z7769 u40 40) u104 104),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z760 15),(R Z4896 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2166 108),(R (R Z5614 u91 91) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3068 u91 91) u124 124),Z7080,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4302,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z5050 u76 76),Z1141,Z1141⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5869 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7290,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z346 79),(R Z4588 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5185 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6785,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,(R (R (R Z7548 u40 40) u88 88) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z620 15),(R Z4789 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1977,(R (R Z5433 u91 91) u100 100),Z1977,Z1977⟩,⟨Z2872,(R Z6955 u88 88),Z2872,Z2872⟩,⟨Z3868,Z7813,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z906 84),(R Z4918 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2212 u44 44),(R Z5647 u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z7105,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4138 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4960 u76 76),Z1023,Z1023⟩,⟨Z2319,(R Z5700 u124 124),Z2319,Z2319⟩,⟨Z3220,(R (R Z7157 u40 40) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z213 1),(R Z4422 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z5092 u100 100),Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z7415,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z434 65),(R Z4704 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1763 u102 102),(R Z5346 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2727 113),Z6845,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3708,Z7611,Z3708,Z3708⟩⟩,⟨⟨(R Z695 u30 30),(R Z4830 u91 91),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2109,(R Z5472 u100 100),Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4176,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z4998 u76 76),Z1076,Z1076⟩,⟨(R u38 Z2353 38),(R (R Z5781 u100 100) u124 124),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3260 127),(R Z7205 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4474 u100 100),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5124 u91 91),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2544 49),Z6711,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,Z7467,Z3542,Z3542⟩⟩,⟨⟨(R u26 Z475 26),(R Z4735 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1828,(R Z5377 u100 100),Z1828,Z1828⟩,⟨(R u38 Z2773 38),Z6885,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3763,Z7744,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z731 15),(R Z4864 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2143,(R Z5504 u124 124),Z2143,Z2143⟩,⟨(R Z3012 u124 124),Z7047,(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4282,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1110 94),(R Z5036 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2380,Z5849,Z2380,Z2380⟩,⟨Z3352,Z7255,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z308 15),(R Z4506 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1482 94),(R Z5170 u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2576 113),Z6746,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3591,(R Z7525 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z556 79),(R Z4758 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1929 38),(R Z5406 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),Z6916,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3830,(R (R Z7779 u40 40) u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2170,(R Z5629 u91 91),Z2170,Z2170⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7087 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4308 u124 124),Z141,Z141⟩,⟨Z1171,(R (R Z5054 u76 76) u124 124),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5959,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3445,(R Z7319 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z359,Z4640,Z359,Z359⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6793 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3658,(R Z7556 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u15 Z634 15),Z4794,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2002 u40 40),(R Z5439 u91 91),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2883 u40 40),(R (R Z6964 u40 40) u104 104),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3875,(R (R Z7821 u40 40) u104 104),Z3875,Z3875⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4939 u76 76) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2219 108),(R Z5651 u91 91),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4109 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4150 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z4964 u76 76) u124 124),Z1046,Z1046⟩,⟨Z2328,(R Z5705 u124 124),Z2328,Z2328⟩,⟨(R Z3224 u128 128),Z7172,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4440 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1280,Z5097,Z1280,Z1280⟩,⟨(R u113 Z2531 113),(R Z6379 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z446 65),Z4712,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1772,(R (R Z5350 u91 91) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2738 113),Z6854,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3721,(R (R Z7616 u40 40) u104 104),Z3721,Z3721⟩⟩,⟨⟨(R u94 Z705 94),(R Z4834 u91 91),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2115,Z5487,Z2115,Z2115⟩,⟨Z2965,Z7032,Z2965,Z2965⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R (R Z5013 u76 76) u100 100),Z1082,Z1082⟩,⟨Z2360,(R Z5785 u100 100),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z7213 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z276,Z4484,Z276,Z276⟩,⟨(R Z1366 u28 28),Z5134,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2548 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3550,Z7478,Z3550,Z3550⟩⟩,⟨⟨Z503,(R (R Z4741 u76 76) u100 100),Z503,Z503⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5381 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2790,Z6891,Z2790,Z2790⟩,⟨Z3769,(R (R Z7751 u40 40) u104 104),Z3769,Z3769⟩⟩,⟨⟨(R u15 Z737 15),Z4879,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2153,(R Z5508 u124 124),Z2153,Z2153⟩,⟨(R Z3016 u90 90),Z7052,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4041 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4292,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1120 94),(R (R Z5040 u76 76) u124 124),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2387,Z5856,Z2387,Z2387⟩,⟨Z3392,Z7263,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z320 15),(R Z4560 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5176 u124 124),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2598 49),Z6754,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R Z7530 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z586 u28 28),Z4763,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u38 Z1933 38),Z5411,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2841 127),Z6933,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3858,Z7793,Z3858,Z3858⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4905 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z2175 108),(R Z5637 u91 91),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3125 63),(R Z7092 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4318 u91 91),Z156,Z156⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5075 u91 91),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6019,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3455,Z7361,Z3455,Z3455⟩⟩,⟨⟨(R Z377 u40 40),Z4656,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5314 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R Z6804 u88 88),Z2664,Z2664⟩,⟨Z3680,(R Z7564 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z656 79),Z4798,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2024 u104 104),(R Z5444 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6970,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,⟨Z3879,(R (R Z7829 u40 40) u104 104),Z3879,Z3879⟩⟩,⟨⟨(R Z969 u91 91),(R Z4945 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2241,(R Z5666 u100 100),Z2241,Z2241⟩,⟨Z3185,Z7136,Z3185,Z3185⟩,(R (R Z4114 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4164,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R (R Z4984 u76 76) u91 91),Z1053,Z1053⟩,⟨Z2343,(R (R Z5766 u100 100) u124 124),Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z7189,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4454 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),Z5101,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2535 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,(R (R Z7446 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z452 65),Z4720,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1789,Z5357,Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,Z7628,Z3735,Z3735⟩⟩,⟨⟨Z715,(R Z4839 u100 100),Z715,Z715⟩,⟨Z2125,(R Z5492 u124 124),Z2125,Z2125⟩,⟨Z2977,Z7036,Z2977,Z2977⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4262 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1089,(R (R Z5017 u76 76) u100 100),Z1089,Z1089⟩,⟨Z2364,Z5820,Z2364,Z2364⟩,⟨Z3317,Z7219,Z3317,Z3317⟩⟩,⟨⟨Z287,Z4492,Z287,Z287⟩,⟨(R Z1468 u30 30),(R Z5150 u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2568 113),Z6733,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3566,Z7488,Z3566,Z3566⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4747 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1886,(R Z5395 u124 124),Z1886,Z1886⟩,⟨Z2801,Z6898,Z2801,Z2801⟩,⟨Z3794,Z7765,Z3794,Z3794⟩⟩,⟨⟨(R u79 Z750 79),(R Z4887 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2162 u44 44),(R (R Z5596 u91 91) u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3025 63),Z7069,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4298,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5046 u76 76),Z1129,Z1129⟩,⟨(R Z2398 u102 102),(R Z5860 u124 124),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3397,(R (R Z7274 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z335 79),(R Z4580 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5181 u124 124),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2621 113),Z6762,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3633,(R Z7543 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4767,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u38 Z1943 38),(R Z5415 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2850 127),(R Z6946 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3862,(R (R Z7799 u40 40) u104 104),Z3862,Z3862⟩⟩,⟨⟨Z864,(R (R Z4911 u76 76) u100 100),Z864,Z864⟩,⟨Z2180,(R Z5642 u91 91),Z2180,Z2180⟩,⟨(R u63 Z3140 63),Z7098,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4332 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1186,Z5081,Z1186,Z1186⟩,⟨(R (R Z2479 u40 40) u44 44),Z6093,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3462,(R (R Z7381 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4672,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u38 Z1723 38),Z5321,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u84 Z2686 84),Z6810,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3686,(R (R Z7590 u40 40) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z660 79),Z4805,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2029,Z5451,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6999,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3883,Z7839,Z3883,Z3883⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z4949 u76 76),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z5670 u100 100) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3201 u30 30),(R (R Z7145 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4119 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32406 ok32406)
