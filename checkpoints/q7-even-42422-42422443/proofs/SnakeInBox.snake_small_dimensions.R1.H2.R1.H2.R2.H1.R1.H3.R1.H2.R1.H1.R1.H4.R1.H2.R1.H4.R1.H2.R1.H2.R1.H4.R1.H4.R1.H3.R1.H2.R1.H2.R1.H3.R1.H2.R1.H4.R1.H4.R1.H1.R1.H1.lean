import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s36523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 9003056050843736145988) (lf 57349)) (node (lf 1826967) (lf 927847081589628992) (lf 1826967) (lf 1826967)) (node (lf 15637995717) (lf 9150422825756193669166) (lf 15637995717) (lf 15637995717)) (node (lf 16040911015) (lf 111057050468426) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550791339) (lf 8043564121643404345360) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967751) (lf 8043744299713359953998) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 9003001974662858768392) (lf 1990771) (lf 1990771))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 7896026202248525037592) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711091220) (lf 846758100181942292) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 113643749955258445950943288) (lf 11140792358) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 1008889885857701912) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 981897974504865820) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 15571083368) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 120959567364166) (lf 1056887) (lf 1056887)))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 1135020368882270286) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 9150566940944269787182) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241449) (lf 1062963874087403600) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 3359055) (lf 13624369291) (lf 13624369291)) (node (lf 1941645) (lf 9297996761853464100880) (lf 1941645) (lf 1941645)) (node (lf 6510223377) (lf 9298276025712291807322) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 7231871355800711905300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 8043708241229526974488) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553951382) (lf 1099000914557960212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 114360618450986) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378251) (lf 136352529055772) (lf 1946378251) (lf 1946378251)) (node (lf 1564735) (lf 7600842277067709333544) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 882806688410271800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 14093582418) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1543577607) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 7084234350616960499728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513099) (lf 9150548930943806783542) (lf 15906513099) (lf 15906513099)) (node (lf 9224444023324234301610) (lf 129757338239064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3227993) (lf 1140973575) (lf 1140973575)) (node (lf 3691405331) (lf 9150593946049359642640) (lf 3691405331) (lf 3691405331)) (node (lf 102158438020456222074355730) (lf 122604674023432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110105330) (lf 7231925398996240449556) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 83572884127876) (lf 107212047613968) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279021593) (lf 927833887449874460) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357961290) (lf 1004423674591936554) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 134152364916786) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 7600923341861002149928) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1099000917242314812) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 846774592386596914) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 22541129293831) (lf 3522871) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241161) (lf 1134986279256293392) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 9298276008120105762874) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 114358336749576) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107699) (lf 6862945483724127797272) (lf 4094107699) (lf 4094107699)) (node (lf 6241804309) (lf 891789698409218060) (lf 6241804309) (lf 6241804309)) (node (lf 16577880247) (lf 909808494495481876) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 107212584484888) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120665752) (lf 864791188308672540) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 53332555816989) (lf 14966931530) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 115461338054716) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778267) (lf 878304194132918326) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 9150566937645734903848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941733) (lf 1062957271447494724) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 8117513251714218213436) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 9002947967751213940810) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 981891934036115520) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 8043645202929371578414) (lf 15637995657) (lf 15637995657)) (node (lf 9076870068535266164902) (lf 1044946171204460618) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6198790635083801870468) (lf 3162439) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772115115) (lf 6863008529720864587792) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 97865930522636) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155217544) (lf 3506545) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 7600896311467144855576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 891794096455729172) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 134151559610406) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88520954912905) (lf 92361661374492) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094124061) (lf 1008923970718318620) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 15839518828) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 114362765934666) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 15101075617) (lf 1135024766928781398) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 9298276001523035996206) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255283307) (lf 115455096979538) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944059559947) (lf 3211601) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026049810471) (lf 8265006115321614434320) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448465) (lf 105015977697340) (lf 14027448465) (lf 14027448465)) (node (lf 8389566579) (lf 101165002326036) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 8265105198911463276568) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901719) (lf 1004400584578973734) (lf 8120901719) (lf 8120901719)) (node (lf 8389615723) (lf 129753781469226) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107127827) (lf 864783491928686632) (lf 6107127827) (lf 6107127827)) (node (lf 516143) (lf 9150368779262130241576) (lf 516143) (lf 516143)) (node (lf 876645) (lf 105015709204536) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 134154512400466) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 8264825971336519286800) (lf 96218610196615) (lf 96218610196615)) (node (lf 13624713357) (lf 9298276005921082507318) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441399517284) (lf 1099000919389798492) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301723147) (lf 3440987) (lf 5301723147) (lf 5301723147)) (node (lf 7717937171) (lf 783709901133414424) (lf 7717937171) (lf 7717937171)) (node (lf 133605361344659) (lf 1062954524547579912) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 7231970434992514236436) (lf 2023543) (lf 2023543))) (node (node (lf 10201768068) (lf 878304191582781456) (lf 10201768068) (lf 10201768068)) (node (lf 101717107875993) (lf 1116985074618007580) (lf 101717107875993) (lf 101717107875993)) (node (lf 121510733439179) (lf 12819251250) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 111063023042616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 864786790463569966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 9150449844055423057960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 882806687940509752) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524455) (lf 7084306408210998558736) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472298791052) (lf 9150512907644345892928) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040714415) (lf 127552476479496) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 3342691) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852236851) (lf 8264898033328603856920) (lf 7852236851) (lf 7852236851)) (node (lf 6241853509) (lf 945832893937762316) (lf 6241853509) (lf 6241853509)) (node (lf 9150697582724241866934) (lf 8117513229723985657876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 837753097467224088) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 927843783054671900) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 14966980688) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719069) (lf 129754989428796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 9298275998224501112872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 936857580520210502) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8707854098070271393852) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 8560280157574954451026) (lf 1597573)) (node (lf 6509830173) (lf 1116998268757737507) (lf 6509830173) (lf 6509830173)) (node (lf 15638077577) (lf 8043708253324154880046) (lf 15638077577) (lf 15638077577)) (node (lf 8121032805) (lf 1099000918181838922) (lf 8121032805) (lf 8121032805))) (node (node (lf 5033271307) (lf 3293511) (lf 5033271307) (lf 5033271307)) (node (lf 1548459) (lf 9150404794865009737744) (lf 1548459) (lf 1548459)) (node (lf 8191291231262545068174) (lf 9298167932724164952142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 111060070252556) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3408249) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9297996766251510611992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1004418175557320724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283625) (lf 7674737338654227218470) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6789122479188201341064) (lf 107214597963804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389140541) (lf 1117012562409111580) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537232) (lf 846774592856358962) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138689183988937637950) (lf 129755928952906) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 7600923349557583544374) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 1044950569250971730) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094371930122) (lf 3277139) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 8265069165716397735952) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712273) (lf 846751503112175624) (lf 1712273) (lf 1712273)) (node (lf 8121131109) (lf 111060607123476) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946329107) (lf 3441023) (lf 1946329107) (lf 1946329107)) (node (lf 4362543129) (lf 9298140881439586730008) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882073) (lf 122606687289382) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332411) (lf 103366038880306) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 981877083783847976) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8264961092519480180776) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 882810542942093372) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 16375513176) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 11208351879) (lf 11208351879)) (node (lf 819750800968704134) (lf 783705503086903312) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906513093) (lf 8265006138411358617658) (lf 15906513093) (lf 15906513093)) (node (lf 1941733) (lf 6789032397843495747592) (lf 1941733) (lf 1941733))) (node (node (lf 9731956871) (lf 3318163) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 927825091356753944) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 666609717040283660) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 8117414150532183326740) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184553) (lf 864786790262095900) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 120958627840056) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 1008901980485435427) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 8265069178910537269288) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 1098979471933505592) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740061028098951421956) (lf 3408193) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12416524425) (lf 8264898028930557345808) (lf 12416524425) (lf 12416524425)) (node (lf 44535523139655) (lf 9150548936441364922432) (lf 44535523139655) (lf 44535523139655)) (node (lf 8657936489) (lf 7674728314962298044424) (lf 8657936489) (lf 8657936489))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852204053) (lf 6862972505321892069400) (lf 7852204053) (lf 7852204053)) (node (lf 5973254165) (lf 1044912086343999500) (lf 5973254165) (lf 5973254165)) (node (lf 66528440295513) (lf 1062930883168370708) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 31337759285257) (lf 864774695835664408) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 1135009369000722460) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305051) (lf 1564760) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527037) (lf 13154058308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564833) (lf 878307492936286266) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 8264961095818015064110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 990900776048754758) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 945863679793578052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1099005860212703320) (lf 1204363)) (node (lf 4362346513) (lf 963883583041880142) (lf 4362346513) (lf 4362346513)) (node (lf 127556637982856) (lf 8043744282121173909550) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016103) (lf 122609505861712) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624254603) (lf 3244363) (lf 13624254603) (lf 13624254603)) (node (lf 15906349227) (lf 7896044212248988041232) (lf 15906349227) (lf 15906349227)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265006119719660945432) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1004423673115541524) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 101166478721066) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635278472) (lf 113262784528412) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139101174472891) (lf 1135043453861691420) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471083827036192) (lf 936846585403932722) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105567) (lf 120960238452816) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1220741) (lf 3195179) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 6198790635077291409424) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 8265069186607118663734) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 120952655151192) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187981) (lf 3408215) (lf 1187981) (lf 1187981)) (node (lf 1071961176664260750) (lf 9150548910053085855760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6107619411) (lf 936823495659749384) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028083) (lf 120956211920916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677893637) (lf 107215269134371) (lf 1677893637) (lf 1677893637)) (node (lf 8120639513) (lf 783718697226534940) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769369) (lf 12819185706) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599003) (lf 11946098738) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 1116985074618007587) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268288241696) (lf 7600896320263237877800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 122608163684412) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 129757942218856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 927820693310242832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906513037) (lf 8265105217603160948794) (lf 15906513037) (lf 15906513037)) (node (lf 909415) (lf 97865662087176) (lf 909415) (lf 909415))) (node (node (lf 13892706443) (lf 3473761) (lf 13892706443) (lf 13892706443)) (node (lf 133053390700723) (lf 1116976278524887064) (lf 133053390700723) (lf 133053390700723)) (node (lf 7852466259) (lf 828739303625916428) (lf 7852466259) (lf 7852466259)) (node (lf 16712130791) (lf 882786896731209748) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 1116999919636250640) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780456) (lf 1008901980485435420) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 107764756545596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778273) (lf 1116988373153112110) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 8265105207707556298792) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1004423676336767044) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 9002893916859104002108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520455) (lf 3522881) (lf 11342520455) (lf 11342520455)) (node (lf 1400875) (lf 6862972500923845558288) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298140903429819285568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385143260479568) (lf 7748569334452799012872) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114908697059469) (lf 3244397) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950966112276) (lf 8264925054926368129048) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7852498965) (lf 14966489108) (lf 7852498965) (lf 7852498965)) (node (lf 66528305946681) (lf 107763280150566) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84626873552489231146975240) (lf 927848735823216664) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 1008911876090232860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295962) (lf 14764728412) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513899808129212) (lf 134153572876356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564827) (lf 1008913531397734458) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 7600896323561772761134) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 1062972120894373958) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 1098986069003272260) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 9003074065242245660740) (lf 90117)) (node (lf 1564815) (lf 927848738507571264) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 9297996778346138517550) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 122609103208522) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268844169) (lf 3260741) (lf 10268844169) (lf 10268844169)) (node (lf 11745452171) (lf 8264925050528321617936) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 8265105228598277226574) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986913395) (lf 81373255860236) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 3441009) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633258023) (lf 8264961083723387158552) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 120957419880486) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 1008913529116033048) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362575931) (lf 1008919572671741980) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 15838576703) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 127556637229126) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 15100813465) (lf 981902379597906006) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519692063694914) (lf 9298140893534214635566) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712016041) (lf 1062963868517261392) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 15906349197) (lf 7600923328666862616592) (lf 15906349197) (lf 15906349197)) (node (lf 1513262256791076880) (lf 9298276029010826690656) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007157) (lf 747678907909849108) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 8265069170114444247064) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 12819152934) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 115460130095146) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3959660571) (lf 138551552344092) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 7895990182247599030312) (lf 532543) (lf 532543)) (node (lf 9445746397716005126304) (lf 909828286174543928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056383) (lf 120960372670546) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 7600743184681767469072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 8265123229802647207990) (lf 14027415693) (lf 14027415693)) (node (lf 1941613) (lf 134155384815704) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3277145) (lf 3154255887) (lf 3154255887)) (node (lf 7717969971) (lf 9298167898639304491024) (lf 7717969971) (lf 7717969971)) (node (lf 133605361377491) (lf 990866691188293640) (lf 133605361377491) (lf 133605361377491)) (node (lf 136355885498596) (lf 7305712375291212873748) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10201768082) (lf 878294295977984016) (lf 10201768082) (lf 10201768082)) (node (lf 106115288719529) (lf 963862685005709340) (lf 106115288719529) (lf 106115288719529)) (node (lf 104575551798932480008470554) (lf 1062954526829281322) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 103366441533496) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 837765192095219747) (lf 51131384569877) (lf 51131384569877)) (node (lf 869299194305118368) (lf 7896071247040891846696) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 891820484734795844) (lf 1990851) (lf 1990851)) (node (lf 1056865) (lf 1098976173398622258) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13745036271621) (lf 3359035) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298791108) (lf 7896134310629814681664) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943791) (lf 115457848393736) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (node (lf 3825623061) (lf 7084306412609045069848) (lf 3825623061) (lf 3825623061)) (node (lf 7852417093) (lf 1004411577950584844) (lf 7852417093) (lf 7852417093)) (node (lf 16577781975) (lf 9002920916466635718676) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 756688302966595608) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1008906378532012060) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 13959299135) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 12617187388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 188431) (lf 878307492667850806) (lf 188431) (lf 188431)) (node (lf 1876165) (lf 9298140890235679752232) (lf 1876165) (lf 1876165)) (node (lf 16443547845) (lf 1062972120760156228) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 990895278289256508) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 1098992666073038928) (lf 1106053)) (node (lf 2214830105) (lf 1008911876090232867) (lf 2214830105) (lf 2214830105)) (node (lf 15638077637) (lf 8265006131814288850990) (lf 15638077637) (lf 15638077637)) (node (lf 1908841) (lf 1062960575552520266) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 7084369458605781860368) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 9150566958536455831630) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 101164465455116) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 3539313) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 7896044216647034552344) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 909808494965243924) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 7231952430489609371686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715631349909) (lf 92363473354780) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389107771) (lf 1117010363385823260) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 16376127604) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 13556711498) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453030032) (lf 1008926176385433690) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14698537163) (lf 7084387493895012302902) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 122609640079442) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3162451) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852390) (lf 9150449830861283524624) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206735) (lf 666607518017028104) (lf 15101206735) (lf 15101206735)) (node (lf 8389566579) (lf 103364025614356) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 9150548914451132366872) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401625) (lf 1004410480183771174) (lf 5973401625) (lf 5973401625)) (node (lf 8389615707) (lf 134151828045866) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 878307491728326696) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 9297942731852075089960) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 122607895248952) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 14764703832) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 9150269686876188377104) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611403) (lf 7600923351756606799930) (lf 15906611403) (lf 15906611403)) (node (lf 16980484331) (lf 1062977068226936936) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154239495) (lf 3473755) (lf 3154239495) (lf 3154239495)) (node (lf 63225878437907) (lf 819738698689249304) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089990970954113218) (lf 1062924286098661384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 7453331363877431509012) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 864770297587589136) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 1134999473395925020) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139091) (lf 14966734898) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019293) (lf 114361557975096) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280084) (lf 878307492130979886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 9298023796645367906344) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 936856481008582724) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 9002893914660080746552) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3522875) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 7600815242275805528080) (lf 11342766217) (lf 11342766217)) (node (lf 1062970471896088716) (lf 9298086860234290741312) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1076488969238724782) (lf 129751499767816) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852154901) (lf 9150341748868272947224) (lf 7852154901) (lf 7852154901)) (node (lf 7852499033) (lf 1004418175020449804) (lf 7852499033) (lf 7852499033)) (node (lf 2039929) (lf 9002956945263654748180) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 837753098071392280) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 963872580610506780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 14094426194) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719037) (lf 134153036005436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319067) (lf 1008913531129298998) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 6863008546213539004462) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986815079) (lf 1004418178912763974) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 9003002003250161090620) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 9003002015344788996178) (lf 1138823)) (node (lf 2214797329) (lf 1116998268757762112) (lf 2214797329) (lf 2214797329)) (node (lf 127557309087940) (lf 8265069182209072152622) (lf 127557309087940) (lf 127557309087940)) (node (lf 7047258153) (lf 945870277333106768) (lf 7047258153) (lf 7047258153))) (node (node (lf 2885902347) (lf 3342663) (lf 2885902347) (lf 2885902347)) (node (lf 1400973) (lf 9297978747454954586128) (lf 1400973) (lf 1400973)) (node (lf 8781650092566125297806) (lf 8265123247394833252438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 114358605185036) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 7600923333064909127704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 81370236518420) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956283577) (lf 891803991590617126) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 720660063086346376) (lf 107214866432028) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311901) (lf 1135026961187029020) (lf 68723839311901) (lf 68723839311901)) (node (lf 106389051217826615441096736) (lf 1004406082942500914) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 1384581) (lf 1135030264486920288) (lf 1384581) (lf 1384581)) (node (lf 14698504331) (lf 8043645207327418089526) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094170578948) (lf 3391829) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384971407) (lf 9150512881256066826256) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206673) (lf 882780300131205128) (lf 15101206673) (lf 15101206673)) (node (lf 991349) (lf 114359142055956) (lf 991349) (lf 991349))) (node (node (lf 1946329107) (lf 3473791) (lf 1946329107) (lf 1946329107)) (node (lf 8120705081) (lf 9150593950447406153752) (lf 8120705081) (lf 8120705081)) (node (lf 8120967257) (lf 1004423674323501094) (lf 8120967257) (lf 8120967257)) (node (lf 8255135803) (lf 107764085456946) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1008898681950502947) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 9150404808059149271080) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 882808887433527356) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 127558113624156) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531660455) (lf 819734300642738192) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027366541) (lf 9150449853951027707962) (lf 14027366541) (lf 14027366541)) (node (lf 2072813) (lf 81372987424776) (lf 2072813) (lf 2072813))) (node (node (lf 11745239183) (lf 3375457) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 963853888912588824) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 1004393985764278284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 8707709960891962720276) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 963877532305375248) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184537) (lf 927837185984806940) (lf 136902151184537) (lf 136902151184537)) (node (lf 8191345281055680184474) (lf 14966816828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 127555697705016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 1008901980485607470) (lf 270363) (lf 270363)) (node (lf 614467) (lf 9150512894450206359592) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 107758515585092) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 7748515319844572790844) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9731907719) (lf 3440961) (lf 9731907719) (lf 9731907719)) (node (lf 15637881001) (lf 9150341744470226436112) (lf 15637881001) (lf 15637881001)) (node (lf 61028197556295) (lf 9298122889031309770816) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315726417) (lf 882780299661443080) (lf 7315726417) (lf 7315726417))) (node (node (lf 10035389081661512728588) (lf 3342697) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852236821) (lf 7084333434206809341976) (lf 7852236821) (lf 7852236821)) (node (lf 7852466197) (lf 1062926485121916940) (lf 7852466197) (lf 7852466197)) (node (lf 66528440295481) (lf 1098959680724205588) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 48929945329673) (lf 878307490654584856) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393243) (lf 927847081589604380) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 778328) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 120959433146436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 927848738104918074) (lf 1826977) (lf 1826977)) (node (lf 14430101703) (lf 9150404811357684154414) (lf 14430101703) (lf 14430101703)) (node (lf 7986798631) (lf 1004423676470984774) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 8117513256112264724548) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 1099008059235991640) (lf 1597587)) (node (lf 6509830161) (lf 981897981551394894) (lf 6509830161) (lf 6509830161)) (node (lf 127557309087880) (lf 8265105211006091182126) (lf 127557309087880) (lf 127557309087880)) (node (lf 136904835915945) (lf 990906273606893648) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3260747) (lf 11476787339) (lf 11476787339)) (node (lf 15906201741) (lf 8043618164838932889616) (lf 15906201741) (lf 15906201741)) (node (lf 6510223439) (lf 9298167937122211463254) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 129751768203276) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 4362543159) (lf 9150449835259330035736) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 1044916484390510612) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 103365502009386) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635262088) (lf 117660831105052) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091067) (lf 6715398561528040243240) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 1044940128856637490) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105535) (lf 127557308317776) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 6420151563962208682000) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 9150512902146787754038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 122610311200856) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 1071961176664227982) (lf 9298122862643030704144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718264915) (lf 945830694914506760) (lf 7718264915) (lf 7718264915)) (node (lf 139104933028069) (lf 127553281785876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 204821) (lf 684626310546522128) (lf 204821) (lf 204821)) (node (lf 35737953443865) (lf 819747494782369820) (lf 35737953443865) (lf 35737953443865)) (node (lf 12691900407449987498008) (lf 14966669354) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980598971) (lf 120958225186866) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 1116985074618228776) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705601568) (lf 8264979106917989695528) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 990895278490615868) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 134155988795496) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 981863889643995152) (lf 1384489) (lf 1384489)) (node (lf 15906611397) (lf 8265123232001670463546) (lf 15906611397) (lf 15906611397)) (node (lf 909391) (lf 101164197019656) (lf 909391) (lf 909391))) (node (node (lf 11745222791) (lf 3490145) (lf 11745222791) (lf 11745222791)) (node (lf 133053122240658) (lf 1134990677302804504) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973368853) (lf 846753702135431180) (lf 5973368853) (lf 5973368853)) (node (lf 16712130775) (lf 8117450179329202356244) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 1135014318145765392) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 1116988373152940060) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 13289119814) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 108864268189756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 1116999921649516590) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 9150548923247225389096) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 1044942878508122180) (lf 1908965) (lf 1908965)) (node (lf 3195139) (lf 8117504244514963456060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (node (lf 58827831894059) (lf 7084333429808762830864) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929432590) (lf 9150593972437638709312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395038999380048) (lf 8117504215927661133832) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 114908697043081) (lf 3309933) (lf 114908697043081) (lf 114908697043081)) (node (lf 1387172460931465236) (lf 9150368770466037219352) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 7852302357) (lf 1004400583371014164) (lf 7852302357) (lf 7852302357)) (node (lf 70926621024345) (lf 108862791794726) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054144109948558278664) (lf 963877532842246168) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029082) (lf 1116998268757737500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 14967079004) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 114362497499206) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826971) (lf 1116999922454822970) (lf 1826971) (lf 1826971)) (node (lf 14430036103) (lf 7896044228741662457902) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 8560280149878373056580) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3457297) (lf 7748542346939895201862) (lf 548869)) (node (lf 1826959) (lf 963875879145439267) (lf 1826959) (lf 1826959)) (node (lf 15638077639) (lf 7600923345159537033262) (lf 15638077639) (lf 15638077639)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 3293509) (lf 11342585993) (lf 11342585993)) (node (lf 15772016811) (lf 9150368766067990708240) (lf 15772016811) (lf 15772016811)) (node (lf 131405666967695) (lf 9150548944137946316878) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679251) (lf 91268860657676) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 3457393) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633159703) (lf 9150404799263056248856) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 882786897200971796) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 127554489745446) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026781) (lf 1117005965339246620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 15839256684) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 129755660517446) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 12953329809) (lf 1008923977362178134) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 9150593962542034059310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117020816129425576) (lf 1062972121565462608) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 7896071233846752313360) (lf 129754989936780) (lf 129754989936780)) (node (lf 1712335) (lf 105013293342740) (lf 1712335) (lf 1712335)) (node (lf 8121131123) (lf 93468420816916) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 9150512885654113337368) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 11140849702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 11409227818) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 837761893560287267) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8043564134837543878696) (lf 516155) (lf 516155)) (node (lf 1153045214564843680) (lf 936849883938816056) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 127557442535506) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 7895891089861657165840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 9150593966940080570422) (lf 14832722117) (lf 14832722117)) (node (lf 8389501035) (lf 1044956066809110620) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301739535) (lf 3359067) (lf 5301739535) (lf 5301739535)) (node (lf 3959840787) (lf 9298275985030361579536) (lf 3959840787) (lf 3959840787)) (node (lf 120410953375891) (lf 1004423672310235144) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754148) (lf 801722103438393364) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83572884127876) (lf 878297594512916496) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719513) (lf 981877083783626780) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961242) (lf 1099000916034355242) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 107764488110136) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 837765192699297838) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 8043645199630836695080) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1089999768121016514) (lf 1004411581708681284) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056833) (lf 7231970454783723536440) (lf 1056833) (lf 1056833)))) (node (node (node (lf 22541129293829) (lf 3391803) (lf 22541129293829) (lf 22541129293829)) (node (lf 1333122668064743462) (lf 6715371526736136437776) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 990906280788394124) (lf 8043708263219759530048) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040911055) (lf 9127526408) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204083) (lf 7895963151853741735960) (lf 7852204083) (lf 7852204083)) (node (lf 5570600981) (lf 909804096918732812) (lf 5570600981) (lf 5570600981)) (node (lf 16577781943) (lf 9002947938064399990804) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 756688304778575896) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 1116992771199516700) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 13960208464) (lf 6241869853) (lf 6241869853)) (node (lf 139105067049149) (lf 120958896275516) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778263) (lf 927848737836482614) (lf 778263) (lf 778263)) (node (lf 1613957) (lf 9150593959243499175976) (lf 1613957) (lf 1613957)) (node (lf 2007269) (lf 1098986074036666436) (lf 2007269) (lf 2007269)) (node (lf 3318163) (lf 1098981670956761148) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 990907372917162066) (lf 1138821)) (node (lf 2214830097) (lf 1008911876090257472) (lf 2214830097) (lf 2214830097)) (node (lf 14027366537) (lf 9150449847353957941294) (lf 14027366537) (lf 14027366537)) (node (lf 8121032807) (lf 1062960569982378058) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812045835) (lf 3227975) (lf 1812045835) (lf 1812045835)) (node (lf 102816082649227) (lf 7896026197850478526480) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 9298140911126400680014) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 103363488743436) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 8264979098121896673304) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 936830092729516052) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554745) (lf 846767995316830246) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715094446217) (lf 107213658325020) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1135024762163740700) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 16375513183) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 120959835799626) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 1117012567442522202) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 8264979114614571089974) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 990907373118521426) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 3195219) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 9298023783451228373008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709085573265) (lf 12818907144) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389599349) (lf 107762072190996) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 9298122867041077215256) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 936839988334166054) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 7674647268860702900266) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 927848736896958504) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 7084369471799921393704) (lf 1564859) (lf 1564859)) (node (lf 942115) (lf 1044940129259290680) (lf 942115) (lf 942115)) (node (lf 1958079) (lf 15570108504) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 9297843639466133225488) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832722061) (lf 7896071256936496496698) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 1062977062656868447) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 3490139) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 837753097467166744) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 981902380672499858) (lf 1062972116733624328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 7748479269057321205780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 864770297789153296) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297241) (lf 819750793317302300) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003542139083) (lf 12819300408) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019261) (lf 115461069619256) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 7896134297435675148328) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1004417079266902084) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 945857082723811384) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749927) (lf 7895963147455695224848) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472298741900) (lf 8043744292016778559552) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7449976937) (lf 134149546344456) (lf 7449976937) (lf 7449976937))) (node (node (lf 10035172900632860393480) (lf 3211625) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094107669) (lf 9297915701458217795608) (lf 4094107669) (lf 4094107669)) (node (lf 6241853461) (lf 76972190007308) (lf 6241853461) (lf 6241853461)) (node (lf 66528440393833) (lf 990873288056700948) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13745439023113) (lf 878304192119652376) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 1008908577555300380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 14966997074) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 114362363281476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 1116999922186387510) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 7084369475098456277038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 108858027212870) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 9003074060844199149628) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1098999263142838360) (lf 1204359)) (node (lf 4362346521) (lf 1116999922857476160) (lf 4362346521) (lf 4362346521)) (node (lf 114362498449544) (lf 9150512897748741242926) (lf 114362498449544) (lf 114362498449544)) (node (lf 8121032745) (lf 1004418179583852624) (lf 8121032745) (lf 8121032745))) (node (node (lf 5033517067) (lf 3162443) (lf 5033517067) (lf 5033517067)) (node (lf 1941675) (lf 7084387473004291375120) (lf 1941675) (lf 1941675)) (node (lf 8781650092566125265038) (lf 9150566962934502342742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 9395961868) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 7896071238244798824472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 122605479329812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 1062940778773020710) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828750302635278484) (lf 105557613084700) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8389107741) (lf 1117015860944044060) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537184) (lf 882810542271004722) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 115462680232016) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 1876137) (lf 1135043458626453624) (lf 1876137) (lf 1876137)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1098993770618060882) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206980094371930116) (lf 3424597) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 9298086833846011674640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 891787499385962504) (lf 15101206673) (lf 15101206673)) (node (lf 8389566565) (lf 115458653700116) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946361877) (lf 3506559) (lf 1946361877) (lf 1946361877)) (node (lf 3825541145) (lf 9298167903037351002136) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 1044926379995160614) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 114361155321906) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1008898681950724136) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 9297978760649094119464) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 936853738470637628) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 129757136912476) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583082487942) (lf 837748699420655632) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906611409) (lf 9298023806540972556346) (lf 15906611409) (lf 15906611409)) (node (lf 1957999) (lf 666607517547266056) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3408225) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 981868287690506264) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241853523) (lf 12818939916) (lf 6241853523) (lf 6241853523)) (node (lf 7986667575) (lf 9002857866071852417044) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 981891930814890000) (lf 3691175955) (lf 3691175955)) (node (lf 136901614182553) (lf 963865983540641820) (lf 136901614182553) (lf 136901614182553)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 129754720993336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 1008913530592428078) (lf 270359) (lf 270359)) (node (lf 680003) (lf 9298086847040151207976) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 122608700555332) (lf 15906709733) (lf 15906709733)) (node (lf 1157563659344150720) (lf 882808886963765308) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 92919001325703) (lf 3473729) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749897) (lf 9297915697060171284496) (lf 15637749897) (lf 15637749897)) (node (lf 43435743043599) (lf 8265123235300205346880) (lf 43435743043599) (lf 43435743043599)) (node (lf 8657936465) (lf 8117450172732132589576) (lf 8657936465) (lf 8657936465))) (node (node (lf 10035389081661512728584) (lf 3178861) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1387141674337452052) (lf 7600842268271616311320) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 7852499013) (lf 1004393986301149204) (lf 7852499013) (lf 7852499013)) (node (lf 66528306077785) (lf 101166210285606) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846101) (lf 927825091356811288) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 963875879145439260) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 1826904) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 127556503011396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269911) (lf 963877535123947578) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 9297978763947629002798) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 1062958376529264710) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 9002956971651933814852) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 873778601320824964) (lf 3490077) (lf 9003056064037875679324) (lf 873778601320824964)) (node (lf 6510092321) (lf 1008919579315667022) (lf 6510092321) (lf 6510092321)) (node (lf 127557309071496) (lf 9298122879135705120814) (lf 127557309071496) (lf 127557309071496)) (node (lf 15638257833) (lf 1004423677142073424) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 3293515) (lf 13624270987) (lf 13624270987)) (node (lf 1548429) (lf 8264979093723850162192) (lf 1548429) (lf 1548429)) (node (lf 53331750412305) (lf 9150593986731289870426) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 134149814779916) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 9298023787849274884120) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 1062930883168428052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 107763548586026) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 119859854393372) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 6862972514117985091624) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 1099000916571226162) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056439) (lf 129756331606096) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 30239724199943) (lf 6715299469142098378768) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027415749) (lf 8043744286519220420662) (lf 14027415749) (lf 14027415749)) (node (lf 16846250155) (lf 127550328922200) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8265123208911926280208) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1004418174752014344) (lf 6107586579) (lf 6107586579)) (node (lf 1135043461982863588) (lf 129752305074196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 237589) (lf 684626312694005776) (lf 237589) (lf 237589)) (node (lf 66524816023593) (lf 837761893560287260) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 1004410480452206634) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 127555295051826) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143888187405) (lf 1134999473395925027) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705568800) (lf 9150422822457658785832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 1044940129527726140) (lf 1892547) (lf 1892547)) (node (lf 1056889) (lf 134156257230956) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 1008885487810871312) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832672909) (lf 9150593969139103825978) (lf 14832672909) (lf 14832672909)) (node (lf 909359) (lf 103363220307976) (lf 909359) (lf 909359))) (node (node (lf 13892706439) (lf 3514795) (lf 13892706439) (lf 13892706439)) (node (lf 133053390676114) (lf 6420223625954293252120) (lf 133053390676114) (lf 133053390676114)) (node (lf 6241804357) (lf 882810539720867852) (lf 6241804357) (lf 6241804357)) (node (lf 16712130743) (lf 9002893894868871446548) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 83565232750616) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628641944) (lf 1135002771930857500) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321755) (lf 13557555274) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672121417788) (lf 111063291478076) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1135002771930857507) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 9298122875837170237480) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1044942872669577284) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 9002947960054632546364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778629) (lf 3178821) (lf 10268778629) (lf 10268778629)) (node (lf 10994736874783047434250) (lf 7600842263873569800208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 9298167925027583557696) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395038999347280) (lf 8117513223126915891208) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 114909770817677) (lf 3342701) (lf 114909770817677) (lf 114909770817677)) (node (lf 1387172460931514388) (lf 9297942723055982067736) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 12544308438262711205908) (lf 828743701672427540) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 66527500640313) (lf 111061815083046) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210772) (lf 981891931351760920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 1135012667535654940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 15570108479) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 115462009143366) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8043618181331607306286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 936859779543466058) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 9003002007648207601732) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3490065) (lf 1062958370959065158) (lf 90119)) (node (lf 8191210140627507527822) (lf 963877535526600768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027382921) (lf 7896071250339426730030) (lf 14027382921) (lf 14027382921)) (node (lf 15503777959) (lf 1004423676739420234) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342651529) (lf 3342661) (lf 11342651529) (lf 11342651529)) (node (lf 12550758539) (lf 9297942718657935556624) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 9298122896727891165262) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 747674509863337996) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 3482023) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 7084387477402337886232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254355) (lf 1004410478975811604) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 129753513033766) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462613) (lf 1135014318682636312) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311931) (lf 981902372551442460) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 15838576735) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 134153707094086) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1409392645) (lf 1409392645)) (node (lf 15100813457) (lf 1117010368419266646) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9298167915131978907694) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1099000918584492112) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8043645186436697161744) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 1564767) (lf 15101206735) (lf 15101206735)) (node (lf 8121131123) (lf 97866467393556) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 8043744270026546003992) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288983) (lf 14966636582) (lf 6510288983) (lf 6510288983)) (node (lf 8389615731) (lf 127554758180906) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959644179) (lf 864783491727163427) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 8264925063722461151272) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1004418177973239864) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 129756465823826) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 8043465042451602014224) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463941) (lf 9298167919530025418806) (lf 15906463941) (lf 15906463941)) (node (lf 8389501029) (lf 1062970465587028060) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154239499) (lf 3391835) (lf 3154239499) (lf 3154239499)) (node (lf 7718002739) (lf 756688302966538264) (lf 7718002739) (lf 7718002739)) (node (lf 133605092909203) (lf 1044909887320743944) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110105316) (lf 9002812830075578630164) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10000416900) (lf 878301992559493136) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184567) (lf 1008898681950502940) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 11945893938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 108863999754296) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 864786790262095907) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445602264933595545760) (lf 8265006128515753967656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 909834883244310596) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 7748515317645549535288) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440712) (lf 6862945479326081286160) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1062963874826322060) (lf 8265069192104676802624) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040911023) (lf 120955406614536) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094058517) (lf 8043537104443686584344) (lf 4094058517) (lf 4094058517)) (node (lf 7852417045) (lf 936825694683004940) (lf 7852417045) (lf 7852417045)) (node (lf 16577650871) (lf 945837291514511380) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 864793387331960860) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 13959422032) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 127555966140476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 516111) (lf 963877534855512118) (lf 516111) (lf 516111)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 1099000917779185732) (lf 1876165) (lf 1876165)) (node (lf 3326211) (lf 8560280145480326545468) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1098993765584666706) (lf 1204357)) (node (lf 4362346525) (lf 1008913531800387648) (lf 4362346525) (lf 4362346525)) (node (lf 15637979273) (lf 9298023799943902789678) (lf 15637979273) (lf 15637979273)) (node (lf 7047274537) (lf 1062972121162809418) (lf 7047274537) (lf 7047274537))) (node (node (lf 2885787659) (lf 3260743) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422538) (lf 8264961079325340647440) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125297862) (lf 9150593980134220103758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 9150422813661565763608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 945837291984273428) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456441) (lf 882796792335859750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715631349897) (lf 95660598911004) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362575901) (lf 1008926169741606940) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 16376389748) (lf 53332555800657) (lf 53332555800657)) (node (lf 974943) (lf 127556905664586) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 1135026965952036954) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 9150422830154240180278) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 1004423677276291154) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206973497100812292) (lf 3227987) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11142328850567594819598) (lf 7896134284241535614992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843409) (lf 14966390792) (lf 1843409) (lf 1843409)) (node (lf 8389599349) (lf 108861583835156) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893651) (lf 3408255) (lf 1677893651) (lf 1677893651)) (node (lf 4362543145) (lf 8265123213309972791320) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348761) (lf 1004418176765280294) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332443) (lf 101167015591986) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 963877533915988008) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 7600878305864728363048) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 15838576728) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 756683904920027152) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832771269) (lf 8043645209526441345082) (lf 14832771269) (lf 14832771269)) (node (lf 1941739) (lf 1099008066416705644) (lf 1941739) (lf 1941739))) (node (node (lf 9731956875) (lf 3539291) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 864774695634042904) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089988771729391762) (lf 1099000913752653832) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 846758099712180244) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 878307490117713936) (lf 1677910023) (lf 1677910023)) (node (lf 106115288604825) (lf 837765192095219740) (lf 106115288604825) (lf 106115288604825)) (node (lf 120410684874907) (lf 14966784056) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492573) (lf 12348751928) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663780156267462668) (lf 963877534318641198) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 8043708250025619996712) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 945863680263340100) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 9002956965054864048184) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740061028098951421958) (lf 3375425) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 8043537100045640073232) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 8265105220901695832128) (lf 1695823) (lf 1695823)) (node (lf 7449976913) (lf 7231952413996934955016) (lf 7449976913) (lf 7449976913))) (node (node (lf 82209907356971112272592904) (lf 3228009) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852236857) (lf 6715398552731947221016) (lf 7852236857) (lf 7852236857)) (node (lf 7852466245) (lf 990868890211549196) (lf 7852466245) (lf 7852466245)) (node (lf 66528440393817) (lf 1044916484390453268) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 18143619751945) (lf 864774695634100248) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 1116994970222805020) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 720959) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 115461874925636) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 1135014320695902262) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 8043600166933097791534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 122608834773062) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 891820484265033796) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1062977062656868440) (lf 1597575)) (node (lf 6509830169) (lf 1135014321366990912) (lf 6509830169) (lf 6509830169)) (node (lf 1044949476048404616) (lf 9298086850338686091310) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13282196222757368004648) (lf 114355585351760) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476770955) (lf 3195211) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 7600896307069098344464) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 9298140915524447191126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 120955675049996) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 3506553) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 8043645190834743672856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 990873288258060308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 97867943788586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828746454143238280) (lf 107215269134364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559227) (lf 1135030259721961500) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 891810589130145842) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 13959364688) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1155205) (lf 3162411) (lf 1155205) (lf 1155205)) (node (lf 15302197380) (lf 684626310076760080) (lf 15302197380) (lf 15302197380)) (node (lf 129207314800843) (lf 9150449851752004452406) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155211) (lf 3359063) (lf 1155211) (lf 1155211)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 909801897895477256) (lf 1728595) (lf 1728595)) (node (lf 1024117) (lf 9932832788) (lf 1024117) (lf 1024117))) (node (node (lf 1946361877) (lf 3539327) (lf 1946361877) (lf 1946361877)) (node (lf 8120639529) (lf 9298275989428408090648) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 1099000915765919782) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 115460666966066) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 1008913530189774888) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 7084387486198430908456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 1004418178241675324) (lf 1876163) (lf 1876163)) (node (lf 1056893) (lf 134155183489116) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981128999046) (lf 864770297587531792) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14832771213) (lf 8265069188806141919290) (lf 14832771213) (lf 14832771213)) (node (lf 909419) (lf 747672310840082440) (lf 909419) (lf 909419))) (node (node (lf 11745222795) (lf 3440993) (lf 11745222795) (lf 11745222795)) (node (lf 102266796662930) (lf 1008889885857382424) (lf 102266796662930) (lf 102266796662930)) (node (lf 5973368901) (lf 14966423564) (lf 5973368901) (lf 5973368901)) (node (lf 16712130803) (lf 7748515297854340235284) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 1008913528579162128) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495894168) (lf 981880382318559260) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956933029609626) (lf 13154115652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 134152767569976) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 1116988373152940067) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 8043744278822639026216) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 990899676537126980) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 8117450201319434911804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10268778631) (lf 3506497) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279962468488) (lf 6715398548333900709904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465414) (lf 9150566950839874437184) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380159482921549904) (lf 891787498916200456) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10035389081661512712200) (lf 3195245) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1387172460931514418) (lf 8043564126041450856472) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 6241689621) (lf 12819005460) (lf 6241689621) (lf 6241689621)) (node (lf 66528306077753) (lf 103365233573926) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846089) (lf 927825091357073432) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 981890277923356700) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 14765514844) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 129755526299716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269903) (lf 981891933633462330) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 7084387489496965791790) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 1062958370959122502) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 990899676335767620) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 9003074085033454960744) (lf 1089541)) (node (lf 10805780625) (lf 1117005970372755534) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 8265123225404600696878) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1044949469739343952) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476885643) (lf 3342667) (lf 11476885643) (lf 11476885643)) (node (lf 1941693) (lf 9150422809263519252496) (lf 1941693) (lf 1941693)) (node (lf 5436465169) (lf 9298167939321234718810) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 7896134288639582126104) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 1098983322371915796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 111062083518506) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946378259) (lf 123158389325852) (lf 1946378259) (lf 1946378259)) (node (lf 138551351550138) (lf 7084333443002902364200) (lf 138551351550138) (lf 138551351550138)) (node (lf 1013431976714698912) (lf 882810542673657912) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056431) (lf 134154378182736) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 6862873421732043227152) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771275) (lf 8265105215404137693238) (lf 14832771275) (lf 14832771275)) (node (lf 15772246187) (lf 129749620613208) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3178841) (lf 1140973579) (lf 1140973579)) (node (lf 3959873587) (lf 9298140877041540218896) (lf 3959873587) (lf 3959873587)) (node (lf 63227757748243) (lf 74773166751752) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863588) (lf 134150351650836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83572884127876) (lf 878285499884830736) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 864783491727163420) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 1004418177033715754) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 129754318340146) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 1134999473396146216) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 9297996775047603634216) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990891) (lf 1098983325056270396) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 8117396152626348228658) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 1116971880478375952) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 9298167921729048674362) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 107761266884616) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3539297) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 6715371531134182948888) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852499027) (lf 882782499154460684) (lf 7852499027) (lf 7852499027)) (node (lf 16577880279) (lf 891794095985967124) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 83567380234264) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405433495704) (lf 837769590141796380) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 68725987057755) (lf 13556768842) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 114361826410556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 516123) (lf 1135002771931029550) (lf 516123) (lf 516123)) (node (lf 1613893) (lf 8265123222106065813544) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1062957277017636932) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 945859281747066940) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11342520453) (lf 3195205) (lf 11342520453) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 7895990169053459496976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858300559) (lf 9298276011418640646208) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395038865129552) (lf 1062924286098604040) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 720655664502898824) (lf 3285391) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 12544308438262308438036) (lf 1004403881905946644) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 113643749955258445950943320) (lf 114360350015526) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252196339615170568) (lf 1008889885857439768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 963883575726948380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 15570821224) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 13288276038) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 927847081589604387) (lf 1564823) (lf 1564823)) (node (lf 14027382981) (lf 8264979110216524578862) (lf 14027382981) (lf 14027382981)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 8707908145663846449220) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p36523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x248c46988b91082075428a516b8f7e14cc2b5915722d308448b3c8df0396207e43d881ea28708748a1516583561ccc25c8544a2c71cec1bc51618a6614a463745998afa1662786c5330a522f62743cea31e1a06fc743515f8a6e14cc2948b28a2bb0ebc0ae830ea2b708442b5857d0f7e210437f915991ae244e48a8912a2af15f4108856b0b2945568aa915715c60c9c56f5157867e0cb45d6515586820cac19e8afea2a717f43125151809a453e01780889dbb3b747fc84db1fe944de3ca879d0ee9133e34f84cea26b44dc89a514d8b121b8c1fc8522a297348471b84e51bcd45267bc8ebf09ca3ea28a3c2230329133e09484cea28b106420e847d07f9450e2be87c70b2a42bc1dd5141834a12e42a1513f8b0a088c3e585a086f70eb41bd513d83d607d40c8513b8062013404451398446168241fc62d011e16bc13e88e910da20fa89bd13706760c945d9513797920ca461b5135960a2bac1918b1aa267047c26851318022005c044512f805e050400a8088a25b013412b512b8b0e162426551298c0a18043d8512785020de2892c3dd023e133a891c73b06f54486316822f2121447e3e683c6a23b0f74267511b8bda011430b806d223323c43f8c8d10fe1445e10f81988d1317f412945f381860aba181c5f30d120c0c2d782450fd223a21bec3ad06f944561d6873b06f9444e3da86af0eb50aee1d882baa2234414884510f8b9a185a886c2b72217199c33185c4a21308bc047827ea20f107481a841887971f4c1e55105a0da1fd2881ce5b01d63a2a880cea91cb605cc7a750ff807204fa87ec79d0f261c8287dc7b70eb53be677c82611ee943e60af8520a1ef0eb4348869506fd41861e9862f20c243c287ac1eb03ea064a879c3ad0d221a541bc50f1845e025413f488591a22212877c1eb03ea0662876c5e7007a08da740c5e50d7d39f63b986c09ceb39f474084e31ce94106303904091cb04f40e548418a66165241dc3ab0fa608a41e3482f8f9a1de2402c4a104361f0c2be865d0752030c1b188d311b224b44838821108224ac402890521d20abc07980f50cf619f413c85ef0086023c010862d0b9209fc41e883b11a224343f188e5105e00242d7824502aa1b440f48791033a1c941be50eb8fa608a41e450e98cba0ea406182aca1cf034c08250e58f9a0f22871c7bb077143862be87c30942165a86fc225079143761e785d107c1424e0479092a0d3173c83450dba17e1f243d850d987b2162c2c483fc83371f4c0cd47178e1e1c5c3d8484d812a09f2084c91b1099040e08481ef0205169601c82368337161411485a4832f065c0f6819a89a704a42694307874e0c1a86bc7ed10fd42ae1d190aaa1ab00941f050d387b2014c06f83fc9e5b08bc1188f2ca1a3007482382d30625433e43790cd925a2102865c57d0b2e0724864c8d5218f248c40c50c58442430e0af8198a18319f4838d071114142fe39b87350b8942f631b866aa1770eac3e88347079542e61d583caa16f06942a350b58cba19f2859c65d04760aba249c58b01be124a858c57d043a42ac2cb90af90ee236e46e88daa15b0e743bb50ab843a0ef2854c15d04420d140cc50a78e6606ac1b550a58b0e0eb43a287b0a1471a7c09482daa143034c11280fea13f1a3c2e286d90d8542462d790910c9142762fa804707dd1fb648e87eca13705ac0365099896a41e2391c05908311c7e39187950e3d425e45b892d1015425601c8146a127008407580aea12323d448d88e0a11f0f84324888111f3243447c508d8dce05a41894895912a246c43e418583120614103508b8d3a1d1416e50898dce05a42905087842207a42ca8821125a234a842c89512361fd2841c70b0e221ec2840c1530d9641fe0c0870720fb204c46e8916a0f707bc0f682bb0f4a0c520a4c7390aa9050e0a4800f028541e62c285a480ab015412b5077a0b2081c0c3813ea0eb18ac324506582ee1be452550598236046410344938cd2124a15cc3b105711df62c58669092d1dee3bd87930ef90016002800320c920ce2c584928fd31fa4419489191a2224241bd059106d41ce3c8867d125641c649689009113246c44a47d98fb22222837c889123623aa836c91b106d41ae4458896a0c718b483150698ea61922458c15f040d1f863f088b0a0cf001400088ed8bda0fb23eec7dd11d9222e3ee888aa0cb18ac213506391ea1922830c42720bf1f9441e505d8c92416e44a9059923623d282bc4011ef522763db867c905b247441642b587620ad23f2c7e511394156416891d1071414e3de87029057246c4155051921a20ea827c5ef0c2d413646c904b920e2012824c16302ce0072823c16502c20072822c15b02b200721e4c3ab0791410e06180f4a083016412b503f90c624b448f43bb87460eea81ec11d05b51b1e3cd879705060ae2360c6c70b6a1b0281dd03b06660c6c1978bb2a07740ec61b831d179140ee1908337175940e681c903b06720c8457f503ba07230dc18f8b1aa0730ccc18d833116092cae29a85330a4e2caa81bd03709aa13a47e350379f9213747e65035894a0ff2819c11d20631a5416d502f82ba0662816cf690ce63d9a815c79b0f32014402a8206a0531e643c981b50aa9409e81385330a52324a813cc9d0a4e3252812c035028d3ba626b84e91dd1408e2e1807900fe0072810c21d0771) (ReplayFast.packedGroup 6 0x7bc0fe8192a437057418a5219809a095290bc81d10bd485612a8316a42746cc2cb52118bfa0952907c5770b45483632d8478a417190c2365209834a159c3958546a40f10ac2ab51eb842247aa902c2290b41480e2158492a40310ac8ffc1b50e8a155a8fec3f30921205609b81ca8f070fcc24a87a50a4519fe0bd8815119d19e633f87830cf147ee1088596a3f3083c8fbc7c5077547d606283bb01ea47ce4038876a3e3034c15c51ef8f8e0eea8f6c031046d47ae87091e9a19207328f3c8db109147963e383bb23c742bc2cb51e1818a11e28efd1d30cf94776482867ca3b721e448551d9844e12cc2d151d7806246928ead0c71019474e8e38598a3a3204c43b51cf834a1cac8e6c4b90a89472e32d867ca393165c8e3c8db1211471645087fea38719a415c51c18cbe0aba8dfc5fd225946f67328e5f09de39b2404c0f5101219f28ddd04b103546e61cb82dca36f1cac2a251b583fa06628d9c75d236323fc46a51afa1c246b682680f487970eac1e551ab844643528d4c885104d469e01c91a58bb608da8ccc15302f9012e3f388d2809301240258206a2db1f8c41351658baa18928adc221217145560f488e8a28b03cc33d88099012242a8a0c4010a4544d61f98522a24f031407a510d8f7215b42ca50e389c63ab286ac4af20f1434643588dea19704a434f82dca16f002c00a8146a163029c081508f8eb6173c3ae4805875a2012843c3b1233142061ed9144907f08bc41f507b875e4342830c57d210d410e1e7908ea06b1b2c8b64303845a0c0a810c3b122193b7610890ca926f14c484049358a66456a499d1791db924c62bf914090831efc420492d874642c2491c57f22c9248604a90608be70ea42f9491d8762449a48dd155226924561d190e2921b0f3c86a484d8c5e2132483c57f216d23b60f8907a91bb0f4447643bd87460ef2156c3a9055909fe117827e84fb08bc13e48d18432410a2cbc57d0b2d0fa61e883e887df0f441f74309874e0c22122c22d0489090e1168242848308b412042af87520aba213c3d3084d0aae1d482aa859b08c416648cd874640821dcc3a307710ede1d183b6876b0e8c1da487b87b240d21f0c3cf07c10fae1e883ea87db0f441f643f187a20fc2260c3d50981150e2bf85428a8f15fc2a344798b0611e22a0c57f0a81209643d882490f321ec43c486b90f621aa430c87b10c1212e43d884a902b21ec40a480990f620220f4c8dd03d1207646e881c914f2374453486d91ba2332403c8dd100d204e46e8812801321b400447fd90da1ff23f9c86d0fe5213e436884e8fc723443f147fb91a21fea482c9071209229648388a4908f241c42348b5922a22d242ac91510a922ee48a88ba91ff248c49048c79246231a459c92311652196491886490a7248c42948e3925a238a3f3c92d0fcd231649688c4916f24b445b48a1925a2282431c92d10c521664968858918723fc4614899921a22623fcc90d0ff122a648e88a891c3246c47047d792361f5a455c91b11551e464998790925f24dc3c8492b925e1e42474c9350f21239e498879091c724ac3c845af91c616ba470c8e10b5d20a647485ae904f239c2d741e9904e07a2412c82903d1208641281e88fcf20840f440098fce00223f1c7e300111f7e3ef80088fb71f6c00447d78fae002240cc2110afa165c46a89231032068c0e589210e5a1d6c469892d10c60bac1b54369874a0da21b5c3a506d50db61d2836c8a8b15fc2a245118b02144228ac5810a29144e2c085128a2f160428b44778b0611da23dc58308f510961e9842488530f4c214442387a6108a2cac57d0b2916462be85908b2715f42c94ee989e23ba28bfc21d22fd458e1d691628293161c0a4513b84d644ea88fc3ab223d0f2e11483caa273161489c50f98b1243e2891c3ad224544ce1ee9132a1c3086c87050ab8f8e42aa878c62f21e1468e11290e689a71a7c26950a7874a429a84ec3d121390ade1d882b6892f162c24b45518b0e154221dc3db087512462c58490891f162c24744958b161252188c3af06210c561d78314862f0ebc18b44cb87ba132a1bfc3ad06fd0de61d6837886ef0eb41bb44cd87ba1332292c5890a49148e2c485228a431624290430f875e0c3a189c3af06251b1e06b86c687fb0f641fe44d187ba134228ec5890a39147e2c4851e878b0eac1e243c787560f1a1e1c3ab078516862c285a08ab3161c2ac45558b0e15522a9c5870aa5155e2c385568b3f16142cf459d8b0a16722d1c5850b45461e1ec9186a3030d348c0512b87ba44aa8d0c5e50b4942262c49088a11b0ebc846519f82fa467646b880f922a203a8cdc4b10205208e41181e8a333047c82c90f921a5465e2eb8625232b16ec35f5193807604fa45ec8dd1179216e48a885aa323019c72d518f84a2094c00585b1046d20d68668834a31b08841e4518b80a2461412a518984460662391c04d0e45461e02c860707f9461606d80d70039460e2de801704a946061d786dd02ba0c4a8bfc57d0f8e16528beceb91eca06fc74b517b8f8e14d42b5813722ae43248b85179a2f2136427984ef1dad45e68bc84e709c63b628bccee709f63fc2267c3dd099d3a867508f0f09f63a8a750c4f309de3a828bbc56b228545d60af914ca2e7002c12b5171841e0e148b7c1a3039545b63df858122ca12e446288c7125a)) (q (ReplayFast.packedGroup 6 0x4bfe00592fea7931dc43625385875e0eac9c253c7808a05c403653c5875a0ebc1d88de585b20b5c2dd801504b136561d683af1bca4e746ca53c3811e02ba9e0c63f01460a3a9dfd2d70c2d4ef631688e0a77709a42d253b981d635929dbc5cb0dea446a9dac2691b594ece44587da91bb1f6446e53b1875e0ec49d7c60700b209629d6d29d03954eae0bb806ca75317b41f453a7812a18bc21453a5812202ca9d1c6930d794e861d683af02521a7c16f539f810e40e29cec69505b14e6e04780b2a73318b488453978d264aba9cac6eb06b54e4e2f69391808a0fba9c7c5ed221d4e360438198a717047c0a25389881e1c829c2d38506b14e1e3499132a70b1e6c3d48718a707064c1ab538180624dfe2f28236a6fb0ebc1d8804d04a14dee32e867aa6b714c49ad5379874a1cb447152318f8a0864918469d898e149234cc69d0d314dde396875ca5c300748c292e0a6eb0ae415d8285049617129b9c79720f14bee30592fb083149fe066927ea623157c39587b9042249b41ca9310a647086c06293230b314dc611083c2a6df06d43a28554a6271ee4989536d8f9e1c72068c0cf01a20072907c7cb241d4dae8f983bca6d3068c9b3c72d06d54be611492f8a6cb1b9418b53638f72157c2cb5099844e4262815c79720560aea9b0c21b093a4a6a9afc6d502ae0c229aac35126a94d762b681cca6b7054c3658514a6b3216c4335357a3621d7a9aac7d1217148961c69224a6a7241440d51e9a3d216529a2c32d26894d463668308a39718548e5534f8cb6238a9a6c1690a49493e10b924ea697157c56d52138e56484a9a4c6cb0e054d160a89344a68f049c0918206a68b1efc10b8539249d4d0e395856321f54d06218855695672acc250849f191d2ace560849b15654cfe33480df09294c160ab9304a67b0db44328870a58b4b141f051ef843a47ba99dc31b15214ce634a86c2a66f086487487c5219a21bc1de5335834a1594472528d91c64a32942c20d09421f0c2b59284a6670314106849d24da4cc682680f2a65f0a041be51458f86086c8a2532d82ae1b540f4885f060d40a63c99028809715f4297815300961662995c04304894c1e3349306a653470c6345327826a082c0e553258e561d72977d2ef0395422e3ce908b06254c662b4931882c30584187532388f24c8645288d8a14f0afc853531f857e0daa98ac569042e4c5298ec11d05ad4c6e0b48522a63343ec8d890e0a62f057c29153158a6a4c4e2ca9311a3621d6a987c30710c224ba986c0c501863052909c7b924254c2e8c282baa6130f741ed8552a60f037c15d53058daa0c1a981c4af03354c0621981b30aad4bfe00a813ea5ef10ac97b52fd82ae1b548aa52fb80ba03d297cc7d30b4547168e280f4a5ef1e4c3cb855725eb07dc4194ee58d6e04f477251bb81ea46ec0e552d3868642e43ca879725a54bce1cb90eaa5e324a40e652ef903a21a2912c1a30e5a48940e652ed90aa0bf2975c80f10414ba62e683e0a5cf010c2f7916ca5cb24a43ad52e3a452073240cc56d10314b8614182b8a5bf057c89a52dd857a0c4a96dc1a50a894b660fb8556a5af1f742d75261848e0adc15a87a524c149de23d84790bda49dc21452d5887e1562969c247057649860fe8314a05306d49309028a5a3069c1b55265872e49928e1c0df23854b3e05792cd8ffa221a965c88707c14b2613f80430a2f1f8c41e41318262145a963c8990fbd4b1630b92c38fba21fa960c29105714afe3d18778a57b0fcc24a52bb8e860a241be527d875a49f2024c02f0092007295cc3f3091d4ade7f28ecf09f63f5295ac04901114ace8d88594a563203c43983bca55f175c36152078e72481a956c3f709214a2e1088535026e4a2c8ab51e5843a4792955c5b30b7e1b0a949c28725254aa613c837ca54f04dc0e452a5918e2352951c4b90a814a861dd929f839a4a7640e8876a537031407951458cb603148a252998bb609cc2d25265a4d20a041e481eb03de499294bc79f24594a560f783c8a5270b3c00e526383460e349315291844a4392947c23906294a36480867aa51746740c152898bc61b0a943c7950f3a1de247ec7fd11f94a1693390e0a50709b48d052818dbe1ec293fc65f08f149f639f837b0d331a643d8527b8cbe0ab293cc797057549de3f28826a4eb00a40595273850248b40fb9114a4e30e4c3dd83baa4df030c079526d8ada49ae3dc8596a31b1f348c6526985021e4c3cb837d03ee48b2933c8d9120a412c46990cd0186197485a85f304c203d2932d22d0f3e0df2931c72d06d94986851837a91631624458525f8f7649761dd875d24b723fc43852598fa648f292bc7d30b411fde05986170fba1fda92ad1d30cf5494e321846aa4a31294901524f8b3246740c051b38f8646cc870524d883e11e28ecc7cb0aee4762925c80f100548162bb87cb240949268268598a48f43343ff524583fa0642921c2850c814906066847aa47f1d142ac523d84420d3c85c523b826e05f228bc19f039503fe36a81570a2d0206040821f01fd48e625091e4a46f057418951e18cb6478291ac41f08d148ce0619231877647cc079522f8e7e06b416a837ea4571974915522d85020ae2915d1f923b619ea914c8c5102d489e8638822a44b1d74494c81f1251488e0428102a44306ac399836ca43f07348dd80f2a43b) (q (ReplayFast.packedGroup 6 0x34cc8c38df2815b029c6c093fd19f202b447783d3012232f47178dd90b9a00a423584651c0e0f8443e8889199210a425d84bd11c21f5c2f68cc51be533263178cc8998b16242c591871a66101c0218cc49c0f08bc664c2951a8132f64778091014e11ac6648cbd1b93137426a8dd4997b4ff46e885cd0052511465e4cc981224ff429f85651ba21734660c029197b02cc3fe92ca91df4ff46ff8e0709ba3722056d3fd1b0202b4228840d07fe511c9fe8d7b11de13546ba48ef9c6638ac65e8deb0b92008402285ed280a330444688ef07dd330644c8cc091df1fbc477806d0a62185a660c7f9199102b69fe85850b12162ca2380ad1c7638bc70e8cc12886100c6f9850508e2320aa21ce1d014e08142c2858903e6161c0808cc501d62af425c8ab69983387471d80a71b020814100858903e6162c29a85270a6633046f99187080634cc0808cc504c203ac5368a4515720d540cc4cc18f3216243d3858b07ce11c420d8b1f190a063439040ada7fa36046608e2b1c2a163c70a8091014e08142c481f30b1651242388deb230e100c6978101197a010c130802101d601aca2187ef0aca1fe405654498b0a161c2c58c890aca2e0a660c5850b0e162c29f84d51c3251240758cc1080637bc23884a119115126053820503e6510c08080852341510e2c28587288615ac55e54479bfe380c26a8e06a88b16142c3856b0ade194c64f54438b0e296a664c8f91991510608e82dc99930244315842901223322a1fc27123d950f648988e6a877141423885850b12162c29a8c82a257011c2fa83eca1b316242c384cd225600542dd90d8a8731f7ca1bc89927c950d61e48360a867467c2ca4937868224daa18c62b0a7e108aa17c4550839410e2e89042a85b46842f280390f321e9c2c3858b028e006421d85bf0d860d54390542b8b0e162c31fc0a30c7e10eaa14c11d284f1a5416e54258ee615e2285c7470af111ce285850908ea11cc8aa4759a4b61d62a11c5890b0e134aa10c11d02894d2e329877896634d2ca108b2f0ada2cc2a10c5610ace2cd2a0fc6950d89507685c9038a4f7033493d540d810e2f5a557caaf2819506ea078596a8330444342916ca82f1fe43f754158f8a196c10c849f282747741de54118f861284870940fa38e19f2a05c7f90fbd2abe102858903e6162c24d84a128162abaa06c2050b0a16240f9858b1906127c55b940b81060402a04c7c5076d47768ee8874a80f496c3ad540584b64682a01c5e10b4950062c4858727f54ffe08e90fea7fb1a4c89553fb823e1332269c3dd09a5338e2f091ec99a7338c8c38cd28ebf1ee43af53f98e8a06d41be525d8f761cac92e53f784420d4c85c53f58afa15a4356884122b21c0a9a5cad526962b5a9f9c34906294fc62e693ef8dfa097c30b53ed808e090a9f5c7390aa14fa62dd8256a7cf0244057408d811a1f5a9f2c09127c718ac21353e18616095a9edc73b0eed4f5e2f7932aa79b17b430b47db905a1f6a9dcc30b05b54d36373934ca7630ff4027841ca6fb0244315905d084d38861d683ab1c414a862a49132a0cf1f041dc8d950e05392e93887e710dd38d610792a09c431dcc1cf4e0b8bba1b126fac08b051d377e0b9806c9b6318b43244d9b877a365643c89189ab71f041de4d1f8b664f323f4c7e9110d33769d08d431aba33746ad8d1f09ca38d266ecd4319ee13ec66e829d05e636c26aec3ad075e4e726adc2bd1b29350e1d683af2639348e048853f08513326059856720e923760488426800b348c9be88dd1a8623746cd8005004a32b2002cd9b27ae348c9d893db000a11242218416800b348c9d88d5d1ab6332446e80051aca114c6aa400588e2001483590669b374df46914cc991ba3324691937d1a8732b40108cd49993000c9eb8d2327623324229844908be38847058e4b1bea11c4833888d1132109c31782931a853326691937d1b3600941508cc89b37348c9be93d72762377c22c841691bb366c9dc88dd276b355422f8d8491bb4ee49da825b1b364f5c69193b126fa09a46bf8d5b1aaa32b42298449008a4f846b28d5d11d611c446e53b9a76a4f5c9dc8d7f1b0a348c134937d04b64f8c47887f127ca32b46a6804500da05dc6b853e59a464ec46ad53e39a4609a412d93b11ab64f862f685c90c2e353437e8d70a7bf23f483a53b9a7720a5469c53b9a76a366c6aa84511a464df412d93df19aa32b49dc806b0fde1fe49e153df9a464df49d88cad008a356a9eed06b084d4f6641e87fb27354ed669183b1075e463a6d6cd650ce636126cdcd2326fa32b469183af07624f649ed8d2307be4f5c6cd890d2762356c6d68d2307be4f5c6cd890d110e1fcc9e7816b27694f6e9eb8d7ea7b3096c8c753b59a460f7c9eb8d9b121a21fc3ee83af07624f649da918ea7b30ebc1d5938f1a9a09a4375835ea7af348c1d783b104da1a229e2c6932239376e34985c49b7b098c012888710fe1fcc3ee806d065a443a6d6c5ed004a0ebc1d5888710fe1fcc3ee93cf221e05ac37590389b3f064481c4d9b9b360ebc1d88269231d366e6cf8ddb0ba2392c6d693c51b360b8414f8dbc9b3f0ebc1d885c90b9a172c6ef918f04d2367c14f8db105c236529bec26b26f9208642d8820a7ab045c3eb53d382a64d249e8d07d02f94f3e022806ca79b16fc35f539582d64e529e5c6932249) (ReplayFast.packedGroup 6 0x42bc4665495844a42e2a49c5ef2589524609d817c816b091c9f940b1816a000c058548f804a01ac86bd0d7121952368ac8598a91750f4383548981a60ad233bc8d9120a19daa43c2b10cd51fa63f483e0a90b18ac8214dd9861637649f05483827a3b72962c5cd25894f4e29893d2a6eb442c9ba532d8b024cb2025c217009541ee2e1907aa8f31b7ca3c542d8aba50b2a34c02907c14fd63da93f4a427157c9095323893a4c8a8a2c49f22894d76108935ca62b1ee498a522b8f8a48aa919c219246540d6296903490330e2c40c515f8bee51a2595d15f1655513610d944ca8871584a2153f18bde4fc2a40c5d120e940ae06d902aa4df08649375239843648e28e7c565239d24c62b28930908315f442050b3875242ca126c16504994f5e13093d6a7e705749f9469d8dbe1a729b4c38d26d149c61079270a4db084493652078aea481a426c22f109923363e388cca89f129ca27547f83d607dc0824f118bda17bc788547d8b9a2432a3dc08f0c5a09f2a3cc5c3209200741fd8522a8ef41640a35475885e0364248531b8dce4c6aa39c5f70bf21ec29fac53327e951c63668306a8df0a049fc546d8b2e4c8423d546b8c6e10eaa34c6310baa1712a33c053040d09361268314a8cb3e5c73280eb1d29518e2f78242a3af09d48eb54618d320b72a2fc58b01aa081aa2ec21502f925ee4bd85c4a8b7083c10c8215146d393e2968e4ea8b315f42c08c98a8af04ec56c5455827a04ec5674b2b96562ccc595852b1931514e15f82f8a5230e7494854518cc21712a27c57108564bdc2d181eb03de155c3cf8832a89b030c250933121c124b63e3892ca893031424f865b08f5495e1149256a88f1f2438c53f78fa24fdaa22c65b2821510e0d292c2a85b149c49192a50b254f2610881caa5d3086c24e9362a58708440e64e4f8f7e4d22724c8df10f242aa720c345032938ee34a86be9bab17946ea4e2f8bca00dc6eac269046d34c63058685199333246988e2f1bce13cc6ea4e2f89f613c47214d319a6233249fe8dd109e238aa698ccc909ca136c6ea4cc99c5e1034664845b1c764ff469884db1c2a19cc7194d319a5e34c271dce2f081a332422d8e4f09e638643398e40999333249fe92c31c9213cc71d4e2f998a0f9c30592e927fa106c2278cc9999238bc26d8e3aa78f008c9e352e9a5864ba42798e3b198a0f9c30593bd889e106a974ce4908b6113c727d4451c9d4b0e27c84ed1c8538969fe8cc989da13847154cc58c161a146628cc899a7334c20c4e1d823a051a662c4f309b63312707c12d0d0934be1359380897712ec6974de3a1da10626ecc01505b534be2f685ef199134ae13490ec998b33149fe8d2e99a7114c20d44bb8bda17bc6698cc527fa12ec69784d71a55334e30584f30d0912ee2f685ef0c164ff469784db09aa02b425d845d19a534be2c4858b1a5e461c6f54cd38b12162c6694d458bba4f2269fc7f311251a1667c8d3f0d0a11843428d3f1a8a376422b845d2342050c2c4858b010e105c8c382769bb334fc34287990f4216142c38579053a1dda6e6d3b1082535163428d3f0286117422b818d0839350634685ed212134fe0568cd691df08bc2e493bc8d0b1a1405688ef19ae0a746c48d7b0eaa354a477c685015a23bc6c04d1982fa47441dc48ef99ae36246bd829d052617246a98d3b11de3584221944891df18b483a809511ea41b444490f108520d9429f8d4b284635b2342c0ad0542335a056c0ad0d0a111c6f185870b1618d421d808b088e112c6c08d5925d2221c3fe829f0166354c0e28d7a8d0b1a1468a8685015a23bc6908d3f09d6346269fcd21088a13bc68348ef815a1a1447793fd1a22111426b8d0691df1a1447793fd1a2123be34284d51a311a166c08d89015a387434288ef0ce610fc6e648efa85623bc01485c907c218b4a2148ef814e23bc7078d449a7b4b0c88748efa802138c69f46859c3a50ac3428d411a7a500426e8d3e8d0b38746ac8d811c3a500434288ef1c4a137471b48ef9c4a3922342c68509ea23ba342c62d045e17246e88d2b1bb20f543a8868521213876712843d088a50046c094450ce6385426f8e1ca597008488d4e25a85a050a707d2490549381e12d90ec9bf300640a3485390a60bf26b4c18d0289333644387fd27852abe0c68142815b02b467c8d6900522abc22d8d58955f36040108029014e2abc6668de380523562666c44f28912abea008e0f1c66378c6668e41089e100c7128df9259614145574d6999f250046b48e07288e38cc26c8e40a8971fbc3fc80aea88f02b467c845b1c0e3564a0084e309de38aa895c4712255381e6b480ad1b12381c6c74d69815a36042e48d610ce635a4227944707c23562a24c6731ad1511e31594438b0a161ca218880a37708348dd54458ce6389aa21c8f90a161922a1dc5ef0086098412154258dfa2aca965d4011c6616242c584031bf23904a1d84710a0a2c7a924c5850b0e5092703c5850b0e1dbc2bc4cbd843a1f1c1de90af22fd02b60568cbd1a3234846f9c4eb1a2932f60568cbd280237cc26a84eb1c6d37ce72184df1c55371624e80c50436492407a4d2b8b12162c2f785ed1a56461c6e24d33a30e1062664c5890b1634c48c38dee998b16242c58d37230e37ea65ec0ad1c92500471784d91c7523be2718e2e897716242c585ef0bda)))) (q (q (ReplayFast.packedGroup 6 0x46c488955e98a4a281aaf3c39515595796865934cabc7011c12248198f8612846008819185120562b788149a3314c468c55d5abaa295c1c68a94aaf30ce4abc55e1a29a1712aefc3f30a4957761c4838b16f9576e1c7838314a9576606280c31825214e1ca885283a304d40e855d7834a4a7aaeac387072629529a4cd952691574e257859caba308541058a56ab9f082cad8c1352b6157362af8b76ab9708742cc54e98d9a53a2abac39d2ae9572647f8756a6970e049a555c782761adc27e55758ca620baa85c2170b2655d4a8540ef81de165aae2c6b30dfd4fce13693f2ab8704a426855c1ab822aac19c8a40ab830cc41998a4aa9930c6c5f9533ba6765324555533b86664ceaa6dd4db20f10fc602383f0ab7f1ee4a3655bd873a20baaddc391071e2982856c79f0f2e42b2adcd25708ae066a546c6cb151956de3159090ab6b1a4c74055b3959e0c9c56555b1857e550aad7c38918a512b611380d5095a0412ad0c09f2b4156b63e083b8ab572de4628838d18f92c2e2968b2d1616206456955a98bfe0ff2ad3c4b12b31569606a8490a8af04f4a2b4f13808a010c78955a3843a084410b8aceab4318e4147559f8aca31d2acac5b12b2956765be856118f141ee126907aaa6354e4a984b7187060e3c1c88b70ab372c641058b789a33054c68c55998172040a0e8c38f2aca4a740e85597854a0dec14755958b6619aaac9c5d1291d071e107838f2aca4a740e3529f841e0e3c94f9564ab230e3c1c18b6eab1f0e3c1c88b5cab071eb43cf87ab0f2e560aac6c37f073d562e34a8e80ab131064228841aab0f0afc98251c7a38e53b2ac2c6cd0f7e53a2ac1d12904b1552650b8a03140e265c4f887b50d5a160c3659548ab0304f456b557f80320502ab8c32d2ae1552e09b856f0f7214d4aa5555583da5552abec33f0a6e2452abdc2bf06d155be09a820b0f6a55baab9c1512ae5557e0d281e898b71cac62d48538e56159c0d2955e90a3214c48842f790a20bda830c561034a4182abcc5392aad55de81f90a6aaeb23540ed90c7039154f60a986cb0a6e0ce4a9e53d1a7a21c1aab8c7b52ae155ce29b953caae3082c29b81372adf1ab4aae54af82a21b34a57556d871e4cd2ab5c23b26bd55a64538876aacf04748125565841e0e3c1dc55638a6615ac8bfc33322fd55862dd85bf0cd5534e2b88554922b04dc10a83930ade24544398877101e2074a69555f839624a64949112aabb05443669512a2cf1f1c1989166aab707b4290416586260c440b28254aab305443dc9432aaaf1ee409a856d2a9555560fe8104a2cf0e3c8b3555383d60f22a8dc56f2a3555460d1838911c9553e35b82fca867085c29a813b0ad250caaa6d1590e09552e105859511ae235440790c729a7534c0be5549a6f21cb41c69547923e1d6aaa2c581239e1cac463892aaa874da41c681a325dd459e10b8135233e15ac8ab81db22cd51463329450aa8315ac09b8593233a05eaa9fc7ad0f565262114c22926a9346610a8d18aa7b04ec3599512a93f054410b831f293d346609a838f1a3154ee01a8140aa6b0d543cb87a52a6954e61ee83d90a3954de1ee869f0b894b4e1a192d3048e23b2a9ac6230e41445e0ae834d222d467e29a8217026e467c8ab55338e6606ac2a25531a092148aa97c2bd0d411c2634986c28e0b1c243c08704a41f12bc907552d86920962a95c11d2129548e35787bf2a4554a61088a56aa4f15d42ab55258d6e04f427e55238b22235c46a891311fe1c0c3c39112aa4312dc2ac54fb8a4653ec28e551f842e0544a85551d8e560694a8dc75b2a3324a40e5551790b60c1aa8ac137039d502ea0580b2aa274f4438152b3826a4acaa88c8d72a1f22d427e550d80320054070550ba33e164aa7bc135067214e43df94f7293953460b48316a5670e54a68475fa5661d7a9abc7bf0d5e4d5aa84c1570a294d5e2b6926d072a4d5aa83c7970f4a1c628b4d1690b2d54161a3871aaa07085c1098a70aa031ee42b48594a9ff15c42ce54fd89721452a7dc16309a153e62678558a9ef076c76e54f582a251c2a79c5570aa206bc88e51e38f8e478c46654f18f861662a77c15102f953b63e18590a9d704dc5bc54e98d661c0aa73c3f30cd54bae975817ca9cb41b4884534589364d12a71c74911c545fe1c7917e87e317d41f854e1836a06b4268507d830241f438154df87c6105aa6ec169062903be82680eea7db17d49f654db83da148aa6cc20f07262452a6bc8c710e1075611384b30209074e09a8178839f073c0e981d083071c2448b881302ff060c0ea817ea9ab068c8b5c13d22d5534e0ed81caa9a315b493690c903a1533e35781351da953363dc8818a997461c86982b4a92f00041f050e7a1ce525aa64c3211515531e18f8baca98b531419c832114795316548831f1495530e53594c1893629c2a5fc33915e5525ea4b8104a97b432c18b54bb8aea1dd2a5ccb1b0a6a31eaa5bc1b506fd52d602c8254a967010ca47409781ae025aa58c2170a721b340a887bf0b32235ca57c80f10b6244ca38817d05d61c0aa56c2bf28e152ae35182f6a9531ed43578702a94f1b340a89154a94b1efc10b85390b314bb69768872912320c4448909ca94712ac83c54a18d661c0204bc0970569527e09a949da33e1662a4dc39905b9526682c813ea92f0354335517fa2fe) (ReplayFast.packedGroup 6 0x1ab464644a38ce6363425188a91bc213bc71f40038b0615fc001405380a60ff2454c4a31b1a5b7c454844b2da922a62e585810afa332c37a84ef19be371cb62889b112e230c454853b1c1a13cc26c816b196634146e7802f27155b7e23096d5adaa13bc2758dd6adab374cb66c4f51c71332e6e98ced112a3802251c4a31996117c2238ced1c025b1444b888b1152383465f84032d9938362c1857d2da9332e71f84a39b1a160c2be96df09d6391c22e844519e63834b628897111622a49d484a31bee03ac2018ccaadbf117c22d84471b1a160c2be84eb19de3814b628897111622a49d484a31be203ac2018cc2adbb07d429056db8f9e1672b6ccd1709e638e2b6bc4eb09f2344ab6ac0eb09455b4e44593a8912b00a4b62889507c15b462c1857f0b0215f464983f319115b3e36d8718ad9b4ea46f656cb87c65b2cb6685db1bb95b36b6586730bc23782b65d6cb1b1a13bc33985e11c7d000e44687d9113221f4212800307c15b162c1857f2d895b2e6c685db09de38f2b64c04f0825026604c801cad8f160c2bf862b08454ea62c1858127515b160488424ad87047c00e55e187ae0f8caf056c1808a0faab5fc68d0981069e836809304fe069c3eb56bd8f9a0f12995c62b085101ae010806a9b7b17bc021887d1b7a20ac99556bb84e6065ab28c4012ca15ae632d856b0936506ab5bc56d072648e289cc7cf22715ad63e18596ad6747b42d89218a3c708748f156b18d721aeca2856af875e1b743d849378426019c49b56ad8446167ab55c79709295aa63718522ad4f1a6416c52ef83464bbc93156a58d6e1acc51a56a38d361a5c3d856a18e2a4aba81fc7b50e5a498c81f875aad3f1a4434787b0a69308643e09349077947062f286c48eaf1cac2b187569b5703348e04da99b5636a41035097a12e14529b5c6d90dae17127e8c65b093e19ea7e6c21926d53f267e68fd109c63f22b4ec219018a1f1432d849f10115a6e1a6921aad330fcc89a969783fa1252b4ad3e7210a4f929b5d36b01e902d636e80b4ad270b04183569182a61b2c3e083bd10e6203c45d891328ba4d6c2738702a3a34744b0c568f8c325a3ab43c7c32d0d5a3e30f90bead1b1f243ba568b87e64cfab44c7bd09425a1c46b88d91226241437f878d0cf95a1e10d84a10b3142ae19f90aaad0b1ae4a2356838db6148ab40c3931c6901c6264855880df01c4000806eacff3ec47db84e91ef118d631a843aacfb180c3d856758d6659d2b3dc27121d959e67d882e91e7159de3e785a0aceb1adc5f4567387b60f5c235567184320eeab37d36b01e5593e0ae8190894f129c24956298d26132ab13d64f2c52589ab36c4af0b3d5926b248f731f6e13ec75c566b89ee3dba918c49f246159a67b98fa309ca3ae2af6c87310de216c43195ed060d52f60b4931b211252d4a5e566784d20d82b32d02d1ebd34c66988d80acc7088cb30c7cf20f1597e1a986c2a8371f0c108941aacbb07040e28eaaacaf0f64b2b565b96e6312c1c68c6aac072cfc5e5838d176d56aeb0195aaacb315ac2ae8b76ac672f7c5f38567168d57462b59632a8d31744a3450358aba40d2a43c639290d53d610995d0a4830cb4a7a465f8cbe490284cc7cf2131537637394dca96b181ca5a469d82c61a7297dc67325f511ce2c18472a20f582488355fdabfa53c2b2bc5ff0b8959563df8594999b00a466683e0aca7584437c86fd1f75594622295a4ac9f589cb26c4ef09e23afa2fbc5f70cd542ce86690b2ac970fcc98d4933926645e427884d71dd554fe017953eac4747441da5149809a58ba871d62321c64522b24d6491d7e13d4756564989f213dc7bc5647867a2ccab1cd63906460cf462256458c02094ab21c15102a630fab0bd61718f547263e191c90cf558deb1b9618ac8314ac5ec46778f8619dc2cb54878c02521ab1fce5b1ea6098477a51df843a477ab1ec5ff090219aab1dd63723ed58e663d832b186958de8ed9612ac6b136c2769012ac6715745a2563188ba1dd2b17c60104a958b67de84fb1d79146e28d8558ac5719cc73556299f6213ec75b56279ef23dc42798eacac4b05cc75c5623a292588627384fb1edd587e7328fad04c23c02b0ec7c32835586e3158f1eac2b121c85e55c3a08a066277dc04500863bea34fc69f2b8558163d295390a3a130c885559bac0a566aafec7c3281d47763e291dd23f156ce196955cab4756ccafe54b9a97214dcb0a559bab46566aad9c33f2b654f260d28561279158663e283bcac2f31bc2988b18ac2b14cc58c56138f8a19ea871d0e31d6958467a78fad0dee3ec292ac7c324a9583e10e87c70b3242bc8f7560da3b647da080c1ed03fa0402b05c6cb0a2158261ec83d70831581e1ec83d708295816ad18215041e2b5ab01d603070e0e4c5b6560398be0e145cb56018172119aaffc72b034a159c2a25519aa321d72afecb65064a2b620eac0b903a957ee08f86a0a1a349b48689262abf357e41c3839316dd57e65cc838518c157de3cb91aaa947088ca5154e78bfe539aafac20d0ab65542a29c85528a554860ce9520a91b1abc727c7bf0a5a523472755f3abaa2ab2af8c08704ed57be0fa81fd014a4112ad0c7ad0f5618e414795a10136081a430c3a50d9a0c8415f892f10c221aca38d4712bdb076c1b5516b83460e248b555eb8d5a14cc2b49312a363)) (q (ReplayFast.packedGroup 6 0x4af21d8c3db2ded048e24c96970f3e126409181f50856146c24841238f4a44d2080c49902460404a7f83b10202048cb6584990f2a1e4ca9c8d250b3e07ac0f685570aaa45342618ea09a4b048c2b881008d6b07b42cf44a38f2e1e54b4c43b18202048c2c185810762128c3e7944f1909128e24c810129fe048a1d8c101024636342c1858109320ec435684a30b3a41e42b981ef2d2e321a251cd8d0d5a040409185830b021f2cb7243b18202048c24c879729fd040609184a31b1a16042be849902020ec435a8df11c120fcc2678d250d663262692c3f31b42124c31194b52c4e188c2c0857d18362f640a19181187e08ec6924e09893204046c68123076236842c0857d091e12443d281fd226a5bb4b774df19b1a048c1d88da102021264b7884991b1a048c1d88da102024bd42ad96eb025a5b2c2c0857d07b20fcc1fa874111522e24b7485810afa076491f883318b21e94a28952f2a850ec62518d8d1be20ec420791be9be3363409181010856128c24c8ded1be21004247849101b2037408083d702465b2ca2884c907ca00726f8ce3d09e6346a6f6c11f188700ec0a3443987e64b7c3d2848e8763363409181010856128c2c0857d09324bd422e83b11886136471884391975310e08084a30b0215f424c8e3d197e10e6200965101d6408c55b43b199d21364676410182465b2c6c685830b0215f424c8c830762310c21c8e091bda5bec8a6810103ea11742ab4ded9886382420085830afa5b2c25181230b02320c50e83b1087236342bf87412c0a130c2e286271be237b465f96d71c0137c60918d8d076213ac6f88e0d198537c62c1857d2d96128c09185811906287462184391b1a13ac3a09605098617143138e09080215fc7228e051be25b5e02283eb111a22642114e4582463634706c57d0b0615d47064e098b06128c1d88c430872363471e8cc71c1213ac722845d08b633c472680eb00425a52b02c55903ea147c20091bf9c7a13647184da3835e007221ccc430762160c2be8a1d0b02320c09184a32d96363424c8da31c7a106c26c83fb07f210e47184da3ad96310c22483b10b0615f450e85811906048c24c8da309860404750c4310b8904062c0857d0b06320c8a691750c3218740808b23191e2f44558853700ce32fa6d1d6cb0246310c20085830afa28742c08c830a3a10c42fc4439898a130c2a485c50872007401d96d72db1310e0918d8d188636866d084ef09d613646eb85491b9d36866e984e309ea38a42a48e389887160c2be8d8d1c1a16042be85831906048c6218a1d0762126420a841d0bf65b2c26197010b8933665e88623191d310e2c1857d1b1a5b2c09183b10932107420a85fb0b02320c50e87410aa215640fa85210db6323c356970519210ec66c696cb0946048cb7f85830afa28742c08c830af61ad420496fb0762147c28e96eb03ea07b40ff81630bf2156421c80488d6b310c71e43b18b0215f42c18c8302463634b6584a32dfe15ec24c931b082630e4b7d96e100fa01fc017802d16462f448df96d71d420ca4b6c823b0a92304cb8283b12c0a324435686b5191e1c5c6d18da1112a3362b70cd8d2d96048c2c1857d09465bfc24c84132df61604641931b1872130c50e970303ea057c8248b232e0e5b842ab84390b8a18646479709865a4f42b7dc5830afa287439c874119221864b7d57078b0215f42c18c832e06057c6c684a302465bfc24c8413263613142a4970519221ab435a8c8f0c32188c02a85830afa2c8c6c685811706050409b8ea11a0a342c684800321395c162ba8122ae073634b6584a302465bfc24c84130b0215f42c18c83143a148cb4185f9191e1ab46489701886215d43258462adff160c2be85811906100c20780331c7a13ac27984d91c8a346c7188575271632440af96832df71ab46475697885620ca454c1f709121562091c5830afe16042be8499024622a46498c892da2408e28f851d03fa1e9424a48a98afe160424c969711525bec64b48a9ad2e048c2518d8d0932408caad83f31151556eb3086db2ab55bf694e83b8ad2f1264ac153d18a6e4f42091c57f0b02126409196972dfa560c64b56fd8932048c2c0857f2d2e5bee6c696e30f9e1ab464a56e3833616042bf8c6d170e0e4cb7190c710e249c2b71c57f0b02160c64094a3164e07840ec8814ad2f126409184a31b1a160c2bf902307e65a5c35b8c8cad2f126409195838f9615dc2ce50238336160c2bf902303da07bc11185232d061e9424a8c6519162c845c081370a6e5b8a811d66120f21e543cb87cb0a465a5c4544c4389de3772091c4992d9636342be857f0b063224b68933f183e1604649931b18860f74a3a96f903fa048c8248167092a13441f29583082a408c0178bdf04763a82b7cd6a9226a1e9436f848f2def10b42e256ebadd6373c27d8d0eadd7138cb7556f5891e12443d296f383fa1492b78c48f09221e7c0fb8558addb1264b7656ef8d6e326ab76c57525b15bae2738d04add315d464d52d9891e12443cf92d8a5eb15442a9879f25e948fe0da923eadcf15d42a856e5a89e321a454c5830afe22a23a0c73d0e821712b71c33f27a15b8627d96df89f2375a9e8c78f03b207943c293d0adab035424a507f8f1e07640f2878520fd55fe196908d1885383635b8c9099970034abf45f98bf21b7c2e248a99916) (q (ReplayFast.packedGroup 6 0x100450e857f1912126434985c5043e5c0435e421f8b0215f42c18123190604043e9803307f2071c2008b830812022c591857f191228743a0857b03c21e1424c8715218a430c63381f1210618dc318970108c6119c648855b014e5a02045c5830afa2e0c0b5813701161c543118bd102860cd467e41c78b0215f42c1812319062e1c36d8b8302021a8c3c581e103b21e140e386932d0a43e46488e0d1645071e2c1857d024616046418b870db600cc1fc8b830fa628742bf8c8902021a8c3c5857b03c207643c285c5038e2c8c09b8143194a346c10f8c9121b618c43398d1c843f146c1c0838d18ae0a249fc41c78b0615f4091858119062e1c36d857f1912126487c84c5038e087c621841c843f00bc0a341c78066071c201857d0b06048c2c08c8300660fe43e98a1d0b8a15fc644810109325c0436241c78b0215f42c181231906057c5c18193032e088410f813d18ce071c5584b878b0215f42c1812319061f4c0808c5903ea3364361408b8b0615f4647858119061a8c3c781d903ca1e140458319170e30e499c908c99b31a4c654c68f0a4131662c1857d02461f4c2bf8c89143a1604641803307f21d040808c590aaa325e2ba86c098b3160c2be81230fa615fc6448a1d0b02320c01983f90e82040434985c5268204043e986930d7a15f42c181230afe15d46444b278aea4c020d9c1b31b4502660168098806715f409185830b02320c08080330d261a3c28e40338afa048c2c187d30b02320c0808499164e00cc0af96830d8500ce2c1857d0b02320c98d8c3917061a8c3c781d903ca1e145918033170e323c045c1370a6e544a019c57d0b061604641931b18722c8c5c38b830afe322436d968302c604dc8c98d0919fa1c5420d8d1b00664ea4a98888d011610cc44c84251a152e1e18c832d064a2e1c6478c67187b1b6c3e88720964f15f4091858317061f4c2c08c830932104c20a8b27187a057c04396830c4930f63e981230b0615fc2be8c89143a2e0c24c8413164e1d0420a805d0b02320c98d8c390c1604045918b87187a1b6c647853720fd30f62c1857d1646182c5c18581190615ec29181ed03fa07fc09b93d1191e1c54841953f19f92e1e196832919b12c9e2c1857d0b02320c98d8c390c1645d430c8b23191e04dcb8448a99b7636cc27b8d008fa7179408041238932048c2518b870fa62c9c09187970f260404351878b03c207643c285810afa126461e92f708561da441988a917121af464d81ef03fa4f2c3e88713032a31bc7048b28987b2e1c3e9812302021e2c0f081d90b0215f424c85e30bba1a8c97b876918b2326a5c3d44f0fa7048c64b87cb187a1bac59381010d7a04042eb85e30246325c3e98b87187a15fc2c08499094631b4654833d281a107266dc2250785325e24c8123187a2e1c2bf857d0b02324c18c87970f2a0fcc96f8cdb165e1a7cabf4b87824615fc2c0857d09322e1c2518c92970f30f42c081230afe2e1c3e98c6d192a040464b85dd1b0d325e09187cb187a1bac59386bd0201325608086a30f1e07643c286731be130f60918b870afe16042be8c930f9e32525c3c1230932128a593c1231d421f4c3e587cf1c7a040434a87950d461e2c2bf81d90f0a160424c8e45192e31b464a8b272d5a156c5c38d9b06320c9c91b8c3c970f15fc2c08393170d366e3ad925b2b592c9e2c0857f192a31b45938ca90a6e0404351878f03b21e146cd87029c8b048c08086930f2e1e5424c8e449d4338f4080869302461e5c3ca857f0b0215f424c8c931c8b0fcc66d4e3d82021a4c09187970f26126421588a89b23496c1dd48a9891e22a44194cdbade61252245c42b07e64b62091c1231c8a122a654c57f0b0231b419f8b2698b3156c21584671712029c6548381071a3164658c1b5247e133c8524ca9a5e243ea245c48b0dd60404360857f0afa16040918c93020212642ba857f0afa16046498739085653cc34992f48917048c08086a30f1615fc2bd81e103b21e142c0857d1d42324c5129459171204f424583812a36326c39c96b10d721aec3b98cb129e64f2c21b8ca5195132c639c96b10d721aec3b9814929e607e421b8ca9a13e1ec261fc39f085648fa0e3c1e10f0a0c640c781c701d632aa245cea10b02048c2be8b89027a38f459494590afe324c080857b226a32a468093cb187e4604245811d043e06248128ab7196203ac66d4c3f8afe15f42c08c93187e40cc6c882bf18b245360da90a58e8a0dea245c6dd2302057434a9441036a48fc852848b040d408e1a99022a26b0e541c78c9b18de1ae435d965f204708841e34e3d82463a84a2c857d0b0204045c485810afa38f463783ab026e05ac351878b03c207643c281432046383464d50238b0215f4512857f192615ec39c96b12d5e1ec461f870d063e33f271ec13702d616042be8a250afe324c3c5857b03c207643c28e3d19361ce4b5881430662329467e870d0f613a860918e458afe160424c859d289e5b8c2bb8c9683a30cc40e84e3d8d4638361ca851a9c130e4c28d4d258db644d2091cd25024607f4080857f0afa12647048a2b07e65be42f185d70825382609181ef093241e26f8c3bd1b2a1c02692cd25093210ac95c4d25824607f43d2848d0a45146e2b792e51029048e08084990246146c69286931b430fcc8114d258f4a0fcca7d451b8932) (ReplayFast.packedGroup 6 0x412c46c926d132d4ba61ed83dd0f261e5c3e787c9202a283c50b8a030436127406280f52096236487092e90ab65c3e2a88a08a02b0f641ed80df092d40364a7897300ce26aa7fbd00d1fee138c80a570d84ea4682b85c3d707b63b4625784649d971e5c22c85a28efb037c3be453f9d963b4429f8eccae13509c865812502915c1e1a383c4ac670d1c36e831303da42eaaa3c72b239e1ed435688c52a8d557635685372ab941fe8209306835706ac83f55d1aba258cab82cb3d1696382459d5703842215848b44227844e5982a63c331298d376e1ec83f91bb653ea319c6c50e3118c631886330f615c061ca95788ebf1adc29a875eadff0e2c90956fb8bba4ac252dc4a114b55be6328864f0b895bde3ca90b88ebf15a43af56f38f921c82b78c5490af15bbe09a817eaddb51640949088add7167c2ce96e983de1e5c15c56e58aea0522b71d2bd08755b860b194faadb31c843e486c4adaf1e943cb8720ad971ae435d85c4ad871284a664dbb8fa236ea95bcb1d07162c1a76ac31f17e53b2695b96c31d9213bc76a56c389e213cc7ec4c55872a3152b4dcb47169214e456356998a66149c5ed56978db61b9c1ae53db8912119a7e5c7cd27b53f1e7e384d91f955a2e30186db07f95a061389380acbf0e748c6565d87fa16e421d4d69823e00bc6b45651a47e15e2142c5bf050958161119078abcb00ac1f044c787b20fe40b18521098e1712ad1ca69064e2992abfcbc7064e2ec2aafc2a7296954fe865908caa5f3e7ca89cf9709de3db2a7fc15f29f71b6c29054d38e5e15eaa68c1a5259d51c610885610b2d516637394d09a7b34f4a3e54538a921a7a9ecd3d927310a161429020a7df17bc9f7544182ee4f3aa06c04327554f4615c9218897f01141ea87d90fae12fc9c94c8d991a461a9d5c25d27554e362f186c489a31a4c2a484d0a603031410783a30b065864a0a88772abe4c029a0c22302ba0d249c6533d8dba5a6a989c5290e0d4c0643a890510ee229c40387c504323f4432d80c50b9211e4079862b0152192482d932aa5eb15ac496482182a2208492052f1869e4dc241bc649106e43c2972c1a3071a0732811c7d120454b6eaf2908ca59f08442b096b5254a151295ec5b30b7e1b1295ccb712bba2d9a958c6930d894a062a49386a4b71dcc8e0524d823e4252923c39d079148c643b88a7093e196c062924d018a127c43b8875100e24140798fd1014e190c23452298b124a028f4d263034643444348499103a0414053935ca38b15a487051bf893e58ea0eac0d303a91b4e431856d0e5a068c931838d26f24ddc847935d0da21b4c41f436983460da20ebcf191e5e0d947a140f7805e5b0a078c0f103ae03da8c9c3a702a220928a3c4ed09d63afa89ac5950a0222cc46a4e358f7606942b38e34a18b031491850a5818a4714a24507f8b2e4a942a3507d870a47e40d1933ca03f1e1c1b54ea1894a5a2a722c49d24d920be39d882e9c7b0e74b5e4265906a0992706c5b10b761b12704c38b05ed37c611d80c30cba17cc92380f49b770d1c6d9c6dd0e41368e32e8d878f865a1c250940e84cf18541334d0182fe08549584cfd842a5a4266cc5d10b9a174c80f4ca58b7216cc3124c958b7a16dc3124c8da1124102645d31b296a5372643c6dd0625320604381968fb71f6c1214c59804e06fc0594b87842a086452441c3acba3a0c0e18e8c970b08bc5bfc08f0fad2c86967890c90b314149c9475f8f721d7a17bc321057e1cb435782f710b2218ca384b1f857e4da409e945310cd248e2b6821126251f4eb4390af2c3115ee2b292da8a37159499a92291245087e1cc912283cb07b485c41238db61472080c7810efe12e428a85450133231c45c408b842247a2019c0330202126404c81230ae2146c2f1859f0b3a07ac3e793a30115048e08080990bc600cc091878b0b0615fc0f081d90f0a160424c8c8103ca066c63286a30aee32345c0821f1c1241e4b308b210f2a1af434990f881331264019819b02460404351878b0b0615fc0f081d90f0a160404c8c8118ca07942ad857b191a087cb308c8b17020e4c704951b1b362c8409683190eb3057c8a3457b8aee00ca10fc223164238245c041e58b06048c2bf84990066066c63281010d461e2c0ec87852d5a16745908b810f9e1f2c6458c8d067e0e4c2bd83bc813312640198101043e16dc2ee85d703ca1f4c0f581ed04462c7c2ce808b0f2a1e4c2ab8759098a148c236841d07f6026258fc57100651f4e24c87d30065079624c803303ca1f4e2b8859e83cb040410f85d70932048c2c18033083a01740cd8b730b022dfc351878f03b207943c281eb04462b443e990892ab6568c5c2853720f91f4e2c080330246160c5bf84c50ae2040410f85d7093200cc209841d009e17742db859d0f26155c04c846c8eb31264019851b0336048c08086a30f16160c0f081d90f0a16046318c871c122c7a2bdcc950eb1087e24c80330a36066c09181010f16160c0f081d90f0a160410f857b18c62dfc64386a31c122c7cb3186c08af7040434786930d2200cc29081f529a5087e24c8033043e146e3e585730b39087e24c810100661af40e3c7cf29fd022e2aa87930b3900ce09181010b0616042be8c830fa6071c0458b2302be00cc290868f0db64aba019c5810afa160c0918c8302021f4c01983f9038e))))) (q (q (q (ReplayFast.packedGroup 6 0x15f493688d511be431c369838125e239e44b689f7034a464a369d35d28861b4a4f4d65f1c7a25b41a894f713f514fe80a8fbf24ca006c2e192d305be068ca6683890a7e15848f5453f87b60f7429f89ef0a1228bc91e87930aa114fe4ce965f1c7a27a44be831906a252c4516429ba5a6083493280a713f227ac29f8a3305364b9440b8863228b0afc9b4453f80360f6c1ee899d2cbe0e74a9d8a2b130604d41c4853e9f7f128424f8a1c931b499480a8999132626349698991228a267c24e8fbea28b43ac1148381073a268417b89a29f7f499400d85c325a60b7c4c88993133e45144d0835127ee38f44b089a3063e0afc14d8fbea28b3b444b0965f1c12268a768c32d2961263680a899900960f5c1ed8ed108c6029c25789990cb6263424c83d707b2267c3e19361100e242433e860b0c2a10644d093f722613b46053864308b24be48a2899e8097012c73d4ecb87b60f74984855103ee1e7c15c4e7b8b6e004411b4e7987b60f74984855103d61e4c1e44e718ac228ba49bc7bd0c2a24da4cec3db07ba4faa369c9f7033a4c2214cc65b24a9012e969901507ae0f6c14c926508d6194c51089a313fa27bc2c180c5093e08340d183a5053e012a284c2bf1346006c0088987027e04d4753404ba5e243ac4c38a3323261f0c02588df145252948068a3488431f341cc955322450a661eb83db07ba11ac232864309325c2c14d8421261215440f581f70f261e7c1e482990571108693287b725a610841068509145627e44f5838d2aee39ea284c59711aa23fc73d89f7072a484a210c99f1326267410d96fe8537499414d42a38546159c2b68a2a8547267c2af899c85374b4c14d899f132626442af8e09133a268498481eb26a90a6e2b3856d145627e44f593091c1207ac9aa8a3081df15bc2b4899e816b0f5c1ed894f0a121e5c3cf80b5132e03bc5078ed1129e14243cb879f016a265c0778a0f041a0f741ed85511412029c2108a170f6e159c36986431d960a8c14d922503d60df44f846d387b614243cf80b5132e253c3cb80ef141e0f5c907442187ae0f6c099c653241d03be1ee83db0aa228240d2820d202a280c24f87c30ac2165c46a90c701de029c09992c32696285a099c7c30ac2083480a8a03093e06942cb88d5218e0e549ae40ef87ae0f6c23591b308c902d64cb9015140614244a7849f018a156c3d28e711cf2283c87088d31142483446a90c7043619543e1946d12720f3405a8a170aea194c5048421034a1b4c05380ef254e07240228023026626ae3eb87eb00d91b4e99a955107024dda05ac94f0ab614243d28e71135639e450790e111aa23fc86388d30f86086c32a83d707b61d1c9398395016a282499286430da6119a939c46108ae4b3a73cc571141215dc50b872b132e069473c855b072a233c8e79539140d233e1eb83dd119e231440f891f0396588487d4ee587b20f7436686cb13c64d345034509929e14242578ee4a4d304f435b951a9dcb4054501849f07ae0f6c934846308ce15dc4cb8a170b86006c2db90250d8a3b92934ce790c86194c50b87b724e6029c230829b0546265c15c81f703de4c242d18a0924d2159c91289f0a4e7194c50b87b70c8639e41eb83db08ca156c2b88a09132e06943958395027a5462284c94f1ce226ac80a8a030cb6127c507821b0f86265c2849273142e49b446988d5218e23fc9678643072a02d49098a08a59f15b41eb83db07ba5c3c23352738f864054501849f07ae0f6c329846308ce156c2ba80a714120694a414509929e39c450789970f86086c4d590151406127c1eb83db23661b4c284846b0ab615d42cb8a0911aa04f486393c92aa20e0493989f08a130f6c1ee80a708ae14249f58a088a131f0c10d90151406196c24f80c50b060f641ee81a50ac251c48f5946d11a6236c1c0928724e627c41d2873311d21f9c9678509029657a2369ca0f132e086c80a8a03093e0f6c1ee8a170ada49b446a90c70da65c3e05392e513e248fc504839528851b4e80a8a03093e283c4cb8a1724da234c46a88ff218e196c10d91b30f860f5c1ed846b072a15e405ad0151406160c15383cd07b60f7491f89f10e5a068c36988152bd6278c4b980b5142946ce10d90151406127c1ed83dd0c86194c22a8a170ada0e548d992130e4a5c3a9bbc2a5050227c297dc3d907ba4ba60af851ea4a712bcac1520f895e118a806c6db2a7139c69749607095e39c273dc38d26ed39c64a78e71142e4054501865b093e031415383d707b2283c10d8e7b14124d8c2af88d92392511482592fa9cf7086c32d849f07ae0f6c73d8997266615b40539253239139ee1ee83db247e27c4396821b0f6e196c24f8583079a156c2cb91c9288a265c46988d50c8e183c999838d21a24de447f883f0d0643ea738ce712dce2822738d2e9129e096c80a8a0307ae0f64738900d241e283c20c860b0aba5112738d0151406127c06297111ce2283a73cc20d132d39c62bb83d707ba12bc7388e7909ba39ea974c94f04b64054501849f018a017489892e9142e5c44507920f8446483ab88d6e71412086c07a904b11b2157487056e787b60f7439c96e6a5d3017480a8a032e22283c974825b07ae0f6464a84af08254ba602e901514064ba4b8a50158cd24052b8ac05d2e2246ac507571393e21cac91f8a08ae23031424f821b01ea) (ReplayFast.packedGroup 6 0x6c040813f24ca0a6c40d82de85375a942e185b70d7e49941ec83dd053627f44b687b5027a14dc19c820b27a614fc9a689f48537170c00d926505ba270417b829b130d0bde0d1820b026a3b1c15f89ef0e5a1ed493442df9326268c70489908103170c00d926505ba034c00b85bd1292020412b948905761e5c86f829701064282040c0d3247a4bc40408797052e47c205ac653016908a62b9899c816b012c1eb83db09625802025c0b500960b7c17b85b7002208dc114894106320d441a789a112c21b343de82132ae5250611490151332127c2ad83cb133e1f0c4a08e3d134525061e5899f07ba250485c935507861e544d0838106423b44a9189610a5a43e44cd49418796267c110896102a20c7ca19480984b639ea399c21300ce03d2292c7bd0a490bde16f82f701691496062849f0cb6185440445098436472217bc5b71322004440d42df816a012c114855b202a0f641ee820d0e66499417b82df0a1227044f289e10b0603141c58135074a068c39681cb102e20743f389270296054c88989e713da1b6c29245098b6e004440d89ee85bf0bdc9328229202a006c2e182ff05be05ac4a0850913f92506106855b128227cc2c180c5072a0c7c50d81a513ee15c4aa589f89443188cb044a1b82a20e9c9139326928308342ad95b085ef4994114901505ee031451089f312f24fdc4a08e09143d0bde93282290ab60bdc4a0896713834b4c73d4941841a170c00d93f705ba25044a489ed13de27843da898d8e5a0e34934494984420d140ae96f70625250600d83db07ba06740d281a313ee27842ac834502ba422a17bd01511ca49941ed83dd074e0bdc0ce81a5034627dc4fe89f312da15649fb872513f60e543da86cd22264d3c48f48e587b20f742c0858312f24ba450c42f7a4ca083480a894111be27049fb88e50296055c50d898d27ee25241c682f71462391450f4a1b87b20f7428f89f491cb0e9c3f381e9102e217c4348a1b13fa0e544724a1ba28a28d419094ac93830e9c106898712da0e344e081e910d245124e0c5c30b6e17042de83d907ba052c0ab897b0a4a1b6c17b898492830e9c17f9265041a40542e180170b6e17042de83d907ba21ac412814b02ae250412b898d138225b44bd92630a4a09e44f4c7a5056d27069fb92fb13ea3824513498d930e4bec5144949a7ee055c0a590eb0702251c4fa82f7144d251e1ec83dd0a3d25064358949128e25048a2896c92830f641ee9259247a2504512494987b20f744c38a29128248f24a3c94712f225b424e94cc928f0f641ee923d09421e5429294cd13e925063ca8524927f12bc2334733816a1f341ce83c903da38f418c965f24ca012c2bb8229041a156c80a85c30b6e17042de83d907ba25040538575129215f4250893f131a25f44b6942d0e661f0c32d90e1074a251a4c6c13712b714d4a854949841a28744fc89830b0603141d281a31292255691392a6928302d43e6839d079207b471e83192cbe49940258577045208342ad901507ae0f641ed83dd0aea194c2338499127e160c062894113f2260c1d281a3026e2524975852b0a3e28924a4c3d907ba05440a989eb269a28924a0c01b002205044a4894112d925261d28583003600440a0820d0b8616dc2e085bd07b20f744a0897d285a1ccc3e1865b21c2251e4bd88d30a4a1b244714941826e14d475b493f87b20f744f98a1d143625e4a1681370a6a2864a8f934d13c908a64aa895721d60e041e5831924ca0e744a0894912b6068c11487b724d21adc1058b1f127e0d144a349559282084480a89510ab6196c3e1849b0b2e235446d90c712aa25643e8901512a2160c1ec83dd24ca4fdc4a4893f074a068c11488e90d922634b8383c9128e07b436a852512a526361c0932692ab1f0c2ad8941042240544a8849b0b2e236c32d858307b20f749328949074a08a447486cd0d96251c9a6895284530f6c1ee87250e5a1ccc4ad89550f9a0e74aa98558809702d4025822890374b4c11b42a3826e4f22114c229128e0a8c36e83470fa21c74b83839d1d9508a6151822910364fdc49f481b9286495c4ab815106524fdc3e1893f233e2502114c2a30fa240544a8935506a24fdc114820903d60f1449f8957261225041c087c3093625540d28561026a45a2151d01512a2196c2c189590f7a206c64a92d3128e27041d386cd11c6495c469895709362634a52893f25f60d3c91e895321de1f34296930912b60a8c2c8481b92b240544a8881b0c2a250c969894724ae58244c689569383170c00d83db07ba1c942a889550e661cac4a4895b05b610824c6c05d010e263240dc81b24ae255a40dc5c30b6e0f5c1ee881b20223fec27186c3203926369a2893e903715ac4a046d38f7a1f0c518429b9c12259a025c0b5202a012c0539265131a0a6c92b8fbf10361b4c73c8ecb1ce227049fb89e8938327041eb83dd2262261c0338e749d97170c2db86c49cf3170c00b85b70b7a1f3432995751c7a0e741e4879f0ef607bc15d8257068e1b0a738ce71146528be1ce877a93d332544e08a350c2a3eca369c2a30da5206e73c82971d951b4e10686d325ca27e499989f28da7083440d90c720962354936929b14390a6e92b829a8a7f27844b689fb2ade27f214dd2d3041a499405390151f7e0a6c29f89f313c2031436989fd133a27a42b089f68da7)) (q (ReplayFast.packedGroup 6 0xf641ee92fb201a4d344b3853713d918ce80685370a6a15dc51845f58f9e46aa2b9c20f034a072a29fc72b0f761d6a287d5390a3e1e54239c1ed21a90bde36e831082670f5c7b8813307b63e2a099c2f7026616dc00882370036021c87f42f788e60a7c29f82f70052143c1f08091110e1ff462c8eb68a7f04cc2e68e7b04ea3eb2239c13308e617442e691d7202d11ce7d7862b05ee024401485b700220f84821887d110e1f6444487fd084e4cac05780b30e56069410687b7046e04cc1ec83dd04d63dfc7d08d6f1e0211cc84e42f78b6e004411b83d705ee3dc2287c3dd1fbe139476742f7826609d41eb83d908260f747d08e9508ae0bda260c5810afe1302259c8050942499a254c7d10789119613682568267202409943cd8cba196c50f901513b50bde26e8faa82670f641eb841905ee188cb0384af0da61294258860b09320f342328017128a273409989d488cb0f6417b8f7f1cca01141eb8f710832188cb0384af0da61294258860b093212a4232895112ae564c32d821d24a912a650f8a310cb6477a232c3cd07b20bdc7bf8e65008a0f5c7b89607094a12bc20c860b095228742328327282912a610c80250fa65a2419f85d308eb435c0364465943a27544f59415048e0c6419f88ed205e260a1e6c3d905ee3dfc732804507ae3dc420c86232c0e12bc36984a50962182c24c865d0cfa240c48983cd1b46119450e8a3100960ccca0a43cd92b2523c1e685d30dfd11963058da31462170c1398e3d14663a043578fb0879b1b24365953912a50bde1ec83d70832182cb038499095e12c425289b7128626b43e1813285bf1e743c9871c82675a1c32d940e820317d4af140b58f3a1dda025c2df141e15f4099804b142e005c4e583a907ae0f6c05a8a03019a12c423a83cd132e0844329810108ce281c05392fb05ee25544b94101879a12a44698100879b012c50b96e714120b7c1e68a0e82030b7c507846512e614bc0a984750096285cb738a0902021652254c133016a11d400b89cb1406033416f8a0f0afa0ea423287e702a625ca23ac04b142e5b9c50481a5132d119609984b10106581a05ac3d907b602d217bc3d907ba4d3497d84a885bf04cc02591d9142d04ce0258a1707ae0f6c17b82df0266283a16fc04b142e0bdc4ce8a0905be029c00b89cb129e51341e6c561132d0bde16f80a7129e005c4e5855b05ee513450742df8096285c16f8a0f0aee0b7cb858a0e85ef012c2bb8a1685bf253c00b89cb05be156ca26804b142e0bdc2ba8a0885ef253c00b84a10436272c32e855b23920bdc870804b282217249be88d3219a17cc2f790e90c5a231449c83cd2122265c397890685bf012c50b899d2ce62824321855d05bd0bde4a784a104361f0c00b89cb0cba030c0258a1712720f342ad91c921c25044a3688d311b217242f690cd1142231482590e9241a03d4047862f00424244324857511ea265c50484bf29a5012e025899685bf005c4e5865d129e0a6e10d84a12391012e23a801713960ea41eb83db0096285477287b505ee0b7c507853f071a15cc471891f053608344a784b30172580423286430ab61d7214dc53f009628543da847505ee005c4e583a91dca0b7c5078573125621949b482bd125e068c14d83db07ba20940a5850f140e054c0ab897313c618cc50485710aa21e7491b83170692460a319c01713960ea40258a151dca1ed423a82f705be283c2b9892f0a7e068c14d88250c66143c1b187470ace5522319c2df141e143c503853f071a012c50a944f1412159caa345738afe160c504944f140514fe29f820b12e615cc97d8a068ae7012c50a87b505ee005c4e583a91dca0f741ed89f1247e5514504453f88ea0f741ed89f1247e28240d2804b142a1ed4772801713960ea417b857f125e0a6c412850f2a8a281a287c14b128d12a64f1815112e511d61ed83dd0e5a5c4a16fc2f7009628543da8ee5002e272c1d483db07ba15f4108856d05be165446988db11d24de4b8942f7802e19744e542df8a5a14e450392fb12e50a6e00b89cb07b20f6c06180cd129e280c05ac4a92b49012e0258a0f04221ee41ed83dd016a48fc4f880d38346263205ac04b141e2824040900d140d02062b682110f72149c8e792a50b29012e8068a07010228240259099129d02063e78571261207ac2d0404b8ace1cac0d2857f041a005c4e580c30cba1edc1d483d907b60f748e784b92a8a232c46388cf1046211c452838d0a1e43a4a2489212009005e02580b5002e265c1ee83db010248fc50481a5142e1cac0698a0f03ab1ee41ca821124d1020604080d383aa012a040c04b016a005c4f88a17132e40545018a0f0936533200bd015003600441ec83dd044a4994040813f002e43ac1e483c30fa20c640698999134225844d1899f09360b7c3578217269a393c4cd40d3844a0f243cb91f104f2170c2db87d10d7e43ac932829b01a628cc51894cf13050a6e1ca838913f9034e93280d313fa27ecabc896c81a7089406991e9053628d200bc22501a6170c00b85b70b7a0bdc3e893552176095ca4482bb052e1e9485091a3082218ca17bc0110036020409f85c324ca0b7480a83d707b20bdc50f89a113f626141d281a3041604d44e089ed057e0c7c0a88ec31d82160c2e185b70d7e0f6c1ee96a51dd63b8c26b847525d50bde2db83810022) (q (ReplayFast.packedGroup 6 0x32e2501c0331c3d27f60198e1a93f700cc69649f9806636624fbc0331b4927d60198ce693e700cc71149f1806637f24f7c0331c2527b60198de893d700cc70b49e7802246124f2c7bf1615278e108916893c3082caa049db8ace54724eac321295d273e18c9652939b0cfc68c4815841620524e5c6e120f527061ca9556936f082c95949af874e4cb24d6c3832bb9268e107956c9343470ca65436d8ace4c9a13dc36b04f60db24cfc64511c12676998859693370d44254427b84f60c0a4ccc221223d265e30a867c93271e5c94a499182be5a0a4c6c2b5130f1e5c0f790b8930b3cd41b28f20930714cca80497d8ada4792485c33d0c2a242a114c219045125ee32d849b2c2505fe09a806702fd0ed68638871076925e62b3853e83cb0c44187879503c925ce80f8306928b0c744a2496d842e14d42cc496794e629b42968a7092c3196c48549599d6e451c75c49578db218224aac7bb280e0eda4a9c4ef09b23fca4a8c4eb09d213547fa494f8aca15bc2b58c9e928f070c8be494590b6561a4a0c211041e0834554493982e205d47324933a8b60ed2485c7c5282504ce10a91d128b900460088132920f0d4471e43dd8f8e0f722dec6d50b7923b62b5955091cb188c13b48cf8746069472548cd8dba0c522cac7b90b29232e3e8839707892296359833326910f1e11083450f9a0e641e34867804a11d240dc4b90a2b14540ed91b690131b3419387028ebb3f5c2718fe08c670cfc2e1c2152c31170646a90c72aa116f625c95088b6f41bc9e645a18f9a48f21eece492b950f6610b949c879b4674b2a41d18f9a52520a0c39106662332077c21b2359012e1c6916e803706a48db4017ab922352008c01700224bec80688ec802f0f641ee80110a3e07b400b95390f2a16844724011802e050402591390b6e00440778a32802316dc00b8141009644e44cf801b002226745158565079903be00b8141009644e400d801101de0f32025c04b0282006c008814703a116de293804a8a1f526c88f4473863a55aa1edd51710cd0f5e3e692468097266c0a080170b8616dc1ed83dd07ae289492b82230b42012cb3b87b30f261f2c1078a270aa228a435e8a23072615bc35696352a390f5e4cd801b002215ac1e6c147002e0f5c1ee8ee91db6136c7f942298cb646fa0e8c527002e170c2db83d707ba14a44998a31227e1af20a0c1d1133617042de85b70b8625ec00b801b07ae00441ee8141026e3ba476d84d51dad074600b81d11272089e3e795d283a314ac2948984802f089c1e680170452074422b83d707b2241a0e8c0a707ae0f641ed8473136e07444ab899f041a115c9fb8413082a012c305805d2d3a287480a849113aa460c05e933d01da27ac85987fe83a311cc4db86330106581cb0491170932182c4f593f700961f14191867d121621e4b0c820f133d005e11381d11272005a114c1d10a4e005a113c229079a115cb318227103508a60e88017079a029c2ad8229134215c4adc8577145a012c51a81a5041e473c1c992e284530744294801683a340341ec83cd07ae115c209841504ea325200bc229144a074400b89cf079a029c2ad850f289a254a287c229144a0f341eb83d908ae1054041850e8453074402595b9079907460e88a29045215dc51242298452143a0e8c99b0b8216f42db85c3045225ec10a83cd014e156c3dd81d0845308a45128809045228941e6855b0eba22944f38941071e266a452c7c90dd646041a686dd057a1c744cd8773119d1d7651280a70ab628a4452899a84530f343ae83cd014e156c51387c10666232c114899b2bae288a465ca27079a029c2ad8a2913360e4435783330f820f6c1ee820f253e366c0ce81a50e4a156451148a58726232c4528a1901064ccc4a949439f8e13bc26b8fce8ebb115cb3143cd879a1d74293880925f623b629a8946901314cc513475d879a40343ae850f8b1a170c2db85c10b7a24e429a897a88e7021c51043cd901211cc4a189450a1e289c1e689a08a1f170c2db85c10b7a0f641ee85370a1e25ea404c809144a239680692fb146214dc4c148098a5228c449c875d803616dc0088237028e1b4e1aa8c808cef1f1433e46338cb6197450e901513a911ce4a18529128a23b21e6c3d92a721e941ed83dd0a3e07f424b81f50f3a15643ae83a70d924bec806855b0c6611cc33b86d3101228c45168a1f146a0f342be872b093623a446d94709013082c1ec83db092e0e9c29c832d14562874519857f034a196c39594a711c60334437880913a919de1eb83d907b6260c4c2897d12f223944c387bf04221cac4a7841308ce182c321849b0cb619da4a7c49928e24d3c46946338aee4bec80686331306251e2998984928b4264257881a92870f5c2de83d907b612bc2339663082a104c04391649283232c50c88a50106021c4a989af093a0c8c8f148a5914a581a49cc5270a56260a483c413082a021c64a48ed8a562612467c55b0b8616dc2e085bd144e289429a897b2046012c1c785c10b7a16dc2e1853512f6408c02587c71196286446788ed1446069424d970291db08441ed83dd247e27d4aa196e71451233e1eb83dd09b613c47e948cb87b20f6c91c89532b4a229624c91e490474eb4b38481b87ae0f6420a84130c4644c2239d5390f2a0f641ee84730a3d202600b94d92b5a0e1491689fc8ebb) (ReplayFast.packedGroup 6 0x64410282010b0a16240f981fb05820ba41738799097633fc8d0868523ae36a40cc862316551e6669087af1c1d12ee3428715070208043cc81f325325a0413984ba85832dfc17582c11b824ff46db84db1b7112ee0c9943485832dfc1758191040a08040f981fb058236bc9fe8da709b636a2160cb7f05d60b04b408d8e85832dfc3d387ab16fe34c46c082c11ab213c46ba42c1853a02b46bd93fd097608c422d82911ada335c6c48d3b07aa17241608cae8f570bac6c747a785d604b415e87ab040a475c2ed8273052208dc15c800b1b1e08040f98193015a35ec10087a70ee61c5435f835d0b7648525bfccf9032240546a747afa53236ba1b7d69917c906460c893fd1992176c8eb87af0f561e841028799195e35b41ea8cf51a961a546818cf905da008c0888ccf1aa6335c6ba836f1ce209b46f5436f863208043d383151a4e0b64116804327560dbc3f58b7f1a75340e2ed803925063f3a67ac191015a35ec17092491aa528f651e831b1481333e0c88cc90bb60c643d0820103f61e9c01b829d052608dc681837d04da0b8c18a939d1b2506460c88d8f05ca54ac6a5419186321e9c1008cf504720c5466491d70f3207cc0c88d291a6e333c6e4825d15be0c6c85c8ae29a6f34a487685890b0e0bc41728d0719f6134c688c4e31a2134a60f982011992475c18c81910f4e33d411c83150f3242e4311903899eb332469b82f105ca0bbc67a8dd12a5634a267ac5db0f56081467a8d0304da17f46f5c291046e0ae400582549a6f33242ed87ab040a34dc6e8826d0bfa348411b82ed001637049608254999336043428cc906321e9c1008239062a383c3cc81f3032a1c84a0e4de78e46095a6e4cdaf1b9234826e8c5db04da16926e4c171199d11962fe84649a2b17ec1fe4ceb863e30d2621c02f027d289e282909c8b1703ac59044cd8c3a1712056c4cd1c2202b427084d5144e33ac200840f040207cc2c3858b1a2a37bc62181430032066420587151c324abc23885bf0876380a675c0ad09c21a12513cdc9015b13349fe80ad1ba213a47154635944e51f2056c4cd27fa379c31a840b08a602b46754635899a4ff46f387991a2238ac0a185850f4e162c70a8635081e020c0c68d810e4250946d34635899a4ff47088de70c6a344401d81471c2a00640a18e33040207cc0cc8df31bd610043398d809be74ff470a85870b160f9c238841b1bfe1c5421d85bf255d379e71284cc8c6b194c6fd44cd9bf6156c3d087990b12161c2c587751be618d42238019099a389c71b84dd1bcd389e26f90169bf716142c3894f1bf615742b18b969bf7161c2c2894f172615a45c74df39c4e37cc6fd8e11a04215947214df39c22137c6f94e438b0a161c2c58b810ad632226fdc4711bf6137c26a8e429be737fca008df29bf737ec2758df3280238aa6fdce3721b237ea810c5850b0e162c5c1855d1701389e82290212802389c6f9c4f91be5389e6908e2709ee40ba822c4df09ba389c817c4511bcd408671b8e1509ea11446e8501f808226aa80ec0770039405e27a8dd0a02b4a6470750118e2a1b02806c569157d0f660a983d8998b010c0228cc4a00b2f9c3578be49ff714cc8ab4925869a1b7499e87210bfa486412a90b7032d1d6e2b7875a9037249c43689251176206a7fac6d52a113fce299853515f53f867f085330a6a2baa7f0cae90a6e2f927efd4b526353f4e29b8535191d3f3e99c811d20664cf40a245b7a726098c2db4fc7a14648fa3a5c875120a1edc32e84a12d6e4dec3a5867c9f7f0674392837e8b5f1ce4a5d42c98fea4e6a160c0430042023c31682c927ae0b04161916c859320c441687e3059216ba775c7dd27ae3b2e17f8eca86db06941b64ee9843603ca772c7c30cf93b8e0a4843a8fef36c482d93a68e97191c32e821b01861f0c2be83a910ee21bc46d8807219a5a1c2cb80f501e643a4157874b0042098404785ef11c61bc43fb4edb8ae2495a298c5310d960ce4a544ecb8c2e4e540364ec782a2054c4484ec38bae1b1273dc05728cd39e630f86190b8939d63e191fa9ce308e489485fd1a61392e06e801c9c93086caf54e45864e56b271ac7730d2653848914e238942086c8d74e1f893e53021b9c373073d386e3d287970e35224644881009c2f17f42eb871121065a7c31e85c4912700949c9804511261f643f988eb00da14dc9c74ddf8046377a709c5ff2cf937d641594630fae0a9c6fa401180225b2a6fec0112df137a6008930a850b004414240f7802203da3a0c0110e8117e600885f8836700440d94dcb80225a3a6dec01126d5369600896b09b370044ae14d99802257ba6b7c0112525359e00894509a5b00448af4d1980224b82068c01101a13436008937499cf004488540498022012265cc0112315327e0089020992b004486d4b878022427a58fc011217d2c2e0089046946b00448224a338022412200ec0110039171600885c49463088cb364a2d8a6a52424b9c87310de216c431897294571adc2b4875a93c314d44f04979872625e2476c21111d9254e27589528cef197433b4a29872638d2513c25d1b791f4e10e87d2944b0554b4949cd8f822732511c7c72b9528863e89706943f1ce4a934a1d843a2e1a50cc2192c31285e13596b280e306bc0384a158dae5a12019c0331a19283e0198d66941300cc6e54a078066)))) (q (q (ReplayFast.packedGroup 6 0x443239ec49f23c101c639e807080ff01fc03c801c9ce308e4738529f83fa4f424f2c53913c94a6e2c092fc904708344114a1b8416286a6edcddb2d054a5624f93008fb708b43ed4b21804a2c82467c57f119d49a6196955c90430e5493445ad874e208225fc5ad097d069e11781a6a52714a4b4851cb8f7a472a28dc3890a3540fe1c6903ea2570e349774f259efe3c947cb8f8b22563c0293ec341155549e600e82d5835a0b52939cb2b1e9d498e9e08466a33b1a548ce522d83464c9a914d229072248b292bd24916320cd45e3524986620cbc574524596160c4a0c3c1872489491e82d839e830f061c19d834118f549165e38be5067e2ba2916c39516f148a65cb838f18f9489e8928558a44b0a44ac650df96662c3486f8b3499d733ac198831b16050b5616a837ca42b04941035213800a0974656520f9dee097c7b34b6d96da0e3c1c48c5096db2de41c18b6ca3f72ec45f38be51c122eea8f8c351073d2d8e5cb8b631c122db28f5cc2717e230947048bfea3d31abc38051e3aa0e0d6262acbe7072a2d1a16ac28905aa0dea4d6c9ad18a9477eac88c70a3b328cc29051d1852643cc8e051bf8d964c4a8d9cb712c05005e3dc80170b2d46be36d96f28dc71b8c3d551ad889a15528cec69302553fee3df86b32a9a3fea8caccf9255d462e3cf8778a30b43346d551838f820eda373c3af0dcd45f69b784cf20b53f7e11c82531ce300147384f0b9fbe5162737cf0b04c239ba8b8cf1b1ebe3bdc7ad912b1eb9364e1fc83fb1c2507e60fc8d92a2df07d40528b0aa2d3133c871469986fa06b434c8378a2cf15ac2b48b4a99fb2fa45768bcb17ba0cfc67e5165822e0b328afc335065e0cdc58d514b899205228a2cf191e963bd47a4912b1e8d1dde0088776972715745c9405780ae057c1fe51318b62465286cd0d91f5544ae317809508e24f748955129946a00743d78194830f591c58c409f830e1ebc01d820700b6027c00e511795c60ccc57551119ed60bac755510bad52096286fce091605436e2e685c91eed4366b128e66a1af084c52e50d59c2a0c4a85fce15246d42ee0fe81ef0329386670c846ca167385418b4ed5863e3112577caef06723b52577caef15f51a76a3c84c70d391d0e3a1873f1cf142be5dd872d17cd1c1e3de8706a15704ec09e8ac89c6f0dfc39f8e36a1430c84565509f96f60c845b0508b834a313a843c7a50f2e1c72841c73f06fd41be3ce906ea0f736f438c50778ada5732577c32115dd41be3208e14a0b71d14a5b5059885e20ca827d187209354fc844504799f23a0269fc7d11a7d411600c80e09e1b33e436185b10dd10dbe786836ea05f38543d5502180a2095a80bc7c919e94056738825699d733ac58c46e3a4521b8c2e24daf9b5e31ea342c6850a6a14ac637475f842e1d7a724c21b1c921e1c9fa500d8aba40327bec217148139ee2e586f70b6d390e917837f1c6f1d0c2e24e33a45e0dfc3a284ca9c57050c1108cd69c4f1f242d74e258a9218fa70cd6f108cd385e5cc85691729385637286e10b89384e3a08e118366155a31dc63b0f55383e38687130f55380e09589e69bff0f0c1e281ef24f137ee3e487769be71e743c9871a9bdf047434c42d585aa17126f5cdbd1929372667c85c4820b08940824513823a0072288c8d711a622ec46285110a261e1c0ed85449b83178c9584db9827604f451b4db7a2224f0a6d7c321186936a60d985549b4f029400e4d9d8e8215426c9c7a30aad06163d4879b0e3902861e883d51ef90276050809d0309363e9e18b850fe91a6634c82da9b1318ec21d48378c5a20da0d8c1b11b0306b400e4d7b83de49126bad4a5215e42aa492c34d0dba1f24b79871d0c32187c3118011192a198c4924d6d8a6a459a6b0c56f2225356624d8a488b1700942c54d53a89601ba6a7c5cb209d058e29090f902c605126a5d4b5275e0d2c8464d3f8dba541269dc61506821c1269bc72d071a248a698c20f0662074a694c6db0e411b9e3738169297a5bb400e80d10362081a056c0ad1cf5349e05692b49a4302b470b4d11815a384a683c0ad2d4d340e05694988c6302b43184cff815a518267dc0ad2d4533e6056969e99eb02b4b574cd7815a51da0c2c0ad0309333e05694728d3302b434c4cc9815a4d1a024c0ad00913316056927c995f02b48434717815a1c5a64ac0ad19292dfe05690828f6302b483b47af815a41623d5c0ad0f61081e05682068f4f04dc3d0c5372b651e6610783852dfa45c21dac20f071e0ed44d146859632149c58a46258c4a14d4b20462595ca149c57445898f9e5b3a2c3c5ab084d16162508bd089a70694b8144bb882a17ec31242c18b6a1892102c43f082d08062dd86c2832309cc87640ad8322405467c80ad1b1e13cc6ba41fb9a7e289a0f9c695238102b60f980ad249235ea0f9c1f3040207ec9fe94231b3907ee0f98d4b0f4207ec160837d040202b46bd820508ba116c1524205832240548a581910d2a179410242c19aa6080414982c11b1e335c0c89681195e34c46c08685285633146b0809107a6009c1168d6d02221f5c3fa8c58858308046c781910d2a5a82102d42705b2003c11b834b267108062c385890322405416084d30402081434242c183e6364c1798cfa84030804102c2f309ce36da100c19104e640548768d111a0d06460c88d4e83e7) (ReplayFast.packedGroup 6 0x1712522c4a10a4e14d452254af953e0e1452f54ada97e3032a54c7410ab111d6012804308e9529e2b78b469d1b2ab42b68a569883310418d8c709b5f36bc18d8333188928d67468f5f01d6397202dca3500b551de70a921a997b15ac65e544388da51dc2334ab99572510a070c01501c20482a4ece8301d63acaa4dd5bb2bce295aa4cca69149e0e4c53a516f83fa45baa4ad499292a2c62a4cc339066231eaa4ac333166552461068a48a913086c1088a3699b7243c37f4bb399b62ecaa41c56719392c0618d8b00a4fb164c8268ee926c2030c5d04fc985ee12b24a1c9431f9133ee67d84ca95732ae419d927c9573290419e8a4a956f2ae455b8529158151fead5853326c951e614485c49c3300dc8d244ad895a3862a3bc42b0af132165f28333178d127624e85330a4e321255cc5330a4e2ae29b2d5f926c94406a008b7e92734404a128938a8e712bc20e54718076335aa33c56b2471518e01d8d9aa8c308846cd545f83e207fc0cc51b583de46d2a2ed5a314e551461fd805aa8971eac667866a84bb399412e8f0092733d3c49c8eb6a207440c7a55443947229cc19f8a68a86b410420c54338e46181c883542d83da447aa15ce1506212cb62938b2c9ef33de475682eb1e6550960bb81751ca5508e0b28688a83b39e431c863d16fd015698d8054a827019c1098524a81f364c8994eb58bde34f25d9cbb315d60c8456f4bb386722eca70cce191d69501e30f940680ab410402a9682a80f1c443858c9519f23b0aa00c6910ec23b0a302d0892082147428f860500a94ff632e9254a7eb0b6c85196e0a7bb4dbc851914c99b70cd419b8cda98c30e241ca8c60a7a7359c2474d8197ca1284539428d86f20dec1468d809727253c2b48b92a6cb4d94629838d18fd4f4640391269123141444853c9abb23f3255acab51586127c6484ab58936128455a53c3993614ac59a53b1a76214a42958b1aa76331c429b8b14a75b14dc57253ab8a6a2c4a9d3cb890a562b5a9bbc5b122590a6624d8298a6eb197432d8b52a6d7196ca364ecd89e2135c7665365abf22dea9aecb150a5a2c6a2a1c1a50a854d568a6857887630fd41d8534f8926461a03dc07b1ea5168e22e85a2a69706cc2ac534989423562721c71f0db6048cb798dc0835b06b472153478e821552996c6731d79457e7cb906fa2be3eb2039d0ed00e502263d2906e80e7022405c8072811301cc016808925fe4e04b13530b85260ad2977c2e71e5d485616e956119fd04860909214a3471ea43cd8720a1cf1f3c3e586c09b671f3c6d94e259c4a2ba275acadf06362b8a712cac715c253345764e19866a531a6ffc63f054935163b186c498873ab426e8eb480e701cc258912f2702310a66dc31d16092ece19a831f1765310e039840d2c4d2bfe7548f5705d63cba3c1d3a51d611c56b4096268e1f53d498544ad866a0cbc18e8afe844b13c426b8eb483a30a446ff41058d823ec206ac71501c503463e4871a80e743b4039407b8ce63d52039c0d500e6310c9774073a3ae338c97780d5020a01cca4a87952346336c0e8955528fe066c03d8413296a0c548f680d1072e16c42da8e1905b237340b1812a81c70b0495740d5a5de01ec039870f25de038c06a95550f0612b403982248a9300c438740e3a5de01cc03d870f01c51346268854900325b8a387d1a523da179438f40e3a5de01cc88b8f4f1e8a3a2c0148ce31eaa437444387fd1e8a3a2c01480e327863c6471284d71e991b9e7a78f450a9b13c47544225a22e49ca094d07b019f4cc4362407382524bbc8d186e70fa208941e481050756033c039932d21da5554a3f945f0a9a1c3c30f86190c76439c21d87410e2d1536209968b0e3218ec21d93311a8a11b42a6854929f54cc6ab08cf88c7718dc31d46e7a3ae1b9a621c0d502091b9e9a3932d0dce04a4244810525dd1b9e094934706ba013c20192ef00f6468c11294b50dce4ec42d891ec8253475cb4092ef06c204a4a8396d508064cc2094d6810252310c9a384032c4d04a61ab836125de55549a493470806461c9d89365025204748715349ad0653ec201811f2c4d0b4e16983169b133624a358cf4a5834b0401580291d051536209965d1b9a1534688515f8ce63eba4c3c491130e123a88bd15f222e0cc419c8bc8a68f43b420953458ec64b8a998c1432c4d4cb69778ce321da58026accd5914854c96248848f267e07bc0fe95a0a5df00c48d290ed25dd4c4e31e86391c1d4c2e09a89daa6132dcc93f8b50a4bf1e2492f502f875e40ba83fd07f267d4c067dd92fd85e23aea97dd0d1176d48663729218a4c7498c15252f99eaa3d2c3398f52a5df5b2404452e38f3a1e4c38c4e2588ce389423642c18b760b02807c4dd201d4b867ab8ea909f63d12967d67f259e3dc427a8faaa59f13bc2758f72a28f451c4ac84f31f6d387e250849f18ad273e4e796111ea61bd47ab4585a986387c2c252c39ace1252960ce8f004e3ab295ac6151ea53c2e844869f1e1544468888f30a5671e9418b52b1a96a181c4d052a79f763aec1758f3ca54b3d8c7d882f31d6d417e426905f274d24961d789248f4f082c3d343d98a5e0f62949c56f2a49229629488a49037158c40d4a2b8f7228aa516c2171459233e10788cea4d31ed49345213842a4a4a404c7c110110a162d98284a3c3484c6a6510d8422)) (q (ReplayFast.packedGroup 6 0x54eea9f953b2a8343b4094553faa760d442ef553ba95e1c7ca9cc623234d54b668a8414929f253c5c95529968e14d45635527889652a42bc55258a6614a45c4552396ea0e246264b71ab5614d45b852ad8c461c7a719c4cf1c65484e19f921281bb0374956514b835e452a694c7cf1a513f2e1cc8fcaaa3f0214ad34df5845a37d213dc78704f512ce3e184b2813f063404f52278e82489a786c7951e191a762da869ca43f083490f51d1853a4742a61c03519ad4a6e1d3929aa41f483c7a14ffb8a663fea3bbc7c90eed38ae1d58e2a9c67049c7194b939726530aa44c6570cb223829e0cbe10ac22f9282cd48902862562699cd3304ed17562ea84cc994319a49e09058972332845ca8b990abe2e42a5ec27304e21072a44c14308b604a4a5753c187ee4f02a41c3c52dd20f0a519c1f503fa28ca7fcd4bd09423fe4a5e4a5b8ad6157452d5105811e4e6c882827c9943520c2b685611941254e7a28e8b1e32396c7ab89531e9526668b783128dc30d3c4cc42db842e5222092c2db05b2049488a41658b761b840b254b799ce0ae24c2c9851ebd407603e901ca29f1e54a5b4c418a4e3102027c413083a013c8a752b9a5722efc1c48b4aaa3b101424b44bb8976107234dc2810d3552fe10d9528a95f52fca57551b85b60b5416c5501867a0cac54554d98072335aa69cf431eae0ba479754bfa97e3afc1768f6aa97f0bbc1788eaaa95f3d0c7ab82f31d514eb69d68bdb0a562baa9d6c529275951fea73851ca85f57ccaea8aa1070a2982332c3f50cca123a2efc5df12b2116c094514784c23a7a4acd14712b23ec427c8faaa80741043be94d29fab124ca5a8fd4a01b359c4194e9184fa21340478e909a330ffc98d45dfa8060a7c094803b1bda387432786530252117c228803b08b6177c14a827102860d54b5694e12a362adc51a81472a0251fa124c2491a312af68068abca7c31b7c0b1489191223e529dcd4af1555452600793b90b764f82841cc9f056a07dc841426f84de45229e0c0d9092906ce0d994a8a4f30a0c4f35059803a036482c4129825249e49a7c08719c54c966f496ed269d49e6094922f84e201ca103c39f075a081a1b9c1ef20f10216042808300e5081e10383730f5541ee5328a671c1229d2808cc9f245e279a094c6530252404477981288bf317e498b4993856a264c15b4fc79f8e0b627f2d3c126493f0ea6c8aa89de74a64b1340a3a782028c93c4ecf8016469202dc05b0039376eb828b4882530a7c09441458f124722094c14502524bc48119403297e589a333c499083904a60a28ecf06a210743e883c903da193c32883ab083241ec0948ddb052a199a767c143285e194c360964898c33b3c7f28ef305ce3f0a4f3c9e705692dbe6308b9907162dbaa41d48319453f065f48be50ada2d2255ecac30ac62af270bce170ad615bc6514ecf9d9e0bcc1758fc09d9f3b141748ece95832b045618a8f1c122a72a8dd6791ec554663df8702a08b42dc66b9045028d4d3e86982ba85a739747b38ef704c20b4a966d2cd28f9105e9a78416aa2f59a4270966aaa17001c5904145852a05124d0c60700b22682a82c0352a765084a80c11b06ed268695889a12a5942ce99886c2a01f0e0c59e4fd58922123c06e962e8ccf4ac43334eb595f2019c5d349e980724eeca7d4667993e16ec4d042d39ece39747ac8eb51ded0516169829f0ca6051470586c10dae1a443898667201d051614f86532a0a3f5401c8145023e107422a89508ccf533c6a845e19a3e42cc1ad42d39faa194c33385e105a6383470596fb0d2a27a411982691c070ad40fb81fd1c0527a61ab82372112002c88342d3853e199c2f082d325c6541c15c81f706fa5402169c36106b608cc13489e905a5199e2f0803927760adc15a94fb0f4a199c0fe80db2df6148488355098e460962a7bc4d51edd120e20e848308313f563298fd5053e53dc1aa86c12a0b3b244d6869b21c553de2f082370016589ca7b86c0aa0326b4764500fa01e10727eac653053e00e4a0183550d82051c08d811d06ee26b420e84551fa953ee15b8c9f056a1e943cf89e7023a57eaa7bce0d2df653fc88354e182c61ea47fe431799960514585811d062d0b4e64f82b503fa0b4c4f3500fa01e1062a67c3ab075a26b295cc395299d4ade1f3944896e34adc1c18391162126b695c8b711359536624d84a11545534ea5a82512c8a014424b54cf87162cf2344c2510d121c8aa65c49f18cd35666ac849f1645404e32e88e892a7174c4a94e4b956a1abc55940d981b2392a807c6312c7a1eaa7fcc49b14b13fc632e865b17413fae03882d69fb35164a609088946702945194fd7870e25526d3c3f7090611f46d34fd59faa3f5a4a9c08f0b15121624f8c6a82430b5c68382d902421214ab0495192a2254a3aec75d1fd525464a88fd909ea3fc27ecc951201e3fe27eacfd509d213ac7ec4fd59fca13d47ea4ffd82be1484371c7950dc53fde8448b2a8d374fe434f869a92a73fdc4a98ffd09ae404a7ebcfe31fd613bc7eb469b86f20ddc34d94e0a98f185433c50b58c2a42d2a61cb970ac62e3a371c79d0f4a1b8a81ed03d05b605640c954c18d3e4fe48654cfb8436499a265c4cb2ac233eaa5fc6530d8152f652e849f170552de3ce87a50f521b8a7f8c4df1fe104a63298651094a193c09454b19a22) (q (ReplayFast.packedGroup 6 0x2ea48e18bd2809b468414980b71b6a285c0268dd121da470c07b8c8d0826115c4a84db5816e00d46da80770a2536d605b829d26e246848ae807701ee43b42a48943a076250a669c35b06c209a418b4751811248da398c277083a106430391cc8b474a1c8c58c94840f021c31188e5275e334a101d4ff24e9041e053810719ba1cc414e8d8b1a920ba46a84107840e168c10181f108a6041a2d1c5a30e6211246c583df0f461eb4101879b2962114c22e93b51aca20cc6bb87511569081eab9873103fe1e8c3d682030f3607c43d483ab08a641e48a08083089220cca5894cf040e36fc7258db4a28355cc8a083af07560d6aab9d14129c70d540a151418e6206148a085a38f3607c422985a2a283450404381ff0f5235c459584030a454506002823904ee07fc3cd81f10f52114c6b89079033245045954731a3421cc413991d703fe07c40cc8623075e0eaca7147318e625a0414e83af206635446a692d185c23522398c0050472468413b825b05420a4c1d79033045a0eac01a8d7f1a9234e46c287310bde1724316816b27160d6c6b586eb07aa1a349df4731a342096c15080051afe32b46c280430b9219cc6b2845310ce3552165c73105964b42ab7c3ad03d607dca6c424f849e51daab6c691271955ae2e4911a92ab255427b84f11f55255675b84e91d71177e2ef8954aac34e040cb555d8912104aaa0c4452a81555e14380491b3555561788ebca82f06c41bd52978362445220bc457082d247694b891c8cff054c1058565191604dc33f46e38dc614728b7d16f01120c52908c4550549034636e80d09d9f09b4767921080d3505c034555381d6424ca0b806aaaa3547c094554d84e646923fcc08f20a21fe447c939901660e346d8554b872a0e4459f554988d6129431f5275a5561b0c5c3869323b123f6048948111fa49d296dd4dd296a4b6aaa3c41908fa107239bc737248552b6a56833306622beaaa2d1e721d15506247883308064872a8ed51d106554fea5285392a9954260798ee91e9102d63ca80b4a9b71f04380535b8db2546a6e4c2010bca3722911c77b0ef208042f28b1e8e6b4e1c89987350ee907369cd88fd1b61039e0ee80e70399473620c9509094a413a6ecc5b50b6237621b9d22306e5322e0d291cc917b1bfc48b88bd10da1452353c5cf0d4e4242516c151063e28b2463c0731cc922e6255819a89470d1c645437389560fcc25183730929077e365872b09724d6c45c88bb118e239c0ef91b6a3a71f0c24d91d32395488e25583f30f2e1e94a6d41038106488c0398102820f020c0398106aa5b1f0c3de8be4879b14e410b83cd02f9512ea96841c86230c4434a85c48c7718eca25553b9b9637eaa93c62d04fd3f267e49116a9e7583433b51db8cee476c8f754e3a07235328c5c7972315518e0cb822328c5163e84485210b1e4eba97dcb3f25f62f2aa70d62d1eed532e8649334a963117cb184fffacb23ffa2ffc5ff2c29009e01080271ca51ba62e785c91f751a5e2f782448c0718b4b0d45198a32180c34b86e8988336bc2998c408107020cad35219861e486491b54a7823e4092a48d6d90e3d520e761876116fd4f069e08b48a61709a4985545b8d220b529a7cf4b1f36097c77f52ef8e7637ea8a3cebb228e394a96ac09126554afe7558f6109ca3d6293ec059003908062d88200a0031d1480050778e7253ca801c56b13c5400696a936e9fff567c5bc4cd999b2400c80085cf1ffd400e2e485cb200541663cd92be832705740c94bb38cda538a50eca1d17653d2650e8f4904262aa2546c6cd15193f8e2b3856d17bd3f1610594909f8700dc11b4f7d84c23eea7a4ca1d17662c62766d0772b393a2610d927c94673db45198f969bfb03ac55b4d9d965605926ccce831d3a0bac7444c5b9f861284a654c2f8e5631d25d9c21b1ef92e4e31894b096cb06340394abda8b62b3a519c4f11d6520ee5b28c45185e533462446518afa16042c18c828b1f1e9415c44c9a2ce529c5f3444794665a0a094c29f0ca604a20b2c1651ec50a56738825882cb3adc1738f38825313240948165088e021c2c786c12a6a46d414a82b88b1f021c0cb86c10c46239487e90ef052a0df4a149181275e5622223c143088d075e7a48f1903ae2482256cf511e9e163c7a54447899204a414a8e0b21e61b0434a84a9135a3d0c75582e31e610b5600c82d5051d059614a84c91c1643cc34a86912df604a49c082a10bba1694876819702ca520c3608e0d238626b422384ad190e0bdc0fa8c8d082a12bca9385550ca1111e7a78ecd1f89059626485dd046e002c87685a527020a540948e0d04aa37f434a816521e6111c25686679e864bbc7544447895220ec8cb8bb32c7e199c7128ddb026a3aa2094c4c902521b04aa0835106aa116c22896db088e17747068dc11b3a382c22f829521e6050c328c947135a2e4c7b2464f862240e22efc72d18b5175689893a32951132632985d5099243b22ead0590252132432885a5269e065a264d53b0ca2193c82c92f1010e177c119829505421324223845b08a228c40cb91b521de029485b81470a26047c1bb94e10aa626b451a8ab7157a3f8a264c2a1052a08cc82c92f10bbe021c328864f032e43bca9f841d0baa1874967844b1b3246242bc95270992051aa9fd05925e2177c0438197046611540a3811f12a1) (ReplayFast.packedGroup 6 0xd8c8768feb1f723a6c7948f070bde0084117808f1fe220f447891090b52050c12d83551f5e185c37a86c11f793fc66f68fa707aa34ac783804321da096c3f887e30216426c87f47df9fd63ee475e85e7287e39ac7949037054a0e6c1cb8d2b06c643b412d8e9b1e0e1f7c7d38dc11f7a3ebc765c0431bbe1bd47f847df9a563c1c02185ef011e08bc01190ed04b60f5408887df0fc61f5c828883111e21fac88493d70b523b2a837c023015d40de14e8293206e01340419504a06f34ac2f3943f05260a741b184491cd63af47948f071f22008c117804307a60254878883d0fc6043c0888f3f29823e9a816d37f001e509a812cfc30549408605c804c80d7010c37a806b1fe344647ae4feb84e643b47bb8feb09e23eba7f5d2991d793f661748ebe9f9f18149584fc7874e1b34a454fc582de05b48aa4f5d84c2353a7adc26920813d267cf80eb1d390026054805f00113d0eaa4846c9e631bd47824ca1894a3282796c43f2c913c9625d85db08393c7e7f892549e37067488a4ed58cba0aba4cbc7bd132d3b4617e82fb06324b72590d137288d18c62e28b1f0c621de20dec08f0ba2162c1e7862d037a06dc0109043121a2c843db887d01ca41b4a3d865d0cfa24240f4810d00822e12120d055048137be3d28ed48d3b16fc34e4c8b9a8637ba20bc3d5082d15962b28c8a9c43388476845958ad21652417c34b00e50e661cc882e943b3d242c68a1c9e2308447e24f0d84ae16ec2d894b704a13bae10e858d2b36020ca5f45e19c761782387c3950e1d33f69d68cfc8967086c259409f8316027a34cc3ad0d313b563d48f0c82ff0cd40bf4ed1a20239f2725c0112d19209646990cd11be0ea441282af02964a3a2cac2170a6a16526dfc3a70f6a1b343c84d41814e48d2698d1191bbd1886a1e8700899b18842664d15841608341078a4093cf552c5e5838f1695272e10a838f2c4634c24c2ce6901d63e6a490c92106c647c2398c5cd0e6125469f7911928191d4613186fd02ee446a398d50b291d189e8518fc7247e3faa2c3c04527664e4a2acccf709ca35aa1f6c8890fb20114238858707d912b60fe83132041105e11893d484974ebc8854203a1be025e19c8ed4809b013414e809725e2050a04bc0970285046672594f71ee1025e0838119009a062ca6183550406025c138929905260a8414e8035204a3874822811f1b7e120c237844908a628c421c824b16da105c7c48f21130a248220bc4a1156e41ba125cf611ec613547b24203809a046422e84572979036e77b8e5d0086189a04bc04d023209c41349299046a0a4c150829d006a4c2c4f48c9f056e025c06d86930b76092c22e81430406441a125d18b040f538c36041d790fa221c43f882b0fe63baa08cc143082e092c026823505260a8414e803512a21d1c70e81470032046408f8d41095a075c10388e504da4ebc68a42078d861a3c87c9189040d12b64e591810d85081e7b18f43040e31020ebcd41006a01340a380191b36088c8da8235082e047c101811b053a0a4c70e8dbf216e254412582a116da075c22e844908a6462c0a4875113ce20cc103820104b20ff42ae90271e49075e6a08035009a051c00c8d9b04460a741498e1d1b7e2db48da8235082e047c101811b216e092c15087310c163744311861d02c21564768944b03ae1134256933b09423e647258f6c83af11bc231883303ae156c32a941126753b465b68035028e047c70e845713ce40dc2ae856b2676409c6d18b569c9713742748fa09a83021c0264cb99ec23d8c26b8f58906f174441b49e79ea20b8479d4951882e092c02680350d82387485b8e0d2302096404388e48c4f39747b48f590a1317444334417853a105cab38992882f00d470e829d05dd092e14991c3054e013411a825b053a00d412594fb050a327c15b89e7012e1a4c5c385bb002a046c2ac843b082e3c6c7ae8ef7109a20e441693ed1eb64764ad444178496025c14282932386013411a803513ce046c64f85bb29f61a4c2ac843b20220a8414e8417197226b220bc03513ce046c64f85bb29f61a4c2ac82b503de005415b86550d02025c8088fcf24c2470c36087472316156c0a184570aee25445b680a1228a4ceca0884a10a123c44796862684970134149823505420a74136826b0286092c8e1825b006a051c70e811f035a105c37594ff230e028465c89ad1e623da478d8f671ec23d6c118862d0b921a342f692d7279932e60838b1f0b461ddc22687378cc61cda20bc035028e092c08f8e1d035a32e48da82b91a1a462c9f084168c4f172484891210c4e18ac21d8f1e9a2b02847988f691e363d9c7b08f5b046218b42e48d40997326b436089939e863cc41728f6a882f117422684168ab31d048d6855892a3470c04390c3230e345413b405389423b42026c143020e00d402692990b4a2d940c590ed0b62530c4a8805319720144186811f21f2441a029c04d12a2041c0c594c30b4a16c48768b6525320a4c14e8fd90832120c0294951820e01340c594c30b4a16c494c91a105260a7481089511326478c15b4951809a00d4083818b25322d9487694c309064112026d567006a46948d0871f009a0a749b891a105260a8405382ef12a136feab783769b6b11747da42efa9a60b841778f4092a339747a18f671ed6098c37b8bc914e640b43e29233218a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6cb13409d8f36589c3ac877506ea0a7c14e873f0062096c0398005031201dc2338413013a44a23acc0050e7e00c412d807301061e8c3ba934f0f361cfc018825b00e6020c11b85b10e3e273c55987591b990dd63cd87750e7e096c1ba807301060134a5743758f52096c39f807306ea020c094926286eb1dd412d873f0f36097ca57800500e60624018811d19c60a941ba95568f53001412d873f00e61e6c0188083094a589c3d1c18920891e6e39f825b27010ec61d8900c8eeb096c39f871596ca59ec38a4413894a4f6c209473f8eea096c8768ef90e7e451c278961e8e7f096c8d0873f09de587a3bac25b21da397c3ba8e6d2342451c2788e648eeb1a8c12d90ed23791cfe7368f7d1e1117de143801c8b1709a46ec82368ab31bd475f42d58b8a0a3c39f82d4875f09b48a94103820604a21d6c28120210eae2b88a3086ef0ea4809430385020ddc0fb891c85df115c90842a985020a242fb425f85de264a120cf4b1f3e0bc475941ff81863ba20fcc13d158d07c6048862b25cd06161e980912871041e68a94f51579001608381851a9a0aa46bf951f02523614002844f03e10016a8f8129000a1e8c1d6879b07561dd44d6839f1aa100160fc80051aa20eb41d5951f025241644d641f9820e06146a682a91afe116c2278dac83e319cc6b24005800a06146a682a9060632b4021810721da096c14e829119aa34e4aa98d65089e35dc00281851a9a0aa41818cad00860a7466a8107052234e4876825b1ae2554c6b281ff0f520ffc21e852303f258a426a8d6a830b06140f88cf6830b041c1208d7f081e32b40c2825f1b160c6400283af1a8635c4a2f8d490df205dc1808b0483e309046bf8185025a0ebc1d581ff020e103c0f883191b3d061612f83190309097e1208d7f04be35c40838319000a08e41d7840f1aba4784656945f1a9205dc18088e515bd097e1208d7f0632041c1d783ab081e517c81c4241875a0ebc1208d49273a09046a48d430f5a33da120c60b0632468c12f82410c160c640028239075e0eac8d0939f04ed09060028301048233da12fc2e51b150906305831903fe1e6c0f883af0f521c846b881950dfa05d458241078b1635341208cdd19aa35240838a1c84830904002858b1a9a355412f86351959097e2ac8d8b185646846aa8029048200142c58d4d04be17bc1d783ab010e40e437592c49857162c6a685591b1635746a48a1d85c633da2accd550b1635341728d492742350c2ac47ad85e2362a2c5c2410c160c0c00282410bde35542e683af075632b402182611a7a4e5443343a18d9a5462181c2712d024e12162c389152909061208d7f058a4a646a882c51a9a350c96842c59aa233dc15482ed1a9909061208cf71afe0b146ae8d8b05e20aa46a642c59a9233dc15482e31a990aa613983a0848300140838d7f19aa0a7c6c285db0b4a096c6a18d492532353418082911a72475c6568043048235542e883cf0c5a0c0c047858b0052329c1c087ad05ca0b146c580e91c420aa46bb4241848251ea162cdb7058a363a3a7d03901064cea1d0c1ff03e20ebc1d5929923ae4e0a154c005055208b41d683a1075e0eaca798c2b06ce0b1483987d70e9e418a2fec5fd2845248666787208def1f14ab244898dee098c9e644478912111c3498faf1f6a1f7e26a8fa68bff266c36044478bce1b147f584470fbe12242f3943f1a561b0c20d87130ef20a741488469193e36142ff8e0e888f547c24487df2b7a179c876803d09321b0c229843d07fe494c1aa8713143a1de41c082911b0a111c7d78e0f0d0a1954b1d47dfaa3e1e7c6958feb0f3a179c9c68b1f0c121d8c87686c324a60fd41ff83511f3a316c7fc838f2cc9122624487612ad91226227845d0bce50fc7f5848924b60a9420d8d850d864c4c84d44898d261a5401e90ed088a11746958489054a39f43b983550e26050c7018d85266211bc79489211f2112262f3943f1fd6113c20d803d052212246c287de8913547c876844f08ba12242f3943f06a20d5435c89ad028628d46dc8ed28fbf1a3c2df951f08ba1b043b485770f56334c141869d0fbd334ea7387df9cd63a6c7d78dfd1f3912262f3943f007a3fac1d687df05220a2414382810912334c7f6844f088a106c828907921364cc43b4871321ce1f5284dc6c32cae383a83cc73f0e764e32828c3f70cca0074a2d85c481b303642484fed8bce1f7c14490510e7e0a0414885bb05aa00f40a38feca0a33fac2f3943f0fbe0a241408489075a547c22785c5007a106c1fa8fed0286062c8224fed9fd643b412d85e7287e34ac7f650379d3603ac7ce4fed9d7a3fb47d74ff18d2a4e327f6ce6b1f723c1c7658fbc99a7179c24487df052243b44cd8cd31f9643ac1a18fed088a59427f6d0a326a9334e36093390841322e8a791d8891343b47f68489107b0d3c0a144899fda1224518814289133fb487694e30fbe0a447f68ff10512179c3ea84890f3a1e9470a8c8b0f6355bc1bd44899fda1f7c41e90371fd60a041d685e7287e00f4ab78cd303161ec482284a508d2122420d4ff1807a3874ab791229fdb1f7c14883ad0bce3fb439d918b0ef6383c3848ff09fdb1f7c1488fed1b823fc675e8fa709c23ed27f6cebd1fe23fa427c8fec9fe30bcc7de483d8bce50fc81b919a8fbf179ca1f8e6b206e0a943ef839b1a56) (ReplayFast.packedGroup 6 0x112e0d985cd01f2112c44a89f088ab34b45bf41b388aa06cc22d8d05095e160c2be84a50fc1116e0d9845508b527d684293a488b703e4227845b117e07046bc48bf8b0615f425784a51705116e22d843d1a165b1444b888b1bd60ffc684445b88b61034655445b889e103466184ed197d06ce22a80f9141200cc0d989fd038200d42f185830afe16042be83e508b62e0c5c78b890856364c96c445b93fa00d42f196db24a64e8c27089ee836700cc2c1857d08b606cc3f0c13d170506ce22280350bc606cc1f9848f2dea1a4c6b341b3888a037433283e5006a178c019857f0b0215f46498b89036604dc3498b291ace550222dc0350ae2116c1b9962913de136c4f5445b8b0615fc09e8b8088ab1154504845b13fa27d44f5445b88b611144f989f12d8e1f8444d459b8b36352222ac0f9117e115401a83ff007217942588a0f192f04a4235445581f20ffc2038cb30042383c3c5858303c207643c2843f1b8e0244b62889f0ffa11540598de1104217249be4a0f88fa12bc21f96d10ca210cc1fc83fb0e8235fa45fc0350b0615fc2be88bf13da370c21e844f095e1294644865123fe4c6ca148c5718720afc6cb48bf917e28245078a032752223c3f0c7e1007615fc2c08ded1c3a051c4f789f902165afa507c40f13d6281c6f5888d11325b144f8844513fa27d66f684d513dd23066f58411196522fe6ab843d0816103427d888d11325b146af44fba75237ac66340f993ea03e466f845119e610f41ff840b19ca33846788cb52d8d03e627d80f90286334227dcced09f613a467744fb99da13ec45f88891182135c67448c181f233444fa80350d264a8467296c708aa33ca27dc03501f233440b58ced0b0215f429d84d70dd633a464b938689831a3408b84c089f31a4c8e044e391325b1a07cc0f919de13b467640f993ea03e42278cde81f313c4676403581f200d450788c11b1a113c67784eb19d903e601a8453141d00d64608d8d09f600d407c8cdf1bae13e40268d0481fb5b1c6e340f9806a13ec4608d8d09ea37e40268cee806b37f404184fb141e23042718cdf1a0a03f407c803519ad138e04188c11b1a13d42718df919de38b401a938a9bfb13ec6c696df1b1a04b46fc44fb941e23046c6845719be13ec66888c11b1a138c9268ce89bef529c01948c19182283e6c68a0f13d532d6b698896941f283c4f7924d09e600ca507c4d913d50fc62c1858107e1230650788c1196a378471f84ef1b1932d65078d8d07fe102c6fb8e4d1c7e4ea42f685cb0dea1f644758e070c2d23066c68dfd07fe102c2068d7309b213ac460844f1c5923062c184eb196a388472f93e51132230265ac583196a331c66193a9088a2234a1b8cb69cbf13ac27985cf0b0616042be80211c424f949be9695112e1ab4445853b00be0fac684803b0b9e160c2c0857d26fa1ab429d816b27153886227843d1c0937f66fe8d569c1f0ffc2028ddc9bfb36342e988951b1a13bc6fe843f1c0137f627796cc941f363450784511aae13d422a8d789bf313d427d8d16805700ac86e4deb8b061604b604de99142231423d87890a890b0e1618727261d37660228f4687db02441f64dcd943255a4a244dc9843259ba162c2c514ad36de7ef809c9b5b021c20d4d9f87361cec81487789b17182c04e4d85889215426bfc01d098a36a26bbc5eb061135c61c4922c8def3b5486786f68c631e543d28d268c134a1c30486309ad7050c7554d65826a3aaa6aec7b710410016002909a924300144904631800a18c22d1c0050b4535560028dc88dc70014371463b800a18ea6a8c0052165353600294709a930014a6c44cb800a132a6a1c00529052e4e0028b929a7b00147fe4d39800a4112090c0050241349e00291949a430014a034d15800a4cc204fc005013d344600291289a0f00148234d03800a405267fc0051c1d33e60028dea815b00140564cf7800a349a671c0051a2133760028d0699af00146814cd5800a33fa669c00519f1333e0028cd6916300144584cc9800a333a656c0051991012600280488e2f001438b4c95800a32525bfc00516fd1ebe00287ae8f5700143d54ca7810a44ba64fc08522a130ae250960e970b00141588d2096cb0014a0e4b058ada084493690c925c92b7e00c92ab0d86452c21d40e1800a485400c80e0957b0e247554125824a458a50ec00d1bf1264e1738fd8923b082ca7748b99172528c84c81068f5b00343d6483b867e56b21d6c269046a08cc1d647ad803249e2124c2491bd11ea615e96328f471a8c7e5479b868638f23bacb8505911cfe00782cf2489033e00280ce8e2b1da473387c90e2a178c3848e6309aa399238ac7c90bca1c243b48e671cbe13747314303860626b204ec25b0e7e1c5412d873f00e64e0404e87a50f2e386c90d877522b640ea3bac25b0e7e4e04209d0ed06eb3d147ab84ef1e9d027612d873f2702338c1ba809d00e6020c02e82b705760a4414080bd241e4dc44d68b6d0ef602d42ad921b288e388c81d92b527710dd604e873f0062096c039938100ee57dc15b8291050652bc289825e813b096c876879b0eea1cfc12d807306ea0a74148829f013a1264209871f139e1d648ae87a319b23d4c77a8f571e8a3a2c7978f551e3208b42f783cf00520f84343862d23511e8e12d903b063a0f2cb2f839710751d660188e1c8827)) (q (ReplayFast.packedGroup 6 0x16b68eb91ed26ee02722c1d6750b06376a2d4d37723d9160e09e8ebe8b03471c77241f9827607e22bfc71b1be61b747ef457d92aa3ab42768f708aa309a4a5a454f881e5aea27dc69f1c69137626e8b3f07122eda26ec38f201d12c609a838f1d55038636186dd0696138ca4840b98ee61dc434a839b05ba0b64b84801909ba178c07086c3096202e427d44dd8bca1a541cd82dd00321dccb8482d90ee21b0c26e829d08d513ee26e8468845710b49e940e18ed61a541cd82d90ec6178c0708cf50d85038627d869507360b642f1876b19ce359c07086c31b762494929822a8a972b641998ace8a3b3d3426d8ea889f71a541cd82dd00321dccb8485e3053a13ec6b3946b08161dcc23444fb8ec61dac01a44e995660ccc62d44e38c464aba12ace7104a913763b5876319ea36946c444c1a09a5a1a230c68519d60cc42938b008587585c9ae852f0a7231c2001c00305850dde001837688bf000c6df445b8006209222cc0031f8d11560018fc48897000c31041bd800606f20efc00303bd110e0018bb28883000c8aa442580064a32211c00314350fe600192ea87e3000c2d643eb800641ca1f4c003232507a6001886083c3000c9bc41d98006239a0ebc00303d106ce00187e681fb000c3c840fb800624ba07cc003125501c600188e88093000c471403f8ed61d8c3d5403596fe349a019c0430bde075a017d517188659a2016c6151ff500a60018157074e235c46988bb0fce54847fa401186163f7a001cd73005213c40018011005e00d42f2802d1412101c65980fd006a00a426d8dcf0d2605cc2c0857d1136230c29d86eb0d8500b6014801108ba114c27689fc80530044014802d01f100be6e1845313d900a60178029294e0042014c0330022115c014402f805a135c687402da0420042001c0350b0200bc0ec8071005a000c7148cbb1c6206cc44994051a1d000e008800313d606cc6fb400383b200b400184fa805b076401783e7002200d42c18581005a012407d8e311a361a4c892811f263607841f883eb07d234d401f85e9003a095c0438cca83c3076407d8003140503ee03880fb009200bc2c0857d0b9a17b49d4888f0fb2230c47581e113de00cc6b489f70dfa4fbc887853b13f6096c0b58c9e83c34ea4001c0710022115c221800281f7012400889eb1a2603ec026404980e200440d989eb09ee01220d9c4f100e307640388a091bba06cc9d441d980e207841fc80fd112e222c0ec43f980220784221845707f2000e00184251c01000e44688990b0615fc00185a9084510962748e0487f300440f084430b0615fc2c08deb07d60fa400380010b4e0f8443e8889084a104465b41e1888201c40088a0913d627cc0f089f1089a0fe2220c071002211642308a0913d60fe627489fc83c3160c2c085d12d8e000c44483eb10fa525a0d9c88d113203f60088459088603f46f04071802201c4206840f140606cc9d44071802201c45038deb0367117c224888d13e6138c4f8407188a60042017c011005e01c422989ea80e300bc0388dd2805f01c400884d509b606cc0f084c1005e114c22b8dd683c322bc44c88ad111601c4008858303b2117c229845d13e627f4224943113e1076650493a9118237720d9c01101f33414229803280e3135c00884dd13d6012622b8e38805f0044ab389f8805313c42748d1680231f842bf857d0b0600bc008857508961e2c2c181e103b21e142be84a500e222fa008c0110962112a008c011089622fc0948048802303e40d98643005200441ef85830afa11ac2158b8307f222a40df81c51a2d0fe63c5858303c207643c2857d073a01c64108c90809300441fc80f88053004422580f90b0615f4024842b08822e0c633807100520fe668e81c11c8d00a62c1857d19222e0c00880f9036600a43c590430c5a41f462b839b128d01c62c1857d170600d4351878b0f0a49c41c9887111fe1d6a024c1b307be325a008c44b094a00443f085830afa32442be87e10b061e2c0f081d90f0a20845c14011806a01c43499125009200440d983df0e72287c2ba81f508d617743b3864b229e17145c996a880e3004402481b307be00d403893eb0aa211ac3488e0a80e3012400880350aea47040389094809315fc2be87e10b0600be22a8c8880231f84017857d08aa160c3d08c390afe322422d854b0862194401a878f0f1607840ec878507f22e0c4108c911b3e1ce4ade801118ae319c5b68daf057e57b4b0c402f8afa11542c187a1187215fc644845b086210cc328812d03660f7c01a851d0d26047c2a780491646225436d8e792a6200bc20c4049a62e453c2eb84190312012244ac57d0b06323c01a86a303b21e147e995b28f43194498d865108aa54aca2c9089023e15fc2be8583191210cc01c927c8a3b00d4351857f03b21e142be851d0246147c974879d03ea155464e87a1165d1f86257844a8ca315fc2c0857d0ca210ac649454b8882112a22dc43f08951156252844b8366112c4f985d10fc2116c01980f9005200d486e889510fa27c4455854b13f2130422a4a0f8e223b0ca008cc90021152e22d952b0065115694089ee8897112c50789ee8897116c3f080350ede17740198693270e112c9d1854b08aa280a507c1b309ae27aa3f0c9fd036613744f780350d261f844f9865323811f860d983df2415116e0d984f113d5) (q (ReplayFast.packedGroup 6 0x2d2410687b701a64bcc5de47cb83aa2f9490284b583aa2f9425a89ea8b83497cb1d44b5893207545f28b49096a1f2cb028aeb026e445c1b088aa83ab17045f48805177a1cb45a481a303a920162e084b5072e26e44dd858d0b823f044028ba92a3e213c53948058b82499425a45c18b1a23a46c088ef179217041cd880528de4f045a48929871e4792402c5c111d229cc1cd8b49137626e45d488050ad64382477c8e914e617041cd873b137626e49328ba9100a43842ad957491d34a445e4808315d635b45a445c1969208442b58bbd11d229cc2e090e091d32ef45a4808325222bac8bd8bc8917f22fc87747bb8ad2479225ac8e917d22f245a48393041e1eec25a8a73125249c443b8871103a21b447f8a31095e26642ad8be12bfe15cc2738978896b23a45f48bc9169249c443b881d01062bac04284b517d22f245a483930ade23ba494c92913d712bc00049998ae2513c9188bd292532f249388877103a2bac1c9820f125229cc24f8bd306e6513c5ed8be102a6159c07388ce925315bc5e4839324e2021424c8877103a2bac477d0b12a2923a65a48bc917d22f94b5b951f14e5227e9388393253a205238cc6a30f6e182c22186c90e312246673962e83270d841ac8223032502d63ce8035016915362a68f4e823304647d18fab09ae3dca446c4a11b5d213e40290e0905f20bc19994c8905f2fb41908c0c8fdb188c20e471795b20cc45bd463d8c7218f438b47e98ade44aa30dd0c711d90b7e16f861b21f91e462d885bb0db2524230dc61b1a411c2610c84d48267054c09946f989de3d12321c0250ba21fa229fc87711b6260a28cd3bd083113563dd8d910a7d0dae39682bf07160daa24bc72d1252012a249c1a3263d109ea5a96450929105e0f796aa825302140948416811302244cc4417881a103cb3242e99ff204dc44c42cdadae255a120d0e72b06334c9c641f1869a20ba08bc7a50a32125a081c0310072065a037d1a12ac1000608190ed00de3e7c08185e300023acc08b943f1e96090444641178206045c7cd81f11dfe17bc116825b00de3e7c2f180011d663e5c6b18e610046010c6ef87eb0fe65664094882b11e63e74a1d85c90c2e19b433886eb0de24ce438486c31e6a3e5434083d5082e238447780c70c521e4415641f1822e01bc7cf81030bc6000475982691e96223434a80e12382238c36141638d2a02e436241178206045c2078e60822f00047598163022e3d2c44681031f2e09b477f81f10fd61f643218f95144e415a0f8c16304da3bfc0008eb3022e3d2c011940d1f2d058e8768102822f0644081c001146501be0008eb309e63e5a000d52b1e6a000473081030bce00e48108e930042169412d842703e23bfc021806f1f3e045c9c5816b00da1fcc47982e51a9e0b3208bc06f1f3e54ac79a81030bce408474985a504b6000473081f11dfe010c1168f9507aa045c0b1808f1e420a44174442780de3e7c7cb86f90dea0b367a592991f3507c608185e700de3e7c9dd8f4b05ca54ac79a4103aa5e01be0008e6102063e747cb91a104b601bc7cd929925063d2c77f8177008607c42848f6c83e301bc7cd92831dfe4a647a591a104b63e5ca958f35080222420b1c021135605ac0a140b3804217240f8406f91d23db4a958f35249a3e5408b868d07aa000473090211d260084118860b0836040c7ce85c92342096c2f280391f2e13547cc84451f1218ac04892e71dfe4eec7a5816308de124c9be8427275e227c17f884f0ffa0b34059889702ee1fb4037867101d2034a0b1c059230e4f840b1968b0d8523a600083df11d100067cb91d71f362abc7a589eb2342096c1358eff13da3db49f888eb105627bc000869705fe0c048198f3493df3e5c5578f4b13d646841358eff23ae3e6c4f68f6d27e223c4442810321ba3e724f6c9eb234209ac77f825b155e3d2c7cb952b08063cd4448d24d1ef60c0444849eb955e3d2c7cf82e51e6a544c876808727fd25f62f1870892b7140c267492f8bca3f0a495ce3d0d810ba61748f5e91d3182c20e488d85c63cd2120c271025a223412088e78bca4ce2446c88d0d2a179413a827111ce3fc407088e291cf04b451948e3a1fa1a5405c935b2de52236138888c9183021489d48bf80ee01f40d840d18c460342457c14328aa3aa2456ceeb12822de2455c1431d511dc63608770915312ccb43489b9bd2240244cd3491ab122560fe81ed1a9910e621584389127106c21e8418911f188c6d941fb843657f2023c04703f6377a446cf4b05e23e7a1b8c7ab06e23352430ccc919c610623d0d45d2a021e82425c537156518863108ea6904b4cfc7f247e7a7ee01ca3f0c39312f91e865398aab06462a423c8c84b01f5040e1508102849f16c42dc824e8f1f54dc86a478b8d8259d43c2c1431d7d1dc635b8ebe8ecf069439588208eb71b240244759826e15ac4ad425384a6027238dc33918d11a7e0a994fc8ca31d843b487aa8c97082c19c923a8a5b14b4b434643899e537485145a99682293c5a3821b053106560ca8759129216a2310c4db1e6d1776110815d1c8117361308eca8b07086c1068ad68aab01cc73441498aaa05247068740832b0654039822121721e542c18a172435160e0399371072e160a0cac073044242e43cb937123da0a442d882b7253e06522c1c22121721f349fb86c10b06) (ReplayFast.packedGroup 6 0x50fc20782a5016e11742a596bd250e5bcca988271965609c22a5c5e723da1b048e8899b0a9516762cf92530336179ca1f840f21ce152c362859d14e643ca2cfc03d052201cc09480790b3e066c92989ad03e641e4a0b459f8bce01cc03c82910252103c201943f100a266c87e882f03e600f44d681b10b3d20be2f3943f0806103c40288c1059a43f4039829113365b5c0948085142a33e480b8143051208ac4718b6d02ca000429a8898900b01cc148943f192a1b0459596bd04e11c5eac58dbb2739167e2a5922506f5105e2ce84170b3d190e1998b248c7b0e4457646318186388a2fecaff05e20b94753459b8af210fc9a54271a55608d499c8271046a230462b8f4e8a970e7c5e443c98ad21adca88859480eb0a0482d405b8016004c00a8075236a016a154c4a92aa2187c1a890250a96166c2fe95512a76187c1a383510fa218f473c954d1f86003c87583c903d60aa416b86308553331415484a5288518c67648c61132659347a082f31d8117f681181428b370354254454b933643b2232c83b2d7a38ea1b8c98d056d07ee0fd8acf06362b2a0fdc331063e2d820b0c54b06721c5a015c0d5082200ac0418197009a104406a802b032e102c20285d70c1605841d791a10c3a18c40cb93172796486c0fd825d9cfa04620fdc1972aa24f2c8d08083236a43bc97882a503f64d1c7a141fb9e9e156c2cd882f260e0aec32a81fa82c3104406a802b032e040631191a08057104424c81610056040406a8f4f0c4617f42eb837104ba11941e58e3d072e24e471244659e9e058c40243718c46175c06a8f4f0bfa08dc005870b0e2211941b896330c850dc611b800f00161a5444883708c8703543118f4f0bfa0a4476785d70c321c2c6478237001611942568c87057207d43cf92248bfb5544311870b01aa12a41528b650d2a20145c285fc805703547a791a10c4600aa0b0c1010c463862080c0d51e9e00ae1d7955101aa1014208840b192e327417f825d02c2190c0158e5702023c52321d0071cee04062e88f13187900ae08088310fe222149e3802b1cfd058606a8c9702c21014208840b193a0bfc12e8ea31caa3bc476f86430201327617f825d1ce63fbc787810110621fc49e38ed902c34ffc0b090fe992f03544959038992b1b0c95586930dc51af69d18ca90d79324e71d8d1f18ad2c9e39c8b2694732b746d18a3899231984a8e4c3b82765602191cc3b064631a235fc6bf135a1a441bd4c8f8d72339c64a43b1894a0ec2644c7bf0e0245642cb4c83a9b636546ad40d584e60352446c88d2675080ea6284a10405177673e85dc98af50ac81c4c49818a196c860920c9887318c6258c6718d240d46324c3d82e2219a61ccda5007d2fa615e8fbe8e871d0c87e4be58262280a4cec06712e71f9c7294781843626723bfc15f1a49124e311835118790f6e0d18331041e0e3c0a882bf12e60ee43bf878107b6124a5f0c77f0f1219f25edc03f073d2f4e02189aa893b14a424e4bc9935a04a25ded13f02852ece5278a710ada29d25d4cc350daa31ba3b8c7470ee12e4e1ca8d64971f3c4416d90d69717050c6dc8ea88e930e6c891466f893e449a213c66f0e9203ea128c1431ca5014683f805082570564095405184a201442134b89813a0752513c7d1144d25564aa857d1ee51236130806c83f736bc99d8c4109d207ea056c0ad091a0ff25c1c1f703de42ec67b4b8182a20fe21c5c6b70e5a0e2c98a4b37872e408a587c1a5113d2b66b158e6893f34c5c3ca9604933f196c3e193228d1b16fc168828e8bbb4e5c017449d9656020c55b849d093e320a2dad525172a149c5c544418ae2574a180c1a30e5a11020bad1d70b6a05d43f390ed0b5a0c0455796268603273c0ea41758b6a475c0188fbd04e201e4043826b255a38f40ba8ccb284203dc7a082311f623eec7ab89cf0dd23c247d493ef0bde0c041ea868d11d6267c6244175a3ae16d41388087255a3ec471e83cb010a3afc7ab89cf298a05d456c8b33166e52bcb618397161d16d62da808704e209ac0f293ff29ba0f2c8eb8dbb22d2103459589f88b6b01cc8f68221068a25242ee85b5078604748dc4b4987ca1a74af0458b8b16002c8a44b018e5a3f5a1d8c3b125852bae2b882269523098c130830894e71dcc73e8a33a57a1794513cdbd0e41286e395867e942f0ce40ea4a09a4e2535c9044a07a47e12dc9494a038be64b2415649fd894a00024f0c4a113c2078c71149fb8aca1e1c34f491b91424ada1afc91b06be3d3a4fcd00b203219cc80d47db8fb60c224fbc2f31d4d27ce4c9911093e3469c04e49ef9cca13ac73349ed843a086c55549cb88161004a3a442f885e1294233482fa67636bc417865d282126ee1aa92ac9373021c3f644938712124a1b6c39506d910e6252843881a30d2c068469f8a561a7a0ffc4a103fd22e63e788b893331ef485a416782ce5142244c5cb0911248636c89208d3b1b7c34e483b817238ea39fc0190e7d0ebe2ed83ae8e6f085441d464d8c9a1cda127c349049d163e68a85c48b0f0f442c341df8ac6077a28fc58f0a3d19c60da9000888719c422148ef8f4a51fa474c331139519fe295867e900b0c647e440e7841a039a3e5c15d24311e2e6a192ae896b10ac7ea40578442015c0cc41d583aa2bac3e5813b0f1507563e58be903aa2f9425a808314e6)))) (q (q (ReplayFast.packedGroup 6 0x2d62549c0d315e1298601c8cee92f7065c0268418802b0b5c16c801527d124661dd91e510ee21d440388a7120a25ec48c856914e925ee2b48bd4923347949b0873d12f600845a580910abe27d499540838106293c5a38b41167e1f0c8fa408392322f2c53a8bd5010647e248cc91914d22f045e380c50ada388a48cd1f90fc221dc5e893d114e1207e14090828e6f1cdc981881f12322a4c68e8ac5158614ccac247c184420d3c04390c28e6f29845268ac515262ab41c0873710e614dc10a87c113a929865308ac3158a14cc5568ac50f82207c48c8a931a3a53a2530caad15260e7c1c08ac514c2083c7228877103a21cc42a82231a3a1b3436086b3027a4cd48338ebf05f22afc29482bd00ea2aec01c837319dd207e5498d1d158a0e0443c881f155a56b41078a60903f207c9818ac3072e29844768aa09a3b0c845624d1ba65a000268bc45d01aa51ca689c21914b918268c586089a1f0354a7384188ab33aec2ac8eb69a172a54a248c4a9a133bec0364c87aa3e321a174d51f05d128f6a8f8a3c94b7547c52d4a39aa3e28e2446d51f1119080ea8f82029707547c5c14b8faa3e2e3a5d9d51f17652e2ea8f8b8a93db547c4f644e9aa3e13a2560d51f158122b6a8f88ac9a0b547ca86484baa3e212a2d4d51f0b510b16a8f82c4820f547c0834cf7aa3e5422679d51f1e212a36a8f8a8c98b7547c62d404faa3e013a678d51f20f52266a8f8898948b547c5224cefaa3e34e216dd51f05b51e86a8f87a099db547c7464ce9aa3e5262672d51f29352ae6a8f8ab899c7547ca174ab5aa3e2ad2387d51f0e1d3386a8f8ff88b0b547c2c24cdfaa3e36e24a0d51f1281259ea8f89669267547c4994cd7aa3e576a66ad51f2b813346a8f9502998f547ca624ab3aa3e2aca662d51f20c929e6a8f8a78927b547c49e493baa3e24ea4a6d51f1299252ea8f894a94db547c5364a63aa3e298a532d51f14c9293ea8f8a4e94d3547c5344a89aa3e2a2254fd51f153d2a76a8f8a9c952b547c54a4aa1aa3e2a8254cd51f1531299ea8f8a66947f547c51f4a81aa3e2a02528d51f14a129dea8f8a76950f547c5434a7baa3e29ea541d51f15052a5ea8f8a9694d7547c5354ab1aa3e2ac253ed51f14f9290ea8f8a429547547c5514a4daa3e293255bd51f156d29c6a8f8a70951f547c5474a7faa3e29fa51dd51f14752a16a8f8a849493547c5244a4baa3e292a53ad51f14e92a4ea8f8a92958b547c5624a8baa3e2a2a52bd51f14ad2956a8f8a54946f547c51b4a53aa3e294a52fd51f14bd2976a8f8a5c9483547c5204aa5aa3e2a92554d51f15512aaea8f8aaa94b3547c52c4a61aa3e2982561d51f15852aeea8f8aba955b547c5564abfaa3e2afa537d51f14dd291ea8f8a469537547c54d4aa7aa3e2a9a38dc3310e35330ea7c905a95ff0e9457f412982522e267558f6309e23d62285c9cf0e3e2e22214c62b10fa220444488f90852520429e850a99830f3c8d49468997f0cbc19981d486770cec8c84cbba36249aa65bc52b233132d690b958699674aac3609123051d150e25b8542995715bca8a4b81874e2e02345c3351d510c1e0a886d100921a2c1834ca980361fd24a8c5c90042254264fd3df27cd0f4634983d0993b08340d28d5c837b023c2e881bd1981325e0488111258e348a034c06921250c8e191832b067a30c2647c0372a9906ae5e381ab1789321e53491e514e131869558d548b1709a42c54c57807a469261ec03d1065152e026814285bf1cb46b04259a89247740a4c0ab0c8e446a041d1f3224d01365968c3d04b200ec0a3801907fa178c0f580831bda0524a7f90b71c3a062c11081ef22720134876955108d2188ca9a8dad05be59741d886b9129e48943d889ad1fb63fa43398fe684b300ec5968c3d028e38742f1818b081643f43c882590f620a440d64259a1da062c3c896d707fa178c0f58ded029242dc01d8e1d2302062411081ef2272152c12c82b91a1a0a4435c894f135a3d9261ecb2d03164ab48764bc981aa0272596cb2d179201ec0cb4bc99a9a46d403dc40d00f52e1666992bd1c1a17121fec3fd165b0d5487643fd87fa103c0cb803b1067188c8d243fdadae113c5968445170a021c6d691b5106649343c890b729fe0ff25c2c71f23422cb6227807b032d2c960a6814f0fc52bfe0d181d6828b1ab49a14017828a005a1e4c535079129ce1cf89ad1d552856579813516a12636a758b1891cb30ec496945491c70e6c9774891828630ec7544885a09e4eba417d469121a3942402d2cd016101ae130806a8e834ff414c8c048d1b196c32e8c16897f4f0c29a8b2c87a3047ca07911c803718ac2f683d10b92238402283d111121f5c25f801b2655167e3a08da88b3b22749a9804a8a97239487642dd8d1a51e416e4517811e145ca3d42cd8072144a138d05528f5021639e932121c101ee20785e7080647b46d68143010a103c03d955100024c0433995551f7902162f3840f287e554497c407b8bce50fc03d808700dd01ee2f39551080650fc20788c10b3a152c0b180850d824af472182f7144e457c000846100f502162a585e702c616744609551010a100ca1f840f00ba38f43b9876304e20b3472182f7142a392c115915f0d0a00047fc889911d214d4b214271a87e38f48f68c9504e1152e2f3803d23da16742cf95510806) (ReplayFast.packedGroup 6 0x235c469880f117622d445088c5145a13f425b81c917ee2fb460280852892107c1f3923f269a30244fd8c068393030c2c988d92096234c86682ad1dd209e40538d5681c31aec35c81fb1ace1d1c351855b0caa339c10f8625058a0b3c1c78c5b171e04ec3b995d916da302c0708cf70ffe200486690c7055a072413c8f1a81c31d1c351855b03f6195435d86b91ace339c10f8625058a0b3c1c78b6d0276050c3b0876f0ee61f240dc857509f603846758255211231ba12ac57518ea12e477340e199ce302c1d48d672bb22e3c5c083f9186a054c070908904aa2f0a167cb8f027633841678b7916b257641c183310f8a340499b96371b92018c9ec42cf8276164c46b88d311b222d4450904b0a020de45b98741261223f49b042c58c4a087c35c86bb03f6339c6b386550ab61a8c16782c514ae338452e8379866224b2162cb8f02760e3c5548c5b058a29ec55187c30b26527c06688d711a62a2ca3688b511420f9c27e8479096e107c91f934d1a3a2a9a167c625043e1ae435d81fb19ce359c32a82cf156229f452c87c30712455c54b88d3120e04948668a6b04f20cd415681e3233d0b3e312813b043e050c35c86bb03f6359c3b9855b059e11c41c4837888e32a7452a87c30936527c5448907068e1a2c53342cf8c4a04ec10f81430d721aec0fd8d670ee6156c0928379059e0a1c2ba946b1dc10de65c78ce114ba164c46b880f145a288452942cf8d7607ec35c86392cae1dcc6b394870c4a04ec10f814319ce156c48382cf08e23b7a167c27905520b3c93d809d14c50b3e4228849101e236ca768a71066a3aa448e8347151d04963b087730d7204941bc9115059e0d1c0f5850e8c4b087c35c86bb03f6339c6b386550ab61a8c3a3862519be28dc51d8a43071203342bb8899149233cc2c987c324aa234c89a90cd114249ec41b84788c4b15dc10f86b90d7607ec6738d670caa156c37588990c4a2b5c5648ad10436164c3e18631289a368c061946d24ce008488d85c924a9189610f86b90d7607ec6738d670ee60e243128b2312ea25dc57a88a916111896062820d071204f41c786b90d7607ec6b38899043e050c67386550ee6156c36c862515f2241c3e18add1b8a1e04a0880a70fed18962ad87730d721aec0fd8ce7071e08346b3889907121b64062821f0caa1d843758625161a241c57488af1be203d458187ff068e433488f90e903d64aa2457c6eb0ab607ec32a821f0d721aec6b388990c4a1dcc673838f041a0e2436c890715d2031409e86a30e8e22bc07988030ffe201c45a90cd1142242428090e91b5611e441b82610cf122be57487730552050c35c86bb19ce029c77787f784c2098c75483472c8a3a1a312c0c5041a1f0ca088631289a4a1492a946d0b924b2a10fc5770c4a0e241c7821f020e1ae435d81fb19ce359c3b9855b18b61b64312838f043e1a1435c86bb03f61d843b787730f9214d45b68255178e038409293f50c7238d4b2b86e28db32c645208af312de25c458387c30d31189610f86b90d7607ec6738d670ec21dbc3b9855b0f920954312857719c21b64567895d12be28dc56b8ac9109e0eea36cc53516f22db452e8b590662038499b8279024918962bb952884ab096c12a8b6520490956673825b0f4a524404e82550016375210fc6b90d7607ec3d28773055252441a8821f0c4a54a435c86bb03f61dcc1548dbb19ce1e94a4883512c8a0272312c77321d5087e3b990eb071207ec3b982a91b761ae435d8ce70f4a52441a896450c4a4fd410f809d0db1087e71a96dd043d1b665708535177518960fd8773055236ec35c86bb19ce1e94a4883512c8a027431241fb8ee61d8467f81fb0f920f122dbd3a70a4e14d456941fb8d761d843e487ab0db633fc67a877303f60e0c1c785b716d62d7c18d88ae83f71d843e487ab0db61b6467f8cf50ee61ae435d85b72a36548c0fd87f70ec233fc3e48cf50d761dcc2db87ab0db21ae4a8d86db2a4607ec1fe8b7f216e1f1c88348af9e9e149c2bb8b6c83f7050c457945505c207ec76283890a562c1a3fbc1970f8f021c08182368d3312cc2cb45b799ea1eac34c82891b790eee35c86bb0f8e08743e486eb0e8e357c29385351ac20eec8f2887710ea156c2b5855d100e229c4828a3715a62b5436d848b0f562b4432a8ce71dca58ec893873d28922b242e487f70b6e4cda6b0c383071e2b326afd60f07ba35761c1838f06622b3205ac7a50169356675a8a82898f453c26342df871a0b7a1e4c13b0791122e252848a815b07dc056488f8696223a6abd5510549355637a8f5c8ca7194c7e54d4f81aa396a115c5b30455111eaa884469a8b55448564b8f82d62e3a6a1d5511fd509062578240806709840194adfabea2aa2368d551288502ce11680b280071b44001449795be1b02004c06300110c0e1c68496816b1e5405a42d587020c0a00cc01905a900162f2800483a7082c0e945ad84b616b22bec55b0af934e6b258b2a941f283c95741df8f6a077a188ce15062108ae2df822a9a6b021c0cb8d2d809a26e22a0c41f0a81349e05489aa898312842608ee8915b25044564d139c3e2a72456ceeb1a2622b268ec4b915492e2e66a8b8a81df128407796869a373b740ee8780947b28f4198831f15152b1668d8eba95871a446a24abfa31e027255dcc2716b20e5472e4aa18716)) (q (ReplayFast.packedGroup 6 0x174c1f088870fe60114433817328823af494c8f548b4f011401280d51eaa3ebc0bb944110ce1fac2d387d9272213c42828ebd048749347d3413fa06e3c1c74d8d8b011a10f47c8844f1f6a182c02e90ed04ee111c7de813f11d635547d7413f8b9600f404883d30bde0084021822d0fae042c08a861711e21fc43fd806d274a05ac0e0813f1d79045637a8fae811b17bc07280e901d60084021822d1b06436c7bb83cf258a243443387bd10fa20ac9eb824302a24dec481890910b6075c92081150119181e3038caf24f918eea5492270b7e1e3a31cd3fb22661b7c98b463780de2c82312c0671435175e6698c61017247022a6c1a32115132e2a684ca8183030407a45a98d66264c7a045a38c5a5062002c693000915de14892468a970314061930d2bb235d457a429580de0a52194ca4114d22ae419486dd1515127638d8643162511e608c814287a3226442581631565046624c91a11a5a00e408084992342021c0a3811b143a387492685e520423384096955115661b0436192ab0e925b94347841d087643e423c8469093a1b842ad8c5b09d21ef48bf87991a25040606a810102323d3c08191a12e1a188c8da8e2b09d1040644c8577020203547a7889906722aca0b1c3391e9d046667085d707a2152c24e93cb00de4fdc3888ab518b60e4c08c8cb90af20e7c0b18075019d152e1e884990a9626e48d0454b8bae4e5c2a543d18bc60f4420085a3009a325424e45a3913215de080884a87a3050c01d85e30932013424e815f0d7a15dc3499387023e57842ba8b2708620f4480e841a8aef01342f1854ba55634f224ec49d1565143e81383b522c256bc63d85270a662adc91c8c708997132c7a244dba29e54c2265c07b1cb512c6377842688f311a41fe8e7c88e316d41c4838f22c2314a208ceab194e3972206c04100864d421fcc6610c810fa6037871e83bf1ed4365869f03be206c3ab88b70cda336a1ddc62306aa25ea164c65d01860ea410d94f101de4ff46d184c111a6237c02f8063219a43a42f9862d011e0eec0d3c1a705de0b221ddc3e903664f5c592883085df030c177437980860b2a177c1a3033e280a0aac15513550b2e316808f004201b44d587eb0fde41b447087f90596549a167c6d3009a1fb2162c06f25590a56aa880b92d1a372c9a2426f8f2a43e212ac3e72149087e52b84a116f107ee03787c9297507c60378e26839316bc5bb4125858e4242070ce6d05e6394a05cc06f2aa237ec6e592e280df1f2403780b92aa203846e5877881c301bc09280e121da2552070c0b90e1630e401f86b90d76339c3e48763199242f4aa8806f028642dc01c804d1c220382092c6230171038639a8118817302e42a580b90d76072411b86d301c20e6c14887632aa2494c483825b0dd61d1c0928ebb1d7a3a942e486731b62000447b87dd07fe4f34757412599be515461d84a10775038605c95510d76072411b890700de1ae43e480e1250e168c369872124a6375430483ff07ea000444c8ce10962316a05cc06f01722554070c6bb039208dc03787c902860d54aa890fd0ef102e635d81c9046e038435c87c901721d8c0928143216e0d54af89181052a46d468641c9807200f4092c06f12a9038603786b90d761f24aa880e10f4a1e7c6b38ce7024a5b5c9c4863b0822118a092c06f01c22abc09289550d721aec673826f03e22abc6b3805d0806103492981c906ae096c000889905d2338462d8e9f1d5e3b1c47441c9831e2cb2092c3510fcd0386092968101c104963e48dcb0069038603786b90d7652448d787910dba36f4070912d013a01cc89c8125023244944aa412588061034115858500010386043814300de01ec4aa406f81c201bc09284112d025b5a092c6b90d7601bc3b0876f0ee61f240928a0f0eee595c9de8860824b01bc07087730c720bba037c7610f921eac36d80e100de1dcc2ba844f2c5232e2070c0e1024a01bc3b986b90d7624942d281c90f1603545078b6519ce591431b8197081245c20e4c3fd27021072070c06f0ee60384000412580de1dbc3b986232cc903860a18eab19be12842bb8c3a80df03840fd953500de1aec2d2406f81c20ff43b990230d721aec0fd8ce71ace1dbc3e486eb2a6a2494b2285770aea049422b843f2582072410f8f7109b63dbc81284cb0c7201bc9c08d0e843f13c40158fad1e020274a4941c9a5823af47568eb11d0617441f08091085105fe09e8ebd1d5a52147584125800233841c78c5a81c315dc312821f028607ec16280e1024a1ae435d8d6719c22e3c09d8ce70ab61a8c3a3890702fe2d1c5a08e890b52267c3e188fd226905fe09d899c824b1dcc07082a9058a1ae435d81fb1ace0e240bf8e1f120e04942c29487013905fe0fd80e1058a18945c7821f0caa1dcc2ad82cf03920b140fd821f0c4a03841c482cf018604ec35c86bb1ace1dcc0bf837907f211c412a9487024a241c5dd4471920e2ec21fcc31f12390de606183a9171e07ec32a877310162044866904b055a17cc0798279047206e409282550366054461642cf971e1ae435d8ce71ace0b3caec8907174e05fe399924b02fd0b3e35c86bb19ce1dcc2ad859311ae203c0bf8a2d1442241c5cd4255868e50b446640e1858a18945c7813b043e1ae435d81fb19ce359c32a87730ab61a8c3a382cf071e0e2462d80e10b26) (q (ReplayFast.packedGroup 6 0x36c40749542808f475c305803b00d63de42fe829d05220f3c2e98d4325823664a34887d110e220483687fd11f2011c7298ea71d4a08c434384f5199a4e649cd8db121265224074859c808f0bac72c8d47037a3c5a01dd6271d7e011c2078e6d004600f4876954d04b609b401794af1eae3c2474e829f052205c417180431e563d0401d843d00023d24034403b8bb2103c7368f5700763cac3168f09008608b474e802322de3e4c85183d31f52044464b8d8f1f6e113c7a440af8002024eaa8808d8ce60152023cebf00f639b4011802f21da096c7dd95511f62011c02a81730dd2446c7c3808d1e1234ac0cb871f14960ffc7a4408d8bde010c6988616808f273cb3d8d2b1cda02347dd8fb11d7e02740218ddf0fd620ac9eb82ff2aa2015433980010126428c7d4804707fe3e1a049c08d013a15644e7955100aa4a9c035809307023ec47a086fb2c4e0a74b3d8d991cda0a440218f2b1bbe19b43f5906d10564e649eb836703d1024e17586f51e7102367808f311e1102262e68ef680d744444f989f71e8100de585830e805f0a74149808d021e02e43a382a100aa179481086c30d261a54017845d0202036422692bf06ca0b9c75688371d6100be8108037011a1794087829d01721b0c3498691022a1a549bf829300d6024c1508089005e114c00080af1d563d942708f60815f2db452d80ae822b15d46c2802e821f024c0468293006e0a740878115023a00042bc93f9024e17fc9bf4127ab561284671411d88ae043a08ac10f08ba0a748108b88821f045404681f301260a8402a85e5006e0a74810810f08a604747558f6509da3d8a08ec001015e1d544a78ab50cca03747094115811a4084224844d021f13e401740d981b23c72080cf331e6e139475340d99e46139475240af9d720b9c79d406b8172179403540938126089c04692530d81024e810829d011a117404990eb006e02bcaa686e726fe439c2eb826d09c6188c3d286950c9d02be810829d011a1174049947321d6179491788c100e61b9c13a90e70bae5b5c81c92ab04020c42049c08d006e40841118093010e5a0403b8b83016e3442049d0211a2e065a046d0212c4e408422e89588113266c36087cd244501ae87986c280b311fc68240559f5e0094735807b1eee015426b8242804b02240468025088e02bc7aa402580aa02342f28059004a3ee403593bb1eaa1bf47d7408d80b200947dc81151f790226a95805480d7009404e8f0700aa408474d8fb91eee436c04694b280b3015402c952b1e7d016602c8fbd01260b947aa4059804a3ee40358f7701263d5431a8f0728fa21fc3ee8263271e3e1402c805520423a6c01092c50b5621f483680390e6240dc04482911ed20b8479f811d0bee50a2044c0550bca408474d80391e52023c13e9109054e0d8c9d78885285211f4044409380d63ddc02a90211d36008401c80251f72024c7de91a11baa096ca498f0681273ebc03584ef1eed01ae02a90211d3600947dc80931eaa34ac2238f071f7a3ebc09f806a81270154a958f3f012602be02a8ded0bce0c6401c80251f5e02bc3609289255622549298e3d27c2435462040af9bda0c641f496d7009a4af4362824119962e1c51393e1248a1182049c2e51f7900ee18c802500ba015413b85a4804b00ec7bb860b012610147d78f85004a096c02a91a109de3ef2049c03b012611b48108054812700ec7d7805501264084233409380aa169c7bb403b8802102c7c28001007611742228e9b206e3e4401083ed01221fd4057403b881601547d7803b1f6a024cb56938b0fbd024e205800100aa3ebc04980d9020213ac7de40d98bb2047c205840100760364215842d1396136c9fd40938fbe3eba02ac0550126350c7dc4093899e538426790db0cc23ddc75e95e510fa06fc1e780551cd6008c049825b1b160184497858b1d3640dc79f84f70462043c7da87d7012210fc7c840938d46133c86d86611eee3af4af288870fe621f441581bf079e015418c8e6b0046360c2688f07045a010ca4993d7287602346ef848d0f7a0bfc36680c31d3605b40b781270e060a4c3eb89171e52024c0eb44d180aa133c86d86611eee3af4af288870ffa1fcc43e906d1cd6008c1348e2f1d36155c9e7806d09ee3e140038fb50aa231641538f6905221dcc79491c31f9e21342688f908aaf3af43308e6b02e63eba0dfc0551d7a155c2c58f3f037e3a6c14e82e71ed106fe3308e6b099e436c7bb8ebd2bca221c3fe85cb011e3ca41488805037e3da22e5cebd0cc241bc7354557899e436c330860b1eee39ac783809d2965133e02a8ebd0cc239ac6a184471a563ee47de8f070b9a3eba093c111021e3e9c8518f3e80ab3ebc32180551f0a10041ff8f551f721bf43308e6b032e3af40b881270e3e0fa40f98556824f19847358ebd149613b46da903680ab3af42e58e07024e3ee43308e6b008a0f9c0cb8ebd1eaa05c46ef87eb0fb2133c9c8909d0bd23c1c13683af00aa2b92267c5030a0a3e9c7aa8ebd099e155e1718f3e824f0f9c75e86611cd63d540b880230c161d4413193cf276e171c86d87eb1f7a1f649c988590a063e9c34993c52c524ef444981270aae41dc87e85d48cc301ec75e85cb1f5d190e7bb84f11d79190653684a117b1172e2788f768b4f13bc26b8fbd25023e9a012cfb91f5e3ddc01285a71f7a) (ReplayFast.packedGroup 6 0x5a0403d806f207205d6955942a80f701642f2968100f600c464996d721fa0bdc51e8ceb094200042038957257a17140a186930b36255204bc27504d601e404380590bca5a04018805d079638f40f280f7012e05c695e8a26812f1794ada9131198e2bbc06180971c46156c2cf8b90812f025c59940f783a20dc203bc6eb017205c202cc05900f6589a02cd52b0286063402c829104bd01660a1818d031201dc043952b005e01ec0189551054a28748eb814723da333c2a480f719b2046c2d8805902ea06543a389430f960a9c02a86030c9223d48368e911e2e3c641728f2a832b48943ce84ad0a1505d671e894902ea16b4b3a4059810e47b42d98031028e046c03b8a1d01ee475c0c681892a5601ec02c91c30876416cb72839f032a0dc202ccccf028e33bc02c955c835717f401d4171935a408c5b7416f805e119a09fc33920a500ce13480331d3d04ce20680c0824f21bc4318877100e234493782cb24550476866886302330de476a41158ab615f404992ce8203121455640e782760cc4295813281671eb41418f0c8107020c05985f5115a039c3e1810100de0a5405c87650eda0fa4843855b07022484305861f19f2321c91c944528222f043c4865d173e19341cd841f086e06ac5db41018bea13240418bcb016617d40738a75137a26fc3e188ad0b2e47941c091b3096622fc3a1932f1755039e4568bc7168e2f9c037829501721db41f4871d0702182c30f8dbd29e647745d3865b0c9a10b45e840b381061264b31858501d21dfc32080b317ce01bc14a80b90eda0fa438e861f0dae36f41d8822b081246d2059c4a114d229d405c83810a4e45da041c5f50106039c5e384a114d1020e2fa88ad0f6e1d1caa8810113122d1c4c58a4f167e02cc237805501060e048d98755117e1d0c34c932f1671020e59f8b47115a246404141018bea22b4375816b02021f84534810f022327f45e0410fa4da2364482904b0ada1edc32d80c526665114a36866f1fa202acab541018bea22b43a386eb02d629c45e3839323f202cc43b846f0cb6431411488a704b2020a073c3a3115a1edc24c85850efe1904074839323f221dc43790cd020229c407384b5240610ac99e8ba71762197406182ad02ae1b540f081d704f201245dd819d0e4a330a073ca71072647e443b886d103a21e41d187b71fc62f7c07384d524ba233caff850d084d040646d8527221903a65a384a1149d02ce05989fd168102ce3f089fd17a100d622684450aea10fc3b087690ee61dbc051803523ae02cc20a40a3814611342ba87690ee61dbc2eb80b3890e37fa051c06f040211342ba843f0ec21dcc3b780b30bca00c48f686c3054a01e434a863f104a0a3405140b3888a0812056c8e51d51013e12d809d009e12946464093a042554401c85e5015a01bc04987730ed2050c0a3820125560a942eb818b0f5e0acc00c4093815a01bc2f286c301aa024c5578419015a040401c8381028e554406a8dd50bca024c0748bbd115a042c92685bb216e167c3408aaf025a1a8c18c8447112602840878fff0166399a087d2ed2c31040601c80ad028e050c0c587af017a1a5408d8749021649342dd85e5216e167c0b58bbd143a4f8434885bf0d02554406a8dd5012603a40378aaf06320a94acb8779054e037c24b81190832111c3d9806f0e8e028438a80b31ffe04040108e951b922ada080cefb013a34243f587ef105623e40808f8327da3c12080c5c91bea41d477e40b39d2e3e347d980b31e0503a61ce95750f9a1a4430440ad840e4682049d1a1040e01bc8d085e5007255440a18a1d2a56051c93a82012556062c1a4834f02361ebc6f78b1f0e92434c0568bdb2b2d01a674a8e9909e23a3c2768e97012601a2011c02309c23a5a011c4e11f1a03a4011811100f604b4aa890d908d202441ea840b020234ac04e8f03045a2f4a080d55100aa3ecc2e48fab1ea21d441ff8f8081d301ec2708e6681b3023c2d140b1805e554402a86e91f763a64734802101623aec06c8fb303820734793829105e63d9a06cce69005e3a6406c844f130903660178e990042554402a86e901b102c6734802f1d320084aa880550dd202c4227898501b3111464f8f8e816337b47d28fbb09be3eca057cfbb0ea63d9a013c027015e009c22880550dd2114c22783ff087a273c0588f571e9e13ac7a840b181623a7474a84eb1d2d02c602a807b01b2098c01080b11f623eac7bf8f8b1cf6122488d862b0a0623ac49c888925aa348c29e93fb1f4102c60588f8709d63e0206cc9ef1cd902c60108750804f3d4c7dd802720424bf2013c07b1cd23d4c7d6871f1f763a64013844f130a33140cb952b05ca3cf2013cfbb1f5a13ac7d9401f80aa0e0401d94af0b9e1d4c1798e83003e3aec06c807b0162009c339800101d2192447d843d0ff61e0a074c62b087a3ac206cc03b05e60e04a57801f1d7601ac2c58e9f0bde0274960855901b102c602a803b00d6251c179858b1d063a7c013801f1d7617bc33980010162027422780d9a58a3ab2058c6b30075007e13990ed003d01a62278000808f01a4752401f8076350caa6801f008e323c15e91d71d5a394c7419469110e22043fe88f900d23a941488eab20d218ac75880d90162251ca2990e281b33ac4796949c80d351a444088f9110e1ff443e906d0b9e13d466693992736))))) (q (q (q (ReplayFast.packedGroup 6 0x292413981fb1482033451b81d10fc247940f48a4c83a3292413981fb1482033404a8a47146e126444c82b3149a02e41c091ef228621dc522886d03a209646d042b3aaa21d1c5048a290af23502139c1fb14821f1451b8095148e3354ab28877103a268a0fdc1fb260629220fdc095148e07ec526872b0f6e28dc0d282db104107ee929819504e5033604a8a47146e15842b38a4924a6293204aca3703f629343db809509320e540668a4919e622642158cdf0286071c0698771147e07441cb8a4522ee2902066c1fb149a025466f8143019a1dc20e3ccdf1ad5033624c81c6812b0bac5249303146e07ec526839505d629241598a3b0cba14f449d893d1482041c938922b29e621dc43786470c8a229c86688630ae2513c52180cd24f649fc20f809523fe49dc51f82c726d10bae0fd8a4d05d628dc3f08a4085d707ec5268a3719be050c1ca94cd1d560e5c51f41af8aea554425281ae85cf15d49299551093222640d7d2f7035d0ace1598a4d03f71ce4929955103f609ce1398a4a85970a048be42b3856629242b884af044e292cb7586ad146e15bc13c8281207e28fa159c58d0566494444c42b3946e1f845208a3724ca533451f4273949200d61398035054a14cc3df86b3146e0b6c569816f09425a1ca2a8e4f11b60c6419b90a103f24b4c14f8ac884e70a9429986b305ce0acc01a82a50a661acc51b968702de235ca2a891305422b2c16590cb211a0c641a182730e090b2eaa883991f9615d427d42b3806a0a9429982eb05de0b2c46f88790566432c56d895d12be0504a2a839724ca22a456442b38d6614cc17782cb11ae244c15082b311be21e410d86eb0d8200d409687bf1e8216a484682e31c920ee43828b1d0c2a0d0c57642ef854a28da175c2a50a661acc173d08905660c841d0891711b628dc165c5332d0d0ace1528aca806b1acc37580350d821e120b7c3330fa500d615285330dd600d42ad855d146e2b5439c9575159e05843e940358d6614cc15280350f7e164446b88b509fa244c15084b702862b2c8448ad31dda12e42ba8ad4806b0b6c3c284992aa214cc3df913507be050c776803502dd0a96299813d02863ada150c321074109f6062865b0f8a08641d1887710de21d440388a7120a19bc23d8fd100be17b43238645277e185c39388eb00921f6436783ee81971f0c32e80c303fe372426088070dfa242477240078436197448587c321c2513413e9239125a234c46c88db01960e1419390cd120a001a14fc65d109224242f9867d0472182c13bc03104ed0a4e1d496871b46235c46984431226414a13fc61105950916322827d0f8620a441387f30fca09149998781017e4f8a122d0e111b2241482588d31142086c05588dd2892472c9e7866e8487090c0c441cd825e502a065c65d11a6236446f90cd2096241443c85f311a219dc33d89510779031e061821d0cba288c0778d8727fa130446980210b9243340e690e88183018406040078f86197433b93fd0c221bcc1bb86290c9223d4836882b019609fc00380c70d2e3b52065c2ad0556032c122428d85020622145c39725e109f63068659283509d635686a684db1b34195826c84e718540fc426d8c2a1c1a07fc6290e561cbc848402991ae22ec07f83e70922123c05e879f005109ae1f992e884b3107c2a14243846617da0e0c4b9038106be21592070b5e15d49f581af09164f12103c06f0b5d08162a98ded08d507f61c080b92451069e50c8877114e1cf43158021282a37342f680450b92031443788630a2e441482f82cb029a233c94a408f8be6010c0478021034d07d60188e5a83d30e0405c41d19a4a07f48fe41c1916e231428a40b7816e10ba0d8c81b11921d5c48981b0837f49c443c83930f8a0e8c2b3925d09621c220d8c6730dfd06561ce80b8831300bc152417785223c620bac0eb02ee545494e893281ef2aac29e80a518f6128407b8c7f16f615b40ba82a70312314c868827920be0214994418982ea03dc63f8b7b00ea04f4a95877082eb03dc63f8aab014a31ec2508b7b24da236448288d5218e234c866856d0f8627b45098a11181a19740618631289a0ab49bd8021015218b40ba83630d32280c1c0813082eb303432e80f718fe2aac0528c7b09422dec93688d3219a15b43188a111426513401080a911b224143e1937b01860ab431682ef0c8e3b54021928510c6314c9b2827b03c103de5bd80a518f62aac25087c301ee06740da95af025304f480140f7814a31ec5558a1f240e107c634856b01090296555944f18d2025e24f89ea80f719742b6941080b34aac77186c08063017402c96810bca00c43e38143099501e60d8837e806304a403d86eb005e01642f2968100624e0469787c700f2025c81c8cc7079638f407b95b51d02347c5778691018602941cb9416814b1bac663805d0406000420386e3014a279407740a58dd60ce486f4097861e50ac01b81f503fa16e42df828b012e0292094c07b0dd6239c02c407b805e01642f296810062554403d9381010e01e413a8175031240e441d82a527fe05846b781291aba56ba0c4c0592d024e0413a83e903e505d62f28e3d08ca232c38b407b80b200c403d937e812f10d42e2407b80b21794b40808704d609d404b807b02ea40e4b6b83e90f9e2e120bac2f702e901ee04b827504d601e404380590bca) (ReplayFast.packedGroup 6 0x243a080c09718b601f4750916118f501f604b8aa918f6020c30a8c0b0cba01f411c82650be501f604b8aa900fa03ac080802f1d090406041809718162de45548c7b0f7a185462d9551047630d4b258c6f22c246fc48790cd21d209e40c4838104e501f608080971552020c63d861503ea04140c6807d1816044411c809d081e0354b1341118cba099c41a85f280fb06340c7807d16f21ef462d849924a23a8499f866901be328463a8c6f080632b48bc812e820b025c63d80830c2a39a46a78ca50202025c63d8e65237a0f8c20085f922c1040604b8aa90106061c58c806702d103b609c81cc812f12bc9298101012e0dcca2780ed2cc6044463b8c6d0d5a14a4082411181da28c42ad84af2cc6025c1b981010f6e020c0888b7516f61b2c29484b90c2a1ab445e411182021cac04184af012e0dcca2780ed2cc646ac3cb8c9d022104be365852904aa336a088c7b7154a2a9c5558a570d9614a412a86150d5a336a076c097289e0dcc23781010f6e020c0768111154a2a9c04a8aab0e5614ac0a988b914ae04dc2b282a31192203c0be831906524db2088c0830202025c2378373289e03b43db812f162e2c6c39588b902222b3a097c12f0106019c29588c6825f020c080809708de0dcca2780ed0f6e12bc6388b1518da5544113966100ce2dd40f782a300e600048de8ad9088a100424840ed8f6e1bac30a86ad2762077c0e08a05162a31b41098067068234ec39585630306245c4888139025e204c403886d11fe06043ab81e303b6053c07681850a8d070635686150f6e1b2c49b86ff162e243c2b181c083bf1bac9d88aa5154e077c04a42dfa3aa074a151c6a30e1d05a61b081f4812f025c080808302d2318c5b98aa30f6e0a8c6348615126e1b2c29486ad16261bfc51889170ae221b48e78c6485472dcc55184af0dd6598c0528b130c4a31920b4c9eb012e04043db84af0106127c52b8169014a2aac55396630e560694083882082d315bc55287b70c2a1b2c29486ad0dfe245c43691cf154e15c47d5409782021edc04b80a502d231dc5558b7b0e5608340884169812e029408087b7095e020cb3196610db6041c0f6852307ce05a439589eb0546127c0888b7285471cac08387b70222295a137c65b289241c444e4169954e319458b849f00ce4292052caeb0149025e137809708821e4c2b89551095e0a8c98d816907f60b7c21984311afe2d2405d846c812f2a9c04b8c6485bf554425785710882118c3c983e51c210a8e13781010546025c5458a5702021ab404186150f6e12bc19586cd2ae21c0448b88a705be28c44fc857107ce512455342df812e0252151cb7318ca30c42b8957114622c4a137c10105462dcc16f8c31061e57fc25b9571162609bc8d5430f98621b3437580830646185408087b71192244c8f442df854604045b98567034a422425b91b7118a247c29e8f0b05be051462583810d350a8e32d8101012e0a8c462891f24a633940a242a394ae040439580830c2a1bac3db95ff096e422454587a1074e1b3422c84d9089506c624f8000820312bc9298083155a06c451891ab2cc62df42ad85710f2a31fc63c81a5054631cc1b990f9262e31ac08084b707ce031444d91ca8547494c25782a302020002151d253095e020c0d8966318fe14a43658615146215c463c91ab0f2e1ecc5be8255121e571212ac4b90a5222dc462960b12620f9c20f848e8363494c55684af163a084c03381b118fe1f3cb30844116fa07b463c825518e614ac0a9867f03d212e43c3909684ab494c55683732d0631ac08082548363494c58e81b106e60a8a0efc6ad03bd0bde30f8e7919ce490a151caad282631aa0f4c153026e14ac0bd41b1963a2ab449b8c7281072cfc04181e913d62f1a041c08303d22f1c9298bcb0d5a0a8c5e287bd14d2127c5e0837317861b2c8e7852903610a8e0f48bc714d2513c04b8bc083d307a426e81e9070255441518188821b03940d9816d021a407a0f4c1e92aa206241518bb704f229a42508b3f25f615ac87088d310c648845e285751ec90a8e13c808314d20a045cf853305d507a653484a10436020c4d389a903d20e6c59f8bcb26ae15b4b80864719761c9c4fe8bc1048a02120f4cbb70106535459f410f87020a3426e408383aa020c0878bcb0f9201bcaa885ae821f29a40878bc709421edc041853d167e49b42b688d311b22284825890513fa2f040428fd1288a51249b092d50c8e225c3ee93cc821f0754575808381062b8c53481e9178e12845e287c312da2354863810f167d07a659f8bc524a62f2c39587b714d2020c571821302230694410410f81062b8c0ea836d054607a45e54083967e29a418784a102220bdc5e181d501060d345d68157074e0c3caa88a690942086c3e1816b018a043c5e587c9040e2f142939060861f0c3c0ea42f783aa0bdc187c5f5178d0bde0ea899107ce29a42c687c3043612841f98bc1018a196ca36855b052a1322179c2ef0cf61724a1d8d770c2d0bbe3c686590fb50baeaa29686858f129436842b3828604f43b8420b841a082c04a4273827a1acc428870484b30d0ca6e41fb829a161a01bd34127fe332c01b41d1866a285a066c4a1262101fe21583f3045651d4b7a848f098613146b384cd00fe537a04ac0cd24a629340fd8a41020e0254523872b146e06943e28820819b)) (q (ReplayFast.packedGroup 6 0x2a8a07bc0ed00ea008429e8003010603ac00087c30436166493380f7094a301203ac0030f8603b405f80210a7a494403a80f716e501d603a80bf0152494407680eb012e22b4010853d00061f0c04180ff18d6196c99182991b0e18ac96a861320b903fe92880030f86025c456859911b2241446a88ff218e03b404180bf00c215b40728d8717c2511432c89ff1402037c4918657211e04c4355916c81cb01f402e80830c16098c7a7834d1bc641046c540bf812e22b4001808314ae33b49288c5b1546196c14c80bf283501d69288097115a0a9c076853d00061f0c0418c5b0b32234c45080ff00ce03945678b1d162648342b682992892107c82f92d5288a434444b8b07111601d491f895b272503fe04b8c5b01da000c0418aad14ae33b404a8aa30cb6506c13189c081ef086c32d9323053227d496a40f1a4a22dca076c0311cc902fe3078aad0c8e0a9c88688d710aa253405f8a9500ea339415e86b7027a0bea05fd0d11a6e02fc58240df870251bcb2d40bf8d5220fa001c097017e2504554807d2aa2037c63380c5000631f405c87c900de0a541cd8c51074a068c56f8817114206cca24814b0b5e0f9cb418c750a3631ba001c0df017e025c04180f101da30d418e800281db03c407680bf072a025c06f8c6718b62504554807d01061b7407b9257243605748c380ff0c16098c38f91270d46200c42a813d1da103fe36e921b047248dc15e87b70cb6250455495511892227420f89091202201c86688630cde36ac9b4805d181631444bd874305a20bda07bc6dd18de1edc633865b18b62aa40fa80311e9e019c58c921b032e43bc0ae918712f6182c30f8619189209bc44e841f0a0a242431d886d2bfe31d2078c0ed017e0e5404b80df18ce316c4a08aa900fa020c078931b211a0f9c15e826f28924294305826311461c7c42a94aa81e3140c076807d012e2aa406f8c6718b61bac0418c35063a07d40188f4f00ce14ec58c88c31322065c44183e720820134137947d1cdd03b604b80df18ce316c05f8aa900fa020c18c80ed16320d34001899107ce41046c5826e800730d41d38aa90f6e319c062865b18b625045068a0b18de2ea40ab83010006314407880f710be217442d88a703ae24140ec81a503423f4433e87290c8e49da07bc157074e1edc633865b18b611cc9828a9118160af41f58075185d03c60ab83a71552319c062865b18b6449c6f888030ffe302c42d81b300920a045f4930481db0c6404b8aa901be319c0628c5b017e2504041816b00ce04d43998357214a200c1f3880f263605e40a98c6e81bf02fc04b8aa90106037c58c9257131a019c0fa835701da31f49148411073e592c637815303a6203486388b306da31d461f92010d0a12dc2ad95c681db037c04b92571552020c58c806703ea0d5c05f807d01720e6c628964b052a31bc56f815305bd037e05f809700fa020c3bf8c6f01be31f405c8925052a0e6c61a8c51063a32d456f40df80fa025c0fe80bf0f6e1dfc4a0955101a61adc09e8c5113b631d4252920108560ff423380dd196248fc05b80bb052e38cc00e40bf812e2de203ec097017e2de404b80bf18f61ef40418615155201f406f8b1901da45840b48c672396240c4848913114e51241f3931b262e58e436494a081db02fc04b808318f6185403e80ed18de03dc078899917c2302c07f891710da15949288c7481ff025c05f808318f601f40768c6f01e2265c32c8657298e1b2c3de8615141a282c13a86fe81e31ef430a80f081ef1ef430a8c67239603c6481891302f903b605f809718f62aa404180ed1206242448988a704da30d4b25931b256e319a076c0bf012e31ec041807d239627f463340df812e02fc63d808300fa05ac4fe812e817f01f404180df017e18541a086b32a7d02fe03e80df042e025c0b594b929e2236482588d7101e020c07b8a1114262aac0608c7700ce1ccc2ae80f103c602fc4f080ed02f5037e3e1807d010604e40a780f71422284c55589ed18ee157487088d324ce22844628c0d01be184c3078117030231c425c85270a220f9c07f8c690efa107c4988b7a81ff12e42ae90e111b2412c060890511a623143e1912726c202147e88065012203fc2b285450352502a0c0caab2c964c6c95b8c68822f020c03e8139029e27b43e18aab01ee31dc2ae90e124ce303406f860f0c26236448288d31142235c45d8a13142230dc1d3818318e2057c0b48c690cb651241f385231fa203fc3ad40df955603dc63b855d21c2236448288d3118a235c45d944517c231a406f8181186e045c63881838a4e16f208bd2df04d6045c25b8540830303dc63b964b18e215945bd414f829e06042b58a56830305a4551865b0a66020c30a807d0b0105f619b91be82d301f44fe414f810601f410d86150a665a1c8e98d872d12236432b86590d5a1ac43528905298e053c84889fd13fd053e4fe8a00827301f404b808329722c6c04a896f12e25a1c30a88d91b0e5a2448286570cb21a9435686b12122531a097caa91632504c63341118c160f9c02e8518820b1854a08878d191101f6041807d09422aac30a81051ff6295a082c07d09422aac19b808280fb025c0418c7b066e01f2080c0311e4901f604b8b7918f6020c30a8c5b00fa3a8463786cb020a040438341058932025c62d8ea118de494463a866904aa) (q (ReplayFast.packedGroup 6 0x20ca02bc5db236a065c02b82231a91015e24c807d082a12ec02b80830bf6554405f8e7d053a119c3688487073a2c7c3b6902f111a0a444a9405784b6126403e84150bf655440cb812d070205ac02b408380fa126425d825b082a17ecaa88197025a46d41c0816b0106015e02b84e918b62acc67088ad1cb656b443b881d016a156c05fc29d08d902d60e581cf034203ac0108d52810710b4648407d88160004207840b0802064405a90ed0c46020c71e8397017e066c1e8898708920ebc060807d04060964595946512720252060c19b07a238f46f693ff1b42079459582031e9d02fe8da8c8104423532041d0ed0c4602d40c884010816103c0418c811bda4ba405f80c11e9e2adc14e91028183103c2058191010643b464080bf000246d4311840109d2223424a87a527e502fe50e9462810743b43118401081602fc66a8001093e128424e8083292902fe05a829d0322102c207814300f902d661e802f0322102c20780bf24a638f462b80b50a9e2e2ca329103146a52e41c78160816b176405f955118ae187458f80b524a600f40c48401081637b470e87b1104a03043508479000103060c8803d1c3a4abc12f40bf807a064436080bf1c3a097a05fc1910d8252ba04bd27110ee21b440e83930ade1cac26a857309ce15ea041c417088a124424781ef26e502060cb893916623ae41718f3a80473e840118eb680fb3d3c72d8ea902e6440c04a4075981630944528c1a80e338ec35f406584fa5052028c6c11ead009665f80038006019403e802500a201c403a855d21c2234c46288a10a4e086c3e1808116ea1d9c6394081a9fe26443bf84b707ce512463595ff16e501d60018065012e01f4012805100e2157487088d3118a228429a84a10d0a2c7456789fd2bfe4eac25b944907ce048a038c00300ca128410d80510f86009403e807116fa14d42b58527163a165c63980bf11a6264448d8c6a80e3000c0328051004a01f404191c511a62364450904b00e2149c05f80c900ea2dcc0608b7480eb149c8e288d5218e234c450808100ea0392064cc6518da0306064944880eb149c2b484a1238a236448280752096235486388d31142235c45a821b0f86499c07894ff132212dc1f39449180a27fc06f80c10f122f8439487270d6e04f433d860f09fe33040e740f18942086c6318c07224e5124b5c8111059503b61f3860b0a3102fe00180bf00c902062b4821b071a0202072cd0b189a03261f3899081831adc98c40818e5a012c279931880e300940018065094227f49d5865b0ad20a6c0018065043612843e1859711a6228404180c1012e0094342850313fa4eac39e9361288a512496a860f20d60fba032c025000601942938aa480cb01f4001802500ca014455687c3012e020c29a80950efe264462d8aa307ce196c2b4894b129a22b452b96b523925874a3688d30c8e191430781dd0192228423b932b0fca209c393882080cb295c0018051155a025c4a0806526c6234c450872b0f86534425b88db0abe009404189fd1546196ca0d8071154a18146c540718a0a141c23d81e700e1019604b807d00060144556802518b614d404080e480a30094001807d012e02e40288a5707362a540d1806518b614d429380e5812a1dfc55240658f8602e41c0812880a301f4001805100de1f24aa881c909421f0c030c0b9070201bc3e485af07361534094405180fa009400180970a7a22b4b2c80b907360e0429a90e111a6235443190c7266a03c2012c00300fa025c01288ad00a2316c10f81af094202e41c08aa70f86532c8ab4051812e009403e80b9115a000c0288a5729e20e6c46a861b1529014604b802500fa02e4456800300a2020c07280610ac2164c46a90c701d9018629e80b907022654b4380ef09820e6c469806500c22d9cb2c8863118a54cc91084bd0ee903c65b38acf214e24945b040e580fa000c012805113fa0392076c3812669039606280b907022dcc3e1813d09a50146012807d00de1f24aa8805101ca03142d78c6481cb014403e8025012e22b403787c90006554404180ed0b5e02e41c08b7718ca1f0cb439267073624944cf88d3189e1534619905f10c655ea028c02500fa000caa8808300a20394076c1f1162e019c07740e580de1f242d780b92d0e0e6c3bf892511ae313c63689451865014603e80250006554404180c301ca07c46048925260e0a54a01843f00a103960f1806f0f9216bc58b87c300ce0cd49274025812e000c0128ecd0af23eaa045cca9274901d630986470cf1009603a8a5700ea009400187c3012e086c045821f0b3223648258ee901862d42045c00300ea009426080c501e101d60128003010601d45568117098203149288c6a80eb025c4a0802500061f0c041910d00ea4ccc04580e518b6499c60240e5800602fe25089fc8117000c0128075266615b404b92510f86316c06f878103ba022a03ac0030ada025c4a08025221a235486392e501da1f0c54a80bf0006443446b88b5012e250407f8c5b0856281a012c0ed00061f0c04b9551004201d401280f71282039407f8c5b093610acb4a8f8a81cb000c0418075022e03dc07687c301d60004252808300ce000c886856d012e25049338c0515e60394a2241178f862ab46079687094233ea07bc0f714ad03fe53d865d0006020c00085992bfa12944698261230a) (ReplayFast.packedGroup 6 0x52b43cd8aee8117022c05b8067043603043df8053138e27245798539294a235c4078b51142a192cb77814d0d663fec2b587590c2244d40048887121903065ad87c30116303457d80b7002202fc3cd8bf31fe6527a045c08b16b635b457d408b80ce022c29c833f0fa502de25080668147014c0338017181e0246299816e80a7005c029809115fa2d7400880bf0516300c1a7937107025352048c067002e014c25087bf0436004405f8539294a235c048834313aa2fd2048c53902c5014e00880bf073a1b84029808b854a2b22031c3892441014e00880bf073a1b843cd8aef0f7e019c10d80172aa214e4029813502861acc2b58ffb251600ec89a860b00c63ae405183df02fd014e0298b4c80cf005c5428a8700ce29ecab18a5080cf1acc29987bd002202fc1ce80670f364bc453b8095215656ca00bc017150a022c53d80670a7e0502045c0670f72004405f8a510116025414580d314f1022eb808a5080cf0844528401780ce2d6c05b84a1131e086c06088d311b22284462904b120a03243568569002e00042528b530cde4d84a24873d0042024404540c989421ee433e89fd26e903062508011017e52942968ac90f822d5205bcb510746128410d87b90a661ab44c1856907ba30ac00b968911a61bcc3a6866d0091019e03396b7181a12844e4856d138e086c3a383952e021abc9ab8cbb005a191c3938245010a3014252842b0d824022033c56d002202fc87096c311aa431c0338c01072e0a2c57d836d172630849ff914c80cf0a9410d856d09420e5465d872726ae191cb8096c300ce270c4e28245000202142528bf880cf004414580be805b0334604401184b6030405f80b700ba0044b2f802d013a42a48c7402d81824fdc05f807d232e020c4f890a90d11004605b80c1017e03240168397002203fc07080c121d6356405f80670552288455f40118182554405f87cd084238f47e5873b00222f22033c2db017e15b4033809515f612843578104805b02fc06080c901aa03fc9298195073a356407090ab02863aac1c4802d1801035605f80c1019203843db820b01aa2a4c033c20b017e03040338135150a214cb808a811db6356207fca8700ce2bf2070ca5100ce2b2206ac0c12606356405f856d01aa019c4e0852f14f229fcae784a314ed035608b809481930c6419a8337079638f404a8af915fa2b2457d84a1299a12a41cb8af0816f030405f80b701920e741cb80d501c203fc19a809515fa2b2408bd6c315e103fe0608073017e396c1a3918f013a353c8d3808281c301cc05f80e1066e03fc30a855481ff396c03e8d4f1de5035606080c9072e0e7405b80bf04424fdc01880e1066e396c1a280d51cda18543578e6917ea300c16082bf207a3962070ca8510322d6a064c0c12aa2015405f80c927ee4dc48c6834501aa00c472e8e6d01c21d4c6148615253239a206ac0d52262094a064c073022d02de06080c921d602dc541820d16b10326060839d072e032407f4117a1560942088c6c12c4d03fe06080bf184e2d6407f8c2523d6185419b86af022201cc1a281f4822339a46a78e6c81ff2ffc06080bf27ee1f9c57c8335026a396c4b98347263a2fc415f8e58816f030487580b70fce065455d40b7818243ac54195510312015405f8c250c2a149460980ff15f201cc2aa83411cba01f46a78ca5016e39b414787530ca6309a07fd0eb26e246345ac8c27072a1abc7b380d51ed5037e05c838128cd030606480ff16b203040398af91ab204dc12840c181fe03245ac80031506086406f87c5017e0cbc1de887310b604f4088834d17e2045c04e807d0181045e11c94b526be264460d411180563aa48d0871e81ff037c00180bf01fe0cbc5288cbd25ea149c29a849b14fe02543bf8a7c81ff037c00180bf09420cbc97a892d0ab615a414a8b5c81bf037c01280bf000603fc54284a125ea2d6a07fc33d01ef14cc3e98cbd14a1037e00187c5019202fc5418c250432185419e8d5b282a21cc6098913237e306c072807301be2be2072c4a507e608aca3a92df087209ac0af86c90c722d2464186a32c4d037e1b0833a819312bc05f80c92cc6089c03980df01ca03c603e80d51de5039604e94b50a31037e3e7802b1b6643f46db40c9a1da12bc08040c181aa469cb1340bf9672030400180bf26062e9a060c0bf174e27ac05f8ba724a62eac938887710da298c24f8ba106e6513c5d191cf174902fe53184a1017e000c59c89290ad62ce205fc0bf15ba298c250821b0f862ce42b5859711aa431c46b8913116a1634476813d173a346c59b8397014e02ac05481d50a661accb4482a10a0213f43088b9b07be0f8425b83c7058e2eac3608ba11e3e0e543ae8429133d02fe53184a104361f0c59c856b0b2e235486388d7122655440b581370a6a050c4768b9d072e2e4c5d580b90732194c0ea81d10aea1a8c27d83cd2a7a04fc0a58ba30d92148205ac65b113900ae01895391272188ca9c8083016a187c7e18197012a01bc30c955100fa182c8e08d21283e4af43498655017e126420284a500561b8c25f889d1212229c060846b0ab650445918b290c421474062847b0a0a08941718ed6818301f421f8954817f000420a8467090e226205ac61f0c4608dc0068fc30e221864aa8807d088212bc49f8d21082a121ca35408380fa589a02bc0570206)))) (q (q (ReplayFast.packedGroup 6 0x2b24a56809515f603046ad8af910e2494c47f8afd0d5e25e457b84af289e15c49188af480eb01d4929958f01aa039c929958f14a22d743578a310ab615c43848b5681cf1f1403a92532b1e035419983b710ee207407383ab1346308a073c07524a6563c06a87c506660edc43888ff0d5e25e407383ab1501039e3e28333076e21c447f86af12f2039c43a890510ee229c1d58011017e304424f9449016a021c0768a3081cf513c54088a506e6306206ad253001200445428b5b1852086406a8c15289e025c61040d58f8a59c443a890510ee229c4038219093e08a48629449224e052405a4075801201d4068cc2500ce004a03ac075066603da03ac333076622b43e283a300222a0c4e989d116b228641c7887310de21c442a88ff01a2309c3578979183e01fc06a807518264f2486280a90156043417e407587662a0c0048011017e129403a407f87662a0c0048011017e126424f8c1300eb01fc03a40d583ba1abc1998a1910e621541c787c51b9206dc17e40d18e8e2d64541833301a2076c0d29295183e06bc60940d196b20e3c00880bf010e0ecc06a8091073639743a383331506286443b881d13a2274c456804101a2304a020ca1910e62154437838f0746431494a80a90156043402082f5022626aa06ac74706662a0c50c886f10c621dc4538807103a2d641c783b313a2274c456801101aa304c24f8229218a1cf4a249127282a069c31585ed0c2204941b440d596b203460d780cf9346307a066c013184d030604580128013002405c80cd0182563c91c85690ad62d72066c0c10432002405c8011017e188c3e280cd06aa021c369897b059e04b41f38499095e309c5ac839324e215bc4118f670b8221dc0ee84a50cda229c23d8c12819b033457c87cf001202e457e80c104321104564809715ed033600480b90276033c0668c26819f03041988a1910e62154073813b001202e40678c1d0722553a067c011017e223c3e780c10662286443a890510ee229c439885b10de04ec00480b90c461f141d18d2906e6162406785c72b2a33fc39280cd13be27745fa8c170d1a3f44a24873d060e01242f895b6819b0e446b540c1801202e454380cd150629441c987e10182071a066c00901722a1c35b8011017e223c53b831b0f9e002405c8a8714a21f14ab2887111fe25e406640098012035454180d1150e1adc3e783810f8a2944107813d13b603362208a808013035406880ff07021f14b38887111fe004405f80090d6e4d0c10c87cf111e03342208b570f9e46ac257844101aa034407f87c5070259c4439880f0432004405f8623012e2bdc09b832502a205e465b805d183251cc2c48dc12ab503365a68441012e2fba004c0d50f8a0e04b388877114e004405f800917e20d2c0668af906622242066c6dd002202fc1a5824d0c46021c127815d07760b3c1ff91071a4a0f9ca248c128013035406880ff0702004405f86230dd60bfc0048355010e0332004cb590ade27444e987c52ce221d44828877103a21cc42d880f0432004457c81371956227c1928151122a05e405480ab033e05d402f800905de1f8c47991dd10620bca068d551002202fc929806f01a226ec4718bf115f22d641ed809081ff1f141c0967110ee207406a8c270f9e2d7411384412356156c6118afd01c304dc2b940d58702004405f86232aa2035491c855b0ad215ac31b8b5c81ab004405f80d5150e01bc4dd8a511ada025206ac21d0702004405f87c50e8e02dc5288d6d027a1adc04a89db010e1b4c54082cf249a19c2066c97b275e09da05bc0b70122028c6078b5d150e0e14a3340b78026028c04880cd016e5b0c5a840b78ad202da066c0a3012229ec52894cd018245ec04a40c1802202fc1aa84991a6902de1c392388147024406080cd27ee030405b80d50027028c00940d5802202fc04880c1019a48f43d99259016e309c5418b59041a034a066c0b715fa02549818af92d862b2205bd253016e2be40ca80d48183024406080cd01be03846148c27150e084c00880bf16ba0f2c0d1834317ea0afc1f880c5033612ac60b40e18182033406f8091002202fc9299551184a1e6c1ce8bf103120afc5ac827924820e249ac836881bf004405f9303120e309a066c16b019a0356029808b002503360ca8011017e124c0608091019a23548638b5d0ad635c2066ca87183a14bcb4340c181224c0c5c780c1154103261a18162818302443db80d281232d3c04880cd15e1024653c8091180603245fb820d018230040518bff012e0eac5fe40cd8122300c0648bf7018255f460040c98182300404880a317fe300c3de8011017e496457883cb06861abc3d38bea812303046008a7924a62ffc029809117ed030606680c90182300a064cb4f002202fc48380c8819b494c9818c03169e29e45fb87cf0432110404b8bfc81932fdc53c925301be2ffa060ca7917fe12840608bf707221eea060cb4f17fe030453c84a1043655443db89c5138615b473a88d711aa4fdc40790c715e24c9c0988135136e076c06480a7063e2facb1993ff019a2fec297817b0012527402a8eb9110e113ca348eac819b004424980be819329e42508011017e0f642498bfa81830e545a74013802e30a2006c00d00260a1c94b406780ce03046068b5b0ad60e3c91c40c1811602de00885a1017d022e00880bf0116) (q (ReplayFast.packedGroup 6 0x1b3442088d3219a07840248a670e560e5c53793f9036a09e4156927b017a29ac45884a5085629b44b3802880a7014c32e80c3094201842b6926d299a0a6ca26863111a61914055804300da43343f594e50559018625080c3045a08443e1865d075226fc5da86cd047e08f402e88d311b243344318049209624141568be103fe03d413f937a80bb132487040538422197402980c3094217cc4228849219a216c46d880712025a1c93681ff01ea3b9437e86f1137e26f45da80a901560c24099815480a71f0c32e83a914ea2ecc53286cd1082234c86681e100920aac533872b04f20e5c9fc8a6e806b0d1401680090cba08849fb9371129242e40ea8397057a1e5496d921b047200d45278b430be6479c29640358cba084401a8a75177e2f7406181a308b614b201ac2110cba15b442088d3219a218c2f9936914cd00b6004865d07522d1c5f387b7005a0d149fb9371129207541cb82bd177642bc96d936917b2219436580f8805b2ec45f38c55005a0e5c59b81d5200a00d43958bdf229a4f74313843f08561b042c28fdc806b1b345f387b714e219741d4845f0092211c48f90e9222609e49fc95d0805b4fdc8fd4019acbe0032008c11921d100369818009012a030c0068ae912c6259432e82db094200440ca81d51fc228e4b4380ef09820bac92a85c90c1a04744694011801a02549818ae9094200441cb8e24802300349818009012a2ba4250896512c6459c4278e24801b4c0c00680111336006459a8b330d5e1b040a1803a8033002404a9551031209e4874884911b6266c87080351c2d00460049303001a554404a805507020e5c008801909420004252802d15b62b4456686470e5a15a4250865d01865134a0886312b7e32ec965402d812a12843e1802d1622068c094402d812a128432e80c30c8a49b42b694cd11a62354a26863112d225ac86690c7015202ac5f240198022025432e80c307522cd456b8b0d0f6e1cb40d180191daa08e4016886910ca2bfc07c814b0d920c145818343062900b61b5936716060af41a181e48033068c39688491086211c57f886501fa052c1b593670d922c0c15e8343062500462c18094801b4c0caa8839d031209e4b5e83190f36065404a800921d2015442288431226219400684a105ce023433a8b3316062b5c59786cd00c61c043d18b0c801b4c0caa8839d031209e4004809521d2212440388db108a216c1eb82092d7a0c643cd81950f9a030c07980f5001a43842ad9222801b008404a898112fe2ccc5818ad70d9a04cc5128d268013003400492f301450026004800d00222d449298c0f0f6e00645798537014a302435b870e8033002453d800d16a20834257801924a6303c51896630ae230344298c088023003400484af14f600441b981b1180900460048b510012301c00684af24a6303c3db8a7b041a0044579802d181215c4b6d953d181900b6004800d24a6303c2b78c070032473c25c88c90d6e543a008c009001a494c6078011017e28c49a0857117da30248e780990b790066004813d16a1005e257915e80273d3c0b981f4801b002402e800d0702006400b8c0d00260e6c5a894d50121005e0048019002202fc00b8355005a0b14607402d80ba002400c8a7b09422d4493688d31142004405f801706aa188c043897b059e0f9c25294491809005e0048019005a303c02e8a7b0942003405b8b5124da235447f88d7116a21544078381142a2bcc4db856d06c614d435b83c90ebe28b451585010e4e005a016c05d0012006453d84a10f8655440308b50803301940064017a8d221f417d810922c9003602e800d0e8e02dc00b9551002202fc01686dd06960062016c05d001a005c00880bf13360174006802d00122bcc5f6831f2ab100b602e800d002e1d1c0049023016e2d44029800914f612841ca86b7027a00b4755914d27ba189c819843f1fb9014e006805d002e004405f83550e8e02dcaa886dd0033093439f8242801b002400680a300ba303c05c8067012245ac5a8400d8012014c607805d0172022c00880bf0012019c29986b314f65a1c46b891305422fb40069551049e0d240c48289046a006416e90be80a7004405f899b00ba014c068405daaa2002400880bf1816028c03a805d01be033406886e11f961ef457c86a30a6e2d643d380c917e1017603a80091816028c5418011017e0a2c02e899b15f20d0c0688213027649a45f840758012302c032c3970145017600880bf0012302c051828b15f20e5caa88189050e5af41e183c516b2309c0f5879317260dec01c92ff0a2500260048075066208542e1887310ee244c40388a700ca01fc92980c114a22d6c5ae95510a622d541b98b53093e431439e9449224e5054053841f07ce017430584af0a3211a2060c07f24a6563a03fc065001201d40b580c116b10196032800900ea05ac06083310b8621dc40e80cf0012019406a80cd00ea05ac06080d1139a274454183310b8621dc4538807042a1f141d981af00fe152c60993c912c233dc94a80e72891035600480752afa0342032c00900ea0cc42e18877103a004492980d5150a275c4ec8c2906da3084a278c15093e019206ad25300ea0e3c19885c310ee229c4038215139a035454389dd183a0dcc60b849f218a4a54a249127282a039e05480ab03f50356abe807580121f141d98075020e) (ReplayFast.packedGroup 6 0x6e49ff8eaa80bb00a402880532aa2334400d802d000212945e880c5099249945dd838d0346334402e81d5026a108caa187a9176101769328bbb19a204d4181401ba4da15b4a6688d311b22284462904b00ba002493280550002269432384a517724ccca228085289219bc01080a9003617b447597010c2d017693688d9120a412c46990cd0ada1edc32e807b0c6207fc06190e926f60abc2e485ef273220e441687dd27ae185c19686cd0a720a4a029d30300a300b44f3806300ba01440298029000600b40328067042a47dc43a890510ee21b443988bb10de1f3c3e283a3044e11042ad8b450e561c2492e871900ea127c5a084a706e6107c9518b4280eb02d433e8b410f1a0dcc34f8b4280cf00a4016800300a2014c02e806500c61f3c11384af0882156c000821523ee21dc40e8873101e127c0338b0f179d019e10a84a706e6107c5048bd72a2a03ac0f44065969608548fb8877103a1f3c0334063805a279c02e805100a61f3c0148003042a00b48fb8877103a018c0328067844e11042ad80e117c501960318009000608548fb886f219a43a41178877103a21cc407865d0f9e5544257844100aa0004316849f00ca26c45e7889f19560dcc04781e917ad019643b881d06d9018e3e780031696089c220855b168a1adc384405d80a2014c3e78029000608540168a4f14ea000c220809714dd014e029802d14ea00a400181d52afa293a029c1d50052000c3198877114e21cc4898051005a014c5a586ad0a6e484c4048b4316760dcc98d92b71681014e0ea8029000655f40ea8029000618cc43b88a700a200b467e853706e60d7c5ea92b726350146016802900a22f9c0018b4724e221dc40e8393249204d41b68bdf00a6050c539405390de4334439885514e2010482d82bd0d6e0be2028c0030662000c10a961910ee236c02e859514e9010613c828121d20022016c02924a600b4001833100a20d84020889080a3000c19887c524a63344028961910ee236c6b680e912d901463e492532aa2081c0018b47076a2f7a020c029005a000c19881f5008205cc09a87d3149d0106016802900060cc4455402da4a600b40148cd1168e04d40ca839d2a5a075471e90e503da01042ba81430d6654f47558ebf17b20e24b4b8bbb09f61482020d2531c7a0e74aa88399145e2eec0498abc806b293c4c5898901d20b22016c39d005202e40ea8539028607e475b402980522ba401681d5054a2b1a016c02d001a02540148ae9094249940ca8e24805b000c0168381006a02e431e403583aa00b4001802915d202541c7969b02dd00b6001809500522ba4250960f23ca156c01682951fc100b60148ae9012a128400191e50ad22bb2014c09524a62bb401493030f9e000c10c8ac70882025c5734029a60607549298aed2aa2445c357836124a63d5c257919725f1002e12d81950fa20e5c85c809d03da07bc1488029057218043318e1b0bca4dfc00581f321aa095a014c7d1231e15fc816963280331264a4e8e52802308cc12d816b044248f400686c71b35001e003800d03aa000c00c80110b1a00a401684af0002127c5ea852906e62f72016c9eb0432127c01681bf16820dcc2948b42805b1264b5685710a522f3c1b98bd6802300640ea8533001a22b400c80072aa201540ea8003001200a45f389b3136a2d1c1c9802d09321614008843906dd0066003800d13ce0034001955100aa001c004801900521f1432e967110de43342f9803517ce191c8768f71006211d47324035aaa212bc8af807d020100a60ea800319d229d45388a4f23f228c4438857111fe051453740198006163400c8c2b1766450a00cc38119d2062413c82ea800f00340048019093200a4aa881d5094a001c2999253115a015400189b3136a2d1c1c7802d81861f14a7996710dfa172430693370dee3f340218126800f030c92988ad0e8e000c3e281d5000e26cc4da8b4717a200b47b1839b190a2eec7e681a3008100b61c78002800f031c00380cb038a583a014d25303aa000c5389563149d006692988ad2aa200042c280e9035e075400180112ac629c2008c00100aa19cc2c281d50006128400888a517b100460018f0b2afe0392006d30300120034110801127ee0a2c3e0808707ae42a400c8ac1018619740168b971936311c6518c5f041a00a2016c22107ae4fdc145808721522b0491e87b30f8200b462e8c45172a326439681a3041a4a6a016d3f7051608841eb808721522b0491e87b3069e1abc5b1820d01a630b419080508053068c15f8321135d00669fb828b04420f5c00c8211010e42a491e87b325e21f041a7955100521cdc016808d006a034c54f403584420f5c9fb808721524bc439b87c10d5e2a3449a402d8422533454f8a9915120c84a46402984220ea406184a1053e236c40390e103fe06ec0cc814b03ad006604390a9247a1ecc97887c1069e00a42508019053e2e645c688db0a5900a639b8a5f14a6382452a4019a47a1ecc1a784a1053e236c8e24011801a4c0c0048019005a1f0c01a8029149e03a45a5898b13122cec10d805303aa004459e839700c3132434c40118d9a086c32e80c30f860ea439681e108be0fac21280fb0ffe211c308860d10d607fc00880f480a74fdc0064029a606003400c8035005a00249fb82110f86197411083a903aa014c53a8bb314ca))) (q (ReplayFast.packedGroup 6 0x141b080172aa20154374803b003e00cc00380630dea515a03ac0170221001e01780311afa3d9c148800680674b040188e531d763a0c756803328d100b63599456802f5544002801724a60d6c0a1802d007f018c75b402d965634e468c802c802f00140a19551000a1b0401d80211d6e005c03140218d8213cc4ac844f1589001e7ba8e991d7639a40de8f26800b001400381f5046608d4018825b005e05ac7458021007e3d3c8da952b143a42dc0a38d491e5e042c08f822304623d341ea8075040249d42da8ab7220e02a488183ff1bb226aa03acf57004e1be201fc007004700c40cb4007aaa201540028233046a00c40038093031600fca5e80011b5a051c011867300bd008ea9595510002024c02a80310522033407a83f5035a0e7c3a38022807f5544003818b000a09a411982350062096c0b58499007e10641f3808b01b6129425788ad028e54ac6a480f50236047c05e80e501820384b728b6d1a7a1f0c08a807526d6310a045c031000a08d41348007012600fc0c58291019a01666a4848301e900fe0c58093005e55441ff844f007e06243bd809f03ee1294257843d040a54ac07a894f01c23d9201fc09303160a4406684a501e9001e0028269046a00c4017921d21ea001ca5e8dad007e00d4360925300b24aac99c96e51a7a1d240b285b50386143a02cc02f2aa20a4473e876b0136318406b848708d100feaa8800700020014a5e8055006200ec35b80238ce602c2003c03121ea48740028269046608d412d816b2aa2001c20c84af2c4e1b0495586c3170e4ce434990f90e9204ac01180db08e20592011c6c1005e55441c082910ed6008c6d380d6804700c402c4007800a08d401783ff095e001c03d803525d21b04227820125562e1c252843d012e00fc01189470b6901ee2278958800f0ffc018921d04d2554404d80a30a320a448c586c112b100160028031032e46842094005a1da00c420c835902ba000c0b59551000a02740ea800701ee460c439885500f604b401c85a505ea16c415e92b301a101ee876803102d6487402cc09b0522036a002d0ed006210641ac815d01d20c340028039031603cc04580911342493428f400586b243b4018841901d20c342c5815d005e55440c9921d21ea03ec00282910116021403585e50ca21b0c23586932a8e0162002c031243a03a44d0807b0a3e1e7c04780052c4d03ee3ea80fb031201ac0428d0681f70a44912879f00f503e62578f4f07fe2cac64a8f5680130a3400440f7821e0022006c2a70019001e153800681eb0a9c53040b381660022079c607001103be40f800881db0a9c65940eb854e163a074c2a70aa1039e124800881cb0eb400440e185aa002206fc7ad00110376153824a81af0a9c6a840d59c060022068d3250011033e15388ee819b27a400440cba9f60022064c2a70241031e1538d14818b0a9c6a540c1850a002205fc2a71bc902ee9838008816f0a9cb1e40b5a5a60022057cd0d001102ae8158008814f470c00440a5854e463a051c2bb0011026e15a800881330adc0044097854e19aa048c0d70011023e331800881170a0c00440858562002203fc281001101ee15c800880db091c0044043804a096c3a7888d1b5e030c6d1865d2d0e4ff407784c111a6172401090cd0be6010c2f7806d0fd61fcc41588f327ae0c8430b4075871e0e0c66b8dcd16d101462ad80508027004c75440678d8602e43624065ab361a1425f961909aa177c580874b1535018e61d8cdf0fa65152030c04d069a50d202fc07d015e02c202ec5270a66477a029d25300a659840f5938d21ee47c2029d2530bc639f435a85e080a30e7c9b7894e80834ce405c941e806b25f40378dc0805b00041748ac48053027400dc05d00520144029801b005a01840ea8539008200d40044041808200a4028801b00be0172030c7d1068e1b74015872080bf499402f402d805a0174020801b0052017e1c58b3c805b01449328009072e017402087b7003600a40298cd1005a293c4c4898b01d21a642ad93dd2ba1017600d8053168d012e9328008808300b45a5801b805a006c0208bbf071200b400d8041177e068c0298a7517ce12843e18029099204d44f14041805a006c0298a7517ce12843e189bd137e00a4668805124ca0e5c030800880370e5401480530036014409b802d1766334453885350f6e455c46a90c70096299c1cb81c6803700a40298cd100a200b400d84990b0a128409b805d0012017c061804080bf06740d281a317be2eec2158745072e0dec95d8665196248fc8fe80dd06fa1314a9b809b003a0f8c05d86d080bb49948e18bbb04f21fa2020c02d00a6006c2508585005233441d48c55102a205c0d9814b02a6190469282b2803700a40298cd12aa20144016801b00ba0024264806300822f7c62a8cd1136a1cac02f80c30cba0ea44d987b7243e02a4055806500ce205c480891f039619f49bd90fb211e11542f586450dda1a0c9df4067818619741d490cd118a06cc8748547029a18bc501405f8186017a020c0c3136a33440208bbb215e017e1c6805f00cb04dc8dd405f871a030c32e83a90f6e017c032884910d2249c1bb82af211e09ea032c81d03ae05b40254041872e4fe40208849103a315440a40638186014c0148cd100a206940d18bdf17760e5c8a693f90082212440380f3036e) (q (ReplayFast.packedGroup 6 0x554400480c101be2db4645805c801701547a28ef50ba211d2003c103234900060018005005601f4000939704b900060038003234e0a442ed8dd100720e04002802b00fa182c065800106ea40e466a94dd0cba002ca4a8d870942476c161400b807200da000c02f000e000c0028dd100fa00e42ed82910196469c12d955100aa00ac305816b00ae0004202805b001612bc007947722ba45bc21a82cc801f1d3c6d7865d2822156c967400b83ea3d1477d8508800f000c002802b00fa1774041400581e2000e0188007000600143e88195001628cc38f400b9b761f44049835306a24b8c00d92ff1a060272002c0070016000c002800d8022050a002c00b000a005c003800302d608848da90a90332056c01c809d28c200340594005800e003c00d90ed21fe001420c400f800e000c85480288017001c001883d000e050c0038319025a000c0b583452cbe002c04e800d2cea075402580bb19e21ef495c8ddb05fa083442b88a721da10641f3944917aa034c5dc400b8052001e018800f0006001c04e801702d608846bd800d21721e5c05140078016001c0078235000638f40b8800f001624ac001400b801e52bc0078003072e002c00a8d3f017e06aa00ac003000e003c008803b003a00b4754400b801e001c1488003072e08d405a80a7004e106469981ab05ae0b642df84c6800f003c0018e3d000e002c25483c3078a44c40f6879503e60c4c8b9937e8017003c0018e3d032e006c00586c0800f003ca57800f000655441c08397002a557c02a803b0356009c00386e9008e00bc14890cb03ea3aa47458f471e323d3496080a1008a17b411780d8802b000c1cb800f0796006400d800b002a00748249272803b55440238054802b0e5c00a81aa8033088489e8d7b2c9e42e405582911e19003e007800300320d3c1a8801d21d600bc11a801f25562e1c36082010082019c3e690e501d61a4c0f695df1b39007eaa8803b003e00b4755401d800600641a88343069e554402a800f072e0e741df83c10d821ba401d802f052209a40168e831d763a7c7528ac5045a17bc31680c91d4e1a1c6608f7900423ada00cc00f0032006c039809d2abe378a00cc00f000605ac1a2800d014a0272007c00300965544007834f06860d440188269046a08cc06f802324a60e74872801903d607b40f7939d00ce467400e81671b39008e00780032aa20d3c1a88269005e00c402a86c10076007c0168e831d56394c75d8e9f052250ec1388ea4801f000c01890ed0046003c20c402380065544011965f073a1f3400d835d0312488c04e830b061a0214328806a804743b408840198f9a0e747e58d4519ba01aa007c35306a20d1c00d8f5b0139000e00c8002800b047c0274003804a00140118003001e179403792bd0d8a1a4ca0f8e0d0062005c20c96d70e46441c30284c7018a08cc0734025801e000c00286eb0062008c389806f03e64af48e085e5083210743498cd3016e1204012809d01de006c11980d5095e0a441698b7102c900961348c8c8047589c007c00f0033000c0a1400f80460014007871f0bc600d41f48003283e199c0b28031005e509401980950002009417680188047000c0079551000a1c7c2f183e9283e00c449c8095005e5b5c1208035004601442bb8499089e020405640259d5628d466f400f800a003c05c8d2b0bce00bc01880032aa2009401a941f02ca00cc0118ce5038d00ce1ff844f095e048c4a385b6804b015400f803b254a017c75580891cb9003e14883811a5600f42f3802f0062001400190ed0632554400786a30e261c340378035283e1b1495e8ac30f56035406380cf094a106c029848707ee11a49a580790ab601948af400faaa200bc018800300f62b140348cdf001e0002011c001003201a4007c08d1309000e0028003009a003c38f8031234249344bd95f129fe50ca007c003000a0134375955106aa06340c5809300c2541c02c809d01ee026414882d28007008c002834d0da643b4018921d08323d6c012803326fe003c81885e500de027432e80030f8a107424c83e721ea0c641d186eb13ce5024169887710de0a441cf9225114e38dc392865f22ea0fd40248baf0daa2f32019d0ed2c4d009601886eb01360a4403f807705a5001600281430065001600280250632021c11a8033236a57c40b58039007e5544a9590b7028e35240ac82090446010c12790bf211a48dc955879d004e097c699908105220fe2021c0dd1882010a019c0052aa200fc019803100aa011c18c8031002e08e466a80c31daa2124453903902c2018c01a86c12112494c09e8b2b1d6d018e20c841d07ce126432f84a50939011e0178319004e00eca5792c105e20b941488e531d06011c756403f800a00fc0318039000a0c6401280872be201b48da8235015e54ac50e8d490d3a088c6d7888d18823ce417282e11f623d8cb078e7d213e15ac7d54063800a00cc01fc319002e445c03690388067001418c8c81004900a62d290ed0b62379a00bc2770051001600281432aa2005c01780551ea61724018800500663d14417888111f24b8436085e50d861d1c34a8db102ee199a019c0270bce1a8c07c92f8802f001400b835b06c200c4b33823300664e2c97f8317297a106484486e510f500ce0028361046a0d6c03a925300661b0c3498ff7007d00ce03a9253005e) (ReplayFast.packedGroup 3 0xc40038003000a00ac4958000800f001c0008009000a0032004c007234e000a000c0310002050c0008003000a00ac2ed83af000e002430e800b20724aac188400baaa2000c00280070012096c01583af00fa07d4009800a801300ac07140078106000a000c0050006000401595510312065c877801104be001c50e80ec800f000c002802b001e0ebc008915d0e9e00042ed955104be4e5c87791b5000e08cc12d816b00fa182c06f80a31b36195411180db1b5e01c40048d8680230014a958196801f000c002800704b6554401583af02d601f400581f48013494c00180050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36523 : (runProg 6 (evenMask 217) (s36523,get4 s36523 0) p36523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h56 h78 h82 h86 h88 h90 h100 h102 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,Z7767,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4523,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),Z5452,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2633 113),(R Z6611 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z184,Z3635,Z184,Z184⟩,⟨(R u86 Z1051 86),Z4808,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2009,Z5823,Z2009,Z2009⟩,⟨Z2912,Z6880,Z2912,Z2912⟩⟩,⟨⟨Z401,Z3826,Z401,Z401⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨(R u42 Z2162 42),Z6127,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3093,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z590,Z4107,Z590,Z590⟩,⟨Z1500,(R Z5167 u78 78),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),Z4648,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,Z5501,Z1886,Z1886⟩,⟨(R u100 Z2689 100),Z6646,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3680,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4848,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u56 Z2050 56),Z5868,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2961,Z7058,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),Z5031,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2238 u108 108),Z6168,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7404 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4184 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨(R Z2503 u108 108),Z6455,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3255 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z938,Z4740,Z938,Z938⟩,⟨(R u102 Z1953 102),Z5641,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2750,(R Z6684 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3727,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1238 26),Z4899,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2109,(R Z6012 u108 108),Z2109,Z2109⟩,⟨(R (R Z3014 u90 90) u106 106),Z7097,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z3980 u78 78),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1414,(R Z5065 u78 78),Z1414,Z1414⟩,⟨Z2316,Z6336,Z2316,Z2316⟩,⟨(R u127 Z3164 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4252,Z689,Z689⟩,⟨Z1645,Z5260,Z1645,Z1645⟩,⟨(R u113 Z2535 113),Z6532,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z7583 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z147,Z3579,Z147,Z147⟩,⟨Z980,(R Z4767 u78 78),Z980,Z980⟩,⟨(R u102 Z1970 102),Z5707,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),(R (R Z6799 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z3765,Z349,Z349⟩,⟨(R u26 Z1289 26),Z4925,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u42 Z2143 42),Z6067,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3057 127),(R Z7147 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4052 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1446 u90 90),(R Z5116 u78 78),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2352,(R (R Z6372 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3209,(R (R Z7516 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z734 15),Z4424,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5305,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6563,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3324,Z7719,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,Z7802,(R u1 Z18 1)⟩,⟨Z758,Z4536,Z758,Z758⟩,⟨(R u100 Z1854 100),Z5459,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2645,Z6619,Z2645,Z2645⟩⟩,⟨⟨Z188,Z3642,Z188,Z188⟩,⟨(R u86 Z1058 86),Z4826,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2016,Z5828,Z2016,Z2016⟩,⟨(R u49 Z2927 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3831,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1366,Z4994,Z1366,Z1366⟩,⟨Z2203,Z6135,Z2203,Z2203⟩,⟨Z3097,(R (R Z7319 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z602,(R Z4121 u78 78),Z602,Z602⟩,⟨(R u26 Z1506 26),(R Z5179 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6396 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7539 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),Z4692,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5508,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6655 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z249,Z3690,Z249,Z249⟩,⟨Z1142,Z4855,Z1142,Z1142⟩,⟨(R u102 Z2060 102),Z5911,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u42 Z2971 42),(R (R Z7083 u24 24) u88 88),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5043,Z1402,Z1402⟩,⟨(R u42 Z2245 42),Z6244,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3126 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4211,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5220,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6474 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z949,Z4747,Z949,Z949⟩,⟨(R u102 Z1957 102),Z5652,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6700,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3737,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1245 26),(R Z4906 u78 78),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2128,Z6022,Z2128,Z2128⟩,⟨Z3018,Z7118,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4004,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1428,(R Z5071 u78 78),Z1428,Z1428⟩,⟨Z2326,(R (R Z6350 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3182,(R (R Z7504 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z693,Z4327,Z693,Z693⟩,⟨(R Z1656 u88 88),Z5266,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7647 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z162,Z3595,Z162,Z162⟩,⟨(R u82 Z998 82),Z4773,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1974 102),Z5730,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2852 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,Z3774,Z364,Z364⟩,⟨(R u26 Z1295 26),Z4933,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u42 Z2147 42),Z6079,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3068,Z7159,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4073,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,(R Z5130 u78 78),Z1468,Z1468⟩,⟨(R u42 Z2360 42),(R (R Z6376 u24 24) u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3215,(R (R Z7520 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),Z4452,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),Z5312,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,Z6575,Z2594,Z2594⟩,⟨Z3328,Z7728,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,Z7837,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),Z4545,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1863 100),Z5483,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2658 56),Z6628,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4836,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2025,Z5834,Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3859,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5001,Z1389,Z1389⟩,⟨Z2210,Z6148,Z2210,Z2210⟩,⟨Z3108,Z7363,Z3108,Z3108⟩⟩,⟨⟨Z612,(R Z4140 u78 78),Z612,Z612⟩,⟨(R u26 Z1513 26),(R Z5185 u78 78),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2475,Z6407,Z2475,Z2475⟩,⟨(R u63 Z3247 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3505,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4716,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z5600,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),Z6663,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3703,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,Z4879,Z1168,Z1168⟩,⟨(R u102 (R u100 Z2069 100) 102),Z5987,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u42 Z2979 42),(R (R Z7087 u24 24) u88 88),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u26 Z465 26),Z3883,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1406 26),Z5050,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2252,(R Z6276 u108 108),Z2252,Z2252⟩,⟨(R u63 Z3137 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4235,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5243,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6494,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z964 u81 81),(R Z4753 u78 78),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1962 102),Z5659,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6719,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R Z4913 u78 78),Z1274,Z1274⟩,⟨(R Z2134 u106 106),Z6031,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),Z7124,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4020,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1438,(R Z5091 u78 78),Z1438,Z1438⟩,⟨Z2342,(R (R Z6358 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3194,(R (R Z7508 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z697,Z4353,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5288,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),(R Z7681 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3615,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u82 Z1010 82),Z4780,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1978,Z5741,Z1978,Z1978⟩,⟨(R u56 Z2870 56),Z6841,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R Z376 u24 24),Z3799,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1304 26),Z4954,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u42 Z2151 42),Z6091,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3079,(R Z7165 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z579,Z4079,Z579,Z579⟩,⟨Z1480,(R Z5137 u78 78),Z1480,Z1480⟩,⟨(R u102 Z2376 102),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3221,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z745 79),Z4472,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,Z5439,Z1791,Z1791⟩,⟨(R u49 Z2608 49),Z6587,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,(R Z7754 u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R Z7847 u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4628,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5494,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2681 100),(R Z6636 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1111 86),Z4843,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2030,Z5858,Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5008,Z1394,Z1394⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R Z3118 u108 108),(R (R Z7399 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4160 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1530,(R Z5192 u78 78),Z1530,Z1530⟩,⟨Z2479,Z6423,Z2479,Z2479⟩,⟨(R u127 Z3251 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3519,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,Z4734,Z917,Z917⟩,⟨Z1917,Z5628,Z1917,Z1917⟩,⟨(R u113 Z2739 113),(R Z6675 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3718,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1179 u88 88),Z4892,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2084 42),Z6003,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2992,(R (R Z7091 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u42 Z474 42),Z3930,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u26 Z1410 26),(R Z5058 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2261,(R (R Z6294 u24 24) u88 88),Z2261,Z2261⟩,⟨(R u127 Z3153 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z679,Z4245,Z679,Z679⟩,⟨Z1629,Z5250,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6516 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z969 u81 81),(R Z4760 u78 78),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1966 102),Z5694,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6793 u24 24) u88 88),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4919 u78 78),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2139 42),Z6055,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3049 127),(R Z7132 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4044,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1442 u90 90),(R Z5098 u78 78),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2347,(R (R Z6364 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3199,(R (R Z7512 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z730 15),Z4363,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6556,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,Z7696,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3619,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨Z2001,Z5746,Z2001,Z2001⟩,⟨(R u56 (R Z2882 u24 24) 56),Z6863,(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩⟩,⟨⟨Z383,Z3813,Z383,Z383⟩,⟨(R u26 Z1311 26),Z4962,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u42 Z2155 42),(R (R Z6116 u24 24) u88 88),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3087,(R (R Z7310 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z586,Z4092,Z586,Z586⟩,⟨Z1495,(R Z5144 u78 78),Z1495,Z1495⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6387 u24 24) u88 88),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3227,(R (R Z7530 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z749 79),Z4500,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),Z5446,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2622 113),Z6596,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z7762 u108 108),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,Z7768,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4524,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),Z5453,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2634 113),(R Z6612 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3637,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u86 Z1052 86),Z4809,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2010,Z5824,Z2010,Z2010⟩,⟨(R u49 Z2914 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3828,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,Z4987,Z1356,Z1356⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨Z3094,(R (R Z7316 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z591,Z4108,Z591,Z591⟩,⟨(R u26 Z1501 26),(R Z5168 u78 78),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6393 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4676,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1892 u38 38),Z5502,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2693 100),Z6647,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),Z4851,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5871,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2965,(R Z7063 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z5032,Z1399,Z1399⟩,⟨(R Z2240 u108 108),(R (R Z6238 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7405 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4188 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5216,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2504,Z6463,Z2504,Z2504⟩,⟨(R u127 Z3256 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,Z4743,Z940,Z940⟩,⟨(R u102 Z1954 102),Z5643,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2753,(R Z6688 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3729,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1239 26),Z4900,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2121,Z6015,Z2121,Z2121⟩,⟨(R (R Z3015 u90 90) u106 106),Z7098,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z3984,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1425,(R Z5067 u78 78),Z1425,Z1425⟩,⟨Z2317,Z6342,Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,Z4321,Z690,Z690⟩,⟨(R Z1653 u88 88),Z5262,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2537 113),Z6535,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7626 u108 108),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3589,Z152,Z152⟩,⟨Z990,Z4769,Z990,Z990⟩,⟨(R u102 Z1971 102),Z5726,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2847 127),(R (R Z6800 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3767,Z353,Z353⟩,⟨(R u26 Z1291 26),Z4926,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u42 Z2144 42),Z6068,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3061 127),Z7151,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4053,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5123 u78 78),Z1447,Z1447⟩,⟨(R u42 Z2354 42),(R (R Z6373 u24 24) u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3210,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z735 15),Z4428,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5306,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2575 113),Z6564,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z7723 u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R Z7826 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4537,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1856 100),Z5460,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2647,Z6622,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3644,Z194,Z194⟩,⟨(R u86 Z1059 86),Z4827,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2019,Z5830,Z2019,Z2019⟩,⟨(R u49 Z2930 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z3832,Z406,Z406⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨Z2204,Z6139,Z2204,Z2204⟩,⟨Z3099,Z7333,Z3099,Z3099⟩⟩,⟨⟨Z603,(R Z4123 u78 78),Z603,Z603⟩,⟨(R u26 Z1507 26),(R Z5181 u78 78),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6398 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z810 u78 78),Z4696,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u102 Z1899 102),Z5587,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),(R Z6656 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3697,Z258,Z258⟩,⟨(R Z1151 u24 24),Z4857,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u100 Z2061 100),Z5959,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u26 Z2972 26),(R (R Z7084 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1403,Z5045,Z1403,Z1403⟩,⟨(R u42 Z2246 42),Z6256,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3127 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4212,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5221,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6476 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z950,Z4749,Z950,Z950⟩,⟨(R u102 Z1958 102),Z5655,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2787 102),Z6702,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3738,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1254,(R Z4908 u78 78),Z1254,Z1254⟩,⟨(R Z2130 u106 106),Z6023,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z7120,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4005,Z512,Z512⟩,⟨Z1429,(R Z5072 u78 78),Z1429,Z1429⟩,⟨Z2327,(R (R Z6352 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3185,(R (R Z7505 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z694,Z4328,Z694,Z694⟩,⟨(R Z1657 u88 88),Z5267,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2543 49),Z6543,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z7651,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3596,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z999 82),Z4776,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1975 102),Z5731,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2855 u120 120),(R (R Z6804 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨(R u26 Z1298 26),Z4935,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u42 Z2148 42),Z6080,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3071,Z7162,Z3071,Z3071⟩⟩,⟨⟨Z565,Z4075,Z565,Z565⟩,⟨Z1470,(R Z5132 u78 78),Z1470,Z1470⟩,⟨(R u42 Z2361 42),(R (R Z6378 u24 24) u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3216,(R (R Z7521 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z742 79),Z4456,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),Z5431,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2596 49),Z6580,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,Z7729,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,Z7839,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4547,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5484,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u56 Z2660 56),Z6631,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u1 Z211 1),Z3651,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4837,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2027,Z5853,Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3860,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,Z5004,Z1390,Z1390⟩,⟨Z2211,(R Z6151 u108 108),Z2211,Z2211⟩,⟨Z3110,(R Z7365 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z613 u108 108),(R Z4144 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1516,(R Z5186 u78 78),Z1516,Z1516⟩,⟨Z2476,Z6408,Z2476,Z2476⟩,⟨(R u127 Z3248 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z4720,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1906 102),Z5603,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3708,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1171,Z4881,Z1171,Z1171⟩,⟨(R u102 Z2071 102),Z5991,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R (R Z7088 u24 24) u88 88),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u42 Z466 42),Z3884,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u26 Z1407 26),Z5052,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u42 Z2254 42),Z6280,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3140 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4237,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6495,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z7561 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z965 u81 81),(R Z4755 u78 78),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1963 102),Z5661,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6734 u24 24) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,(R Z4915 u78 78),Z1277,Z1277⟩,⟨Z2135,Z6040,Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z7126,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4028,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1439,(R Z5094 u78 78),Z1439,Z1439⟩,⟨Z2343,(R (R Z6360 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3195,(R (R Z7509 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),Z4355,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5290,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6551 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),Z7691,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3616,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1011 82),Z4782,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨(R u56 Z2871 56),(R Z6843 u108 108),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z377 u24 24),Z3800,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1307 26),Z4955,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u42 Z2152 42),Z6095,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3080,(R Z7166 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,⟨Z1483,(R Z5140 u78 78),Z1483,Z1483⟩,⟨Z2377,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2377,Z2377⟩,⟨Z3222,(R (R Z7527 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4484,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),Z5441,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2609 49),Z6588,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,(R Z7848 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4632,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5495,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2682,Z6639,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z232 65),Z3666,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),Z4844,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u56 Z2038 56),Z5859,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2955 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1395 26),Z5010,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2230,Z6159,Z2230,Z2230⟩,⟨Z3119,(R (R Z7400 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R Z617 u108 108),(R Z4168 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 Z1535 86),Z5209,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2495,Z6438,Z2495,Z2495⟩,⟨(R u127 Z3252 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z4736,Z922,Z922⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6676 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3719,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1180 u88 88),Z4893,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2089 42),Z6007,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3002,(R (R Z7092 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z3973,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1411,(R Z5060 u78 78),Z1411,Z1411⟩,⟨(R Z2267 u36 36),(R (R Z6296 u24 24) u88 88),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3154 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z680,Z4247,Z680,Z680⟩,⟨(R Z1630 u24 24),Z5254,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),Z6519,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,⟨Z970,(R Z4763 u78 78),Z970,Z970⟩,⟨(R u102 Z1967 102),Z5698,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6794 u24 24) u88 88),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4920 u78 78),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2140 42),Z6059,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3050 127),Z7133,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4048,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u90 90),(R Z5100 u78 78),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2348,(R (R Z6366 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3200,(R (R Z7513 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4364,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5301,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6558,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3620,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1038,Z4802,Z1038,Z1038⟩,⟨Z2002,Z5748,Z2002,Z2002⟩,⟨(R u56 (R Z2883 u24 24) 56),Z6865,(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩⟩,⟨⟨Z392,Z3816,Z392,Z392⟩,⟨(R u26 (R Z1313 u18 18) 26),Z4964,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R u42 Z2156 42),Z6120,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3088,(R (R Z7311 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z587,Z4100,Z587,Z587⟩,⟨Z1496,(R Z5146 u78 78),Z1496,Z1496⟩,⟨Z2401,(R (R Z6388 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3228,(R (R Z7532 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z750 79),Z4508,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z5448,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z7763,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3395,Z7770,(R u1 Z7 1)⟩,⟨(R u79 Z755 79),Z4529,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1850 100),Z5456,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3639,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1053 86),Z4811,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2013,Z5826,Z2013,Z2013⟩,⟨(R u49 Z2920 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3829,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1361,Z4989,Z1361,Z1361⟩,⟨Z2191,Z6131,Z2191,Z2191⟩,⟨Z3095,(R (R Z7317 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,⟨Z1503,(R Z5170 u78 78),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z4680,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5504,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2695 u120 120),Z6648,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z4853,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5883,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u42 Z2968 42),(R (R Z7068 u24 24) u88 88),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5034,Z1400,Z1400⟩,⟨Z2241,(R (R Z6239 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3124,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4205,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5217,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u108 108),Z6467,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,Z4745,Z941,Z941⟩,⟨(R u102 Z1955 102),Z5648,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u56 Z2755 56),Z6691,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1241 26),Z4903,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2122,Z6016,Z2122,Z2122⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7102 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3992,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1426,(R Z5068 u78 78),Z1426,Z1426⟩,⟨Z2318,Z6348,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4323,Z691,Z691⟩,⟨(R Z1654 u88 88),Z5263,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6536,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7633,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩,⟨⟨⟨Z153,Z3591,Z153,Z153⟩,⟨(R (R Z992 u18 18) u24 24),Z4771,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u102 Z1972 102),Z5727,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨(R u26 Z1292 26),Z4931,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u42 Z2145 42),Z6071,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3062 127),Z7157,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4055,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z5125 u78 78),Z1452,Z1452⟩,⟨(R u42 Z2355 42),(R (R Z6374 u24 24) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3213,(R (R Z7518 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z737 15),Z4440,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5308,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6566,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3326,(R Z7726 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R Z7833 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4539,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1857 100),Z5462,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2652 56),Z6623,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u1 Z199 1),Z3645,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1063,Z4832,Z1063,Z1063⟩,⟨Z2022,Z5831,Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z4998,Z1376,Z1376⟩,⟨Z2205,Z6143,Z2205,Z2205⟩,⟨Z3101,(R Z7348 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z605,(R Z4124 u78 78),Z605,Z605⟩,⟨Z1510,(R Z5182 u78 78),Z1510,Z1510⟩,⟨Z2454,(R (R Z6399 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4704,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z5594,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),Z6659,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3699,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),Z4858,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2065,(R (R Z5974 u24 24) u88 88),Z2065,Z2065⟩,⟨(R u42 Z2977 42),(R (R Z7085 u24 24) u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1404,Z5046,Z1404,Z1404⟩,⟨Z2248,Z6267,Z2248,Z2248⟩,⟨(R u63 Z3128 63),Z7416,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4224,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5236,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2522 49),Z6482,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z951,Z4750,Z951,Z951⟩,⟨(R u102 Z1959 102),Z5657,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2788 86),Z6703,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1261,(R Z4909 u78 78),Z1261,Z1261⟩,⟨(R Z2131 u106 106),Z6024,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z7122,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4007,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1430,(R Z5089 u78 78),Z1430,Z1430⟩,⟨Z2329,(R (R Z6354 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3186,(R (R Z7506 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z695,Z4340,Z695,Z695⟩,⟨Z1659,Z5286,Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6544,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),(R Z7673 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3613,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z1000 82),Z4778,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1976 102),Z5738,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2860 56),(R (R Z6805 u24 24) u88 88),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z374 u24 24),Z3794,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1300 26),Z4936,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u42 Z2149 42),(R Z6083 u108 108),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3073,(R Z7163 u108 108),Z3073,Z3073⟩⟩,⟨⟨Z567,Z4076,Z567,Z567⟩,⟨Z1471,(R Z5134 u78 78),Z1471,Z1471⟩,⟨Z2364,(R (R Z6380 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3219,(R (R Z7524 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),Z4464,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),Z5432,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6583 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z7732,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R Z7845 u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),Z4548,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5486,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u56 Z2665 56),Z6632,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4838,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2028,Z5855,Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,Z5006,Z1392,Z1392⟩,⟨Z2212,(R Z6152 u108 108),Z2212,Z2212⟩,⟨Z3112,(R Z7390 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z614 u108 108),(R Z4147 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u26 Z1519 26),(R Z5188 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2477,Z6410,Z2477,Z2477⟩,⟨(R u127 Z3249 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4732,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1907 102),Z5604,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2732 113),Z6670,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3710,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z4882,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2074 100),Z5995,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u42 Z2982 42),(R (R Z7089 u24 24) u88 88),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u26 Z471 26),Z3885,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1408 26),Z5053,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u42 Z2255 42),Z6283,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3151 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4239,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z5246,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),Z6506,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z966 u81 81),(R Z4756 u78 78),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1964 102),Z5662,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2806,(R Z6743 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R Z4916 u78 78),Z1280,Z1280⟩,⟨(R u42 Z2137 42),(R (R Z6046 u24 24) u88 88),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3037 63),Z7127,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4032,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1440,(R Z5096 u78 78),Z1440,Z1440⟩,⟨Z2344,(R (R Z6362 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3197,(R (R Z7510 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),Z4356,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5291,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6552 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3316 u120 120),(R Z7692 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z175,Z3617,Z175,Z175⟩,⟨(R u82 Z1012 82),Z4783,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨(R u56 Z2873 56),Z6844,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z378 u24 24),Z3810,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z4958,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u42 Z2153 42),Z6108,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3085,(R (R Z7308 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z581,Z4089,Z581,Z581⟩,⟨Z1490,(R Z5142 u78 78),Z1490,Z1490⟩,⟨(R u102 Z2382 102),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,(R (R Z7528 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z747 79),Z4492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z5442,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2610 49),Z6594,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z7758,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3456,Z7850,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z768 15),Z4636,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5498,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u100 Z2683 100),Z6640,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4845,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2039,Z5864,Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1396 26),Z5011,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2236 u108 108),Z6163,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7401 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,(R Z4172 u78 78),Z618,Z618⟩,⟨(R u86 Z1541 86),Z5210,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2501 u108 108),Z6448,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3253 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3524,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨(R u102 Z1951 102),Z5638,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2744 113),(R Z6679 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1235,Z4894,Z1235,Z1235⟩,⟨(R u42 Z2090 42),Z6008,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z3012 u106 106),(R (R Z7093 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z3975,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1412,(R Z5061 u78 78),Z1412,Z1412⟩,⟨Z2295,Z6312,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z682,Z4249,Z682,Z682⟩,⟨(R Z1631 u24 24),Z5256,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),Z6522,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R Z7566 u24 24) u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨Z978,(R Z4764 u78 78),Z978,Z978⟩,⟨(R u102 Z1968 102),Z5703,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6795 u24 24) u88 88),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z4922,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2141 42),Z6062,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3051 127),Z7136,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4049 u78 78),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1444 u90 90),(R Z5101 u78 78),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u42 Z2349 42),(R (R Z6370 u24 24) u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3201,(R (R Z7514 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4365,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5302,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6559,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,Z7717,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3632,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1046 u22 22),Z4805,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2004,Z5749,Z2004,Z2004⟩,⟨(R u56 (R Z2884 u24 24) 56),Z6870,(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩⟩,⟨⟨Z394,Z3817,Z394,Z394⟩,⟨(R u26 (R Z1314 u18 18) 26),Z4965,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u42 Z2159 42),Z6123,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3091,(R (R Z7312 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,⟨Z1497,(R Z5147 u78 78),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6389 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,(R (R Z7533 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5449,Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6603,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z7765,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R Z7789 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4532,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1851 100),Z5458,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2636 113),Z6616,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3641,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u86 Z1057 86),Z4812,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,Z5827,Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R Z6927 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1364,Z4991,Z1364,Z1364⟩,⟨Z2192,Z6132,Z2192,Z2192⟩,⟨Z3096,(R (R Z7318 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,⟨Z1504,(R Z5178 u78 78),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6395 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4688,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5505,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6652,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨Z1129,Z4854,Z1129,Z1129⟩,⟨(R u102 Z2058 102),(R (R Z5899 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u26 Z2969 26),(R (R Z7082 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨(R u42 Z2243 42),(R (R Z6240 u24 24) u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3125 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4209,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5218,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6472,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z948,Z4746,Z948,Z948⟩,⟨(R u102 Z1956 102),Z5649,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2764 56),Z6695,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u15 Z314 15),Z3735,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1242 26),(R Z4904 u78 78),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2125,Z6019,Z2125,Z2125⟩,⟨(R (R Z3017 u90 90) u106 106),Z7106,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4000,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1427,(R Z5069 u78 78),Z1427,Z1427⟩,⟨Z2319,(R (R Z6349 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3177,(R (R Z7503 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z692,Z4325,Z692,Z692⟩,⟨Z1655,Z5264,Z1655,Z1655⟩,⟨Z2541,Z6539,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z7646,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z158,Z3593,Z158,Z158⟩,⟨(R Z995 u24 24),Z4772,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1973 102),Z5728,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2850 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨(R u26 Z1294 26),Z4932,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2146 42),Z6075,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3063 127),(R Z7158 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,(R Z5127 u78 78),Z1465,Z1465⟩,⟨Z2358,(R (R Z6375 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3214,(R (R Z7519 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z738 15),Z4448,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6568,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3327,Z7727,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z7836 u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4540,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),Z5463,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2654 56),Z6624,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3647,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1075 u81 81),Z4834,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2024,Z5833,Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5000,Z1388,Z1388⟩,⟨Z2209,Z6147,Z2209,Z2209⟩,⟨Z3106,(R Z7357 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z608,(R Z4129 u78 78),Z608,Z608⟩,⟨(R u26 Z1512 26),(R Z5183 u78 78),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2465,(R (R Z6400 u24 24) u88 88),Z2465,Z2465⟩,⟨(R u63 Z3242 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4708,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z5596,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z6660,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3701,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1154 u24 24),Z4877,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R (R Z5976 u24 24) u88 88),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u26 Z2978 26),(R (R Z7086 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u42 Z463 42),Z3882,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u26 Z1405 26),Z5047,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2249,Z6272,Z2249,Z2249⟩,⟨(R u63 Z3136 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4232,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5239,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z952,(R Z4751 u78 78),Z952,Z952⟩,⟨(R u102 Z1961 102),Z5658,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6712,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R Z4910 u78 78),Z1273,Z1273⟩,⟨(R Z2133 u106 106),Z6028,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R Z7123 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4008,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1437,(R Z5090 u78 78),Z1437,Z1437⟩,⟨Z2339,(R (R Z6356 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3191,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3191,Z3191⟩⟩,⟨⟨Z696,Z4348,Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5287,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6547,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),Z7677,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3614,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1004,Z4779,Z1004,Z1004⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨(R u56 Z2862 56),Z6819,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z375,Z3795,Z375,Z375⟩,⟨(R u26 Z1301 26),Z4953,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u42 Z2150 42),Z6087,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3074,(R Z7164 u108 108),Z3074,Z3074⟩⟩,⟨⟨Z576,Z4077,Z576,Z576⟩,⟨Z1478,(R Z5136 u78 78),Z1478,Z1478⟩,⟨(R u42 Z2367 42),(R (R (R Z6381 u24 24) u88 88) u108 108),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3220,(R (R Z7525 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),Z4468,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z5438,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6584 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,(R Z7736 u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7846 u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4552,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1867 100),Z5487,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2671 u36 36),(R Z6635 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z4841,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,Z5856,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5007,Z1393,Z1393⟩,⟨Z2214,Z6155,Z2214,Z2214⟩,⟨Z3115,(R (R Z7398 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z615 u108 108),(R Z4148 u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u86 Z1528 86),(R Z5189 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2478,Z6415,Z2478,Z2478⟩,⟨(R u127 Z3250 127),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3517,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4733 u78 78),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1911,Z5606,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3716,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1177 u88 88),Z4890,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,Z5999,Z2083,Z2083⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u42 Z472 42),Z3886,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u26 Z1409 26),Z5056,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u42 Z2258 42),Z6292,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3152 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,Z4240,Z676,Z676⟩,⟨(R Z1628 u24 24),Z5247,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2528 113),Z6512,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z7563 u24 24) u88 88),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z967 u81 81),(R Z4757 u78 78),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1965 102),Z5683,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6774 u108 108),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4917 u78 78),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2138 42),(R (R Z6048 u24 24) u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3045 127),Z7131,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4036,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1441 u90 90),(R Z5097 u78 78),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2345,(R (R Z6363 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3198,(R (R Z7511 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4361,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5298,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6555,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3618,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1021 u88 88),Z4800,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1998,Z5745,Z1998,Z1998⟩,⟨(R u56 Z2880 56),(R Z6851 u108 108),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R Z379 u24 24),Z3811,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z4961,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u42 Z2154 42),(R (R Z6114 u24 24) u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3086,(R (R Z7309 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z585,Z4091,Z585,Z585⟩,⟨Z1494,(R Z5143 u78 78),Z1494,Z1494⟩,⟨(R u102 Z2388 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3225,(R (R Z7529 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z748 79),Z4496,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),Z5443,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2621 113),Z6595,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,(R Z7759 u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z7852,Z35⟩,⟨(R u79 Z789 79),Z4644,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z5499,Z1871,Z1871⟩,⟨(R u100 Z2687 100),Z6643,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3670,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4847,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u56 Z2040 56),Z5865,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2958 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1397 26),Z5030,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2237 u108 108),Z6166,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7403 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4176 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5211,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R Z2502 u108 108),Z6454,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨Z935,Z4739,Z935,Z935⟩,⟨(R u102 Z1952 102),Z5639,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2745 113),(R Z6683 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3725,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1236 26),Z4897,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2099,(R Z6011 u108 108),Z2099,Z2099⟩,⟨(R Z3013 u90 90),(R (R Z7094 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3976,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1413,(R Z5062 u78 78),Z1413,Z1413⟩,⟨Z2300,Z6328,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4251,Z688,Z688⟩,⟨Z1644,Z5257,Z1644,Z1644⟩,⟨(R u113 Z2534 113),Z6530,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7574,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3578,Z146,Z146⟩,⟨Z979,(R Z4766 u78 78),Z979,Z979⟩,⟨(R u102 Z1969 102),Z5704,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2826 63),(R (R Z6796 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z4924,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2142 42),Z6063,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3056 127),(R Z7140 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4051 u78 78),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1445,(R Z5115 u78 78),Z1445,Z1445⟩,⟨Z2351,(R (R Z6371 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3203,(R (R Z7515 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z733 15),Z4367,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6562,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R Z7718 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3633,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1048 u22 22),Z4807,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨(R u56 (R Z2885 u24 24) 56),(R Z6876 u108 108),(R u56 (R Z2885 u24 24) 56),(R u56 (R Z2885 u24 24) 56)⟩⟩,⟨⟨(R Z400 u88 88),Z3823,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,Z4980,Z1341,Z1341⟩,⟨(R u42 Z2161 42),Z6124,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3092,(R (R Z7313 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z589,Z4105,Z589,Z589⟩,⟨Z1499,(R Z5166 u78 78),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4521,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1845 100),Z5450,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7766,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36523 ok36523)
