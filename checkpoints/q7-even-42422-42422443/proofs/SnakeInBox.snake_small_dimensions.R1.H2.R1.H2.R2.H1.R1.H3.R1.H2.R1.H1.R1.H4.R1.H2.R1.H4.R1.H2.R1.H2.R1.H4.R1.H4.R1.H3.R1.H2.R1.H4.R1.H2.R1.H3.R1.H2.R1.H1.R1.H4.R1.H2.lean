import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s39013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 7231925408891845099558) (lf 57349)) (node (lf 1318945) (lf 98959536521232) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 981884780365135918) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 1099000916571226162) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205143287027277830) (lf 3342709) (lf 1098976173398360114) (lf 9740205143287027277830)) (node (lf 63225610018867) (lf 9297861658262689251352) (lf 63225610018867) (lf 63225610018867)) (node (lf 134154513055892) (lf 1135006070466281524) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 900827138327379996) (lf 1062952873400959036) (lf 14161191059)) (node (lf 135252212596902) (lf 8265123213309972791320) (lf 135252212596902) (lf 135252212596902)) (node (lf 140752589668512) (lf 9298140915524447191126) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138689183988937637950) (lf 9002893888271801679880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971199107208) (lf 1008913531397734458) (lf 87971199107208) (lf 87971199107208)) (node (lf 614467) (lf 1134992876326748188) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 1044957718492545036) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 9002893890470824935436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3293529) (lf 9002857875967457067046) (lf 1204363)) (node (lf 3557138437) (lf 837768490630152208) (lf 3557138437) (lf 3557138437)) (node (lf 15906463941) (lf 1008919572671741998) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250681444) (lf 134148203995192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 3539325) (lf 1098976173398655026) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 927825091356901400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510272585) (lf 9298167919530025418806) (lf 6510272585) (lf 6510272585)) (node (lf 8389615675) (lf 7231754255613330292744) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657363) (lf 100066497314860) (lf 9003056050843736145988) (lf 86321931657363)) (node (lf 67623924949035) (lf 85769423519772) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 1135043453861691504) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 7231790286609372577804) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 113260637323342) (lf 14698373275) (lf 14698373275)) (node (lf 1613957) (lf 927840484519739436) (lf 1613957) (lf 1613957)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 765693306687799316) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 8707664936990316838954) (lf 9463472261)) (node (lf 1908873) (lf 963880277192015888) (lf 1908873) (lf 1908873)) (node (lf 16040714439) (lf 7896026217641687826484) (lf 16040714439) (lf 16040714439)) (node (lf 136905641205941) (lf 1004418178778546244) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9887580933094851559428) (lf 113260637044752) (lf 1044942872669356088) (lf 9887580933094851559428)) (node (lf 7852236853) (lf 9297969744653746339864) (lf 7852236853) (lf 7852236853)) (node (lf 67626206978123) (lf 9150593969139103825978) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558125) (lf 7231871349203642138632) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 102265520603182) (lf 1677910023) (lf 1677910023)) (node (lf 1126002723126591642) (lf 8264952078723155656732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 958565) (lf 1004410478170505224) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 6936741460621285212172) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 123156241973344) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 1135009369000722476) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 1004410480183771174) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 1044916484390191124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 882798991627550762) (lf 4765048839)) (node (lf 33538124898317) (lf 1117015860944044048) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668770955282) (lf 8265069185507607035956) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 878304192119652376) (lf 134148203970616) (lf 9346855575561)) (node (lf 31339772698647) (lf 7896107267041817853976) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861148) (lf 9298140907827865796680) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 74772965163016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13745439023113) (lf 98966986162228) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 9150485866255372320796) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 1004393985764278284) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 909804095509299212) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 837753097467133968) (lf 221199) (lf 221199)) (node (lf 7047028745) (lf 1117012562409111596) (lf 7047028745) (lf 7047028745)) (node (lf 13577380161132323242088) (lf 1004418177033715754) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3350935) (lf 909808494763917332) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3359055) (lf 8707664934791293583398) (lf 90119)) (node (lf 2214797329) (lf 119852807585808) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 981886979388424238) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 122608700391480) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490004103) (lf 3408249) (lf 8560136024794692288562) (lf 13490004103)) (node (lf 11289920815357227335731) (lf 837753097467297816) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 7986667603) (lf 9297996782744185028662) (lf 7986667603) (lf 7986667603)) (node (lf 113643749955258445950943288) (lf 129757338239068) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 9003074060844199149628) (lf 14161240211)) (node (lf 31339772813337) (lf 1008889886931681304) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 1117010363386036310) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 102258474074156) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1004393986301149204) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 1098955282677727244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8560172046994641551398) (lf 7158066364012550996100)) (node (lf 160535408967684) (lf 981883680853491728) (lf 160535408967684) (lf 160535408967684)) (node (lf 1613965) (lf 117655261069358) (lf 1613965) (lf 1613965)) (node (lf 13724936101522781798452) (lf 1004411581171810364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 3473791) (lf 882808885621522488) (lf 13624254603)) (node (lf 3825639475) (lf 83570400280600) (lf 3825639475) (lf 3825639475)) (node (lf 5839069209) (lf 8265042167208377647162) (lf 5839069209) (lf 5839069209)) (node (lf 16980599027) (lf 630578720796672008) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657349) (lf 113260637044780) (lf 8707908146763358076998) (lf 86321931657349)) (node (lf 94905178124558541550600218) (lf 837755296490569756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 127558314950719) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 666609716838957068) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237069837) (lf 1008923977362178134) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 98963563118636) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 81370236551188) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 7231925398996240449556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 891806189405798442) (lf 13221601413)) (node (lf 58827831894059) (lf 1117002666804314128) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 7600896326860307644468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549813) (lf 1044957722250641476) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537246853) (lf 10939662352) (lf 1044943972181000248) (lf 10537246853)) (node (lf 134702859460787) (lf 8264961083723387158552) (lf 134702859460787) (lf 134702859460787)) (node (lf 120410684874907) (lf 7896134315027861192776) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 7231889363602151653384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 119857706909742) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 7379517370382741323804) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 1004413776705437704) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 8560054939110678544396) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638229) (lf 1135030262339436640) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466154191170060422) (lf 109958679560236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 1004418176765280294) (lf 1957999) (lf 1957999)) (node (lf 3178809) (lf 7305757411287486660628) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 8560181056392919564330) (lf 13355786375)) (node (lf 7315365933) (lf 702645107706527768) (lf 7315365933) (lf 7315365933)) (node (lf 16309248211) (lf 8265105214304626065460) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 111057050501194) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 1008913529116033048) (lf 7305793462074738245692) (lf 1224996691971784716)) (node (lf 65424633258023) (lf 9150485864056349065240) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 1117002666804641864) (lf 794719) (lf 794719)) (node (lf 1153060609606910140) (lf 7231970428395444469768) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 8043744272225569259548) (lf 16980091061) (lf 16980091061)) (node (lf 16040911047) (lf 76972189745164) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 1062926485121597452) (lf 3195157) (lf 3195157))) (node (node (lf 778255) (lf 83570400100368) (lf 778255) (lf 778255)) (node (lf 15638012103) (lf 1135030259721961516) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723048) (lf 1062972119015325738) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227973) (lf 1062930883168403476) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 909818389160460326) (lf 1106053)) (node (lf 1319069) (lf 138546786959376) (lf 1319069) (lf 1319069)) (node (lf 14698504331) (lf 1135009369000722478) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 122609103093816) (lf 16309182643) (lf 16309182643))) (node (node (lf 900803497552822404) (lf 3187075) (lf 8707746006181656166450) (lf 900803497552822404)) (node (lf 100617462112403) (lf 981868287690637336) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 9298059833138968330294) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 1062977070374420584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944596496403) (lf 1116982328255512604) (lf 8707755023276515573828) (lf 15944596496403)) (node (lf 1405154423445291032) (lf 1134990677303492632) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1892581) (lf 9150593986731289870426) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 1098953083654471688) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 1008916280780783688) (lf 10537361555) (lf 10537361555)) (node (lf 1459205866317692932) (lf 119852807602220) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638241481) (lf 81368088772628) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 6567788569145960087572) (lf 3326245) (lf 3326245)))) (node (node (node (lf 73733) (lf 3244381) (lf 7748524314949199642662) (lf 73733)) (node (lf 1324114368627269638) (lf 1135006070465789968) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1695823) (lf 1117012562409111598) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 103360469106748) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624369291) (lf 89620398407696) (lf 103360267518008) (lf 13624369291)) (node (lf 3557187605) (lf 6862999526919656341528) (lf 3557187605) (lf 3557187605)) (node (lf 8120967193) (lf 8265069188806141919290) (lf 8120967193) (lf 8120967193)) (node (lf 16846315739) (lf 6272559592575707807752) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147957909) (lf 123156241842220) (lf 9003056054142271029322) (lf 12147957909)) (node (lf 103916399583387) (lf 1008892084880785436) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 1004384089891045384) (lf 7315726437) (lf 7315726437)) (node (lf 2105569) (lf 6272640659568023879692) (lf 2105569) (lf 2105569))) (node (node (lf 51129237020685) (lf 1135024764781297750) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 100063074762796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1062930883168428052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522863) (lf 8560090972305744085012) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1044928579018096682) (lf 1006706695)) (node (lf 102266058326154) (lf 1008923970718318608) (lf 102266058326154) (lf 102266058326154)) (node (lf 1843401) (lf 9150422829054728552500) (lf 1843401) (lf 1843401)) (node (lf 8121147507) (lf 1099000917779185732) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973575) (lf 734172511369134104) (lf 111056849027128) (lf 1140973575)) (node (lf 134153036538034) (lf 7379535382582227583000) (lf 134153036538034) (lf 134153036538034)) (node (lf 1126021967331803290) (lf 8043744296414825070664) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852565098911132447113276) (lf 801715504221143048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429659287) (lf 136350381572142) (lf 14429659287) (lf 14429659287)) (node (lf 33538661785629) (lf 7896044218846057807900) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611204) (lf 1044909887320743944) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 6936777489418304241676) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 138549404860528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 113257214492716) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 1099000915765919782) (lf 7584210991) (lf 7584210991)) (node (lf 3326265) (lf 8707709960891962720276) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 8707908131370195288106) (lf 13355901063)) (node (lf 25841409253391) (lf 6862891440528599253016) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400389) (lf 8265123228703135580212) (lf 16443400389) (lf 16443400389)) (node (lf 16577650871) (lf 1062960569982378058) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1134996726496591896) (lf 8707746011679214305340) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 927825093638864920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 8265105228598277226574) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 8560136001704948105224) (lf 1056879) (lf 1056879))) (node (node (lf 3825475609) (lf 1008913531129298998) (lf 3825475609) (lf 3825475609)) (node (lf 516151) (lf 9298122869240100470812) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 891789698409218060) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 8560136003903971360780) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 85764994203664) (lf 1319055) (lf 1319055)) (node (lf 13490495625) (lf 819754091852234798) (lf 13490495625) (lf 13490495625)) (node (lf 8255348851) (lf 882803389875388466) (lf 8255348851) (lf 8255348851)) (node (lf 3162439) (lf 6567806593440074252326) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 7305757421183091310630) (lf 1597573)) (node (lf 1843361) (lf 117653515911184) (lf 1843361) (lf 1843361)) (node (lf 8634058124478159274122) (lf 109958679560238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867109) (lf 127550328922168) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885804043) (lf 3416479) (lf 8560199075189475590194) (lf 2885804043)) (node (lf 102816619585683) (lf 1134990677302935576) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 8265123229802647207990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200461544) (lf 5460866824533992112136) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10182836931263069331474) (lf 10939121708) (lf 1044942872669552708) (lf 10182836931263069331474)) (node (lf 1405189058262892568) (lf 900805692213264412) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1876131) (lf 9298276025712291807322) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 6272559594774731063308) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 1117002671837872200) (lf 12550627475) (lf 12550627475)) (node (lf 1646789) (lf 138546786975788) (lf 1646789) (lf 1646789)) (node (lf 7315742795) (lf 882786897200971796) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 6567806583544469602324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 6936777505910978658346) (lf 4630618117)) (node (lf 1035927981061849222) (lf 900822184887795728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339913230) (lf 1135030259721961518) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 1004411581708681284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 98966985670672) (lf 891820483057057848) (lf 15944059559947)) (node (lf 3825639445) (lf 8043591147639215128600) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248956272664) (lf 981886980865081402) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846119099) (lf 7231790284410349322248) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 136352529055788) (lf 1099005860212703324) (lf 12147925125)) (node (lf 846779546229620890) (lf 7379508363183486566428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7852630117) (lf 1004400582565707784) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 7305658327697637818380) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 119857707090010) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 981886979388424236) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930661) (lf 1004400584578973734) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391797) (lf 882786895388934164) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3260777) (lf 846770194608521258) (lf 2617368583)) (node (lf 1053944578863022218) (lf 1008926169741606928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757748243) (lf 8265042163909842763828) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 1004418178912763974) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 89620398587928) (lf 115454895603768) (lf 5301985295)) (node (lf 1499191) (lf 8264979098121896673304) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 9298122893429356281928) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 846751500763332616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 963877534721294388) (lf 14429642887) (lf 14429642887)) (node (lf 11658900734477227884572) (lf 7896107269240841109532) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274567) (lf 1099000913752653832) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 9002812825677532119052) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413179532) (lf 83565836697616) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 57729259986953) (lf 1117010363385823276) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 1004410480452206634) (lf 16040911055) (lf 16040911055)) (node (lf 3473723) (lf 8560172037099036901396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 891810587452309554) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 8043483061248158040088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283332) (lf 1008905280094470196) (lf 16376283332) (lf 16376283332)) (node (lf 66528440393785) (lf 122609640112210) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570453523) (lf 810737553593761820) (lf 909830484996472892) (lf 5570453523)) (node (lf 135801968418983) (lf 8265105198911463276568) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 9150593980134220103758) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 7453367386077380771848) (lf 1007711) (lf 1007711))) (node (node (lf 720660063086346376) (lf 900822190994817082) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2105505) (lf 1008892085954936860) (lf 2105505) (lf 2105505)) (node (lf 66528037642341) (lf 1004418175020449804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 7748515293456293724172) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 1008892084880637968) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 1008905279020367918) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 97862910967858) (lf 7986896947) (lf 7986896947)) (node (lf 3293511) (lf 7305676356389798494246) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 7453286337776762372134) (lf 90117)) (node (lf 2214830105) (lf 102258474057744) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 1008906378532012078) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 122608163455032) (lf 16846332147) (lf 16846332147))) (node (node (lf 9740205143287027277828) (lf 3252619) (lf 7231970451485188653106) (lf 9740205143287027277828)) (node (lf 63225878454323) (lf 83565971079192) (lf 63225878454323) (lf 63225878454323)) (node (lf 16376168596) (lf 9298276004821570879540) (lf 16376168596) (lf 16376168596)) (node (lf 8121131065) (lf 1099000918718709842) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 1098981670956793916) (lf 12013723795)) (node (lf 135252212596886) (lf 981868289167409176) (lf 135252212596886) (lf 135252212596886)) (node (lf 843877) (lf 1008923971792142422) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 891787499184635912) (lf 2105595) (lf 2105595))) (node (node (lf 87971199090824) (lf 102265521045562) (lf 87971199090824) (lf 87971199090824)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 13282196226605860044872) (lf 1062926485121916940) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3342681) (lf 7305793449980110340134) (lf 1335435)) (node (lf 160532187676676) (lf 900818886352863248) (lf 160532187676676) (lf 160532187676676)) (node (lf 13624713357) (lf 1117005965339246638) (lf 13624713357) (lf 13624713357)) (node (lf 112434676557187077582389300) (lf 134155384815672) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9597722763) (lf 3359103) (lf 8707908135768241799218) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 963853888912736280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120967255) (lf 1116992771199991862) (lf 8120967255) (lf 8120967255)) (node (lf 8255332443) (lf 7305541231908302716936) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268876947) (lf 102265520603180) (lf 9003074065242245660740) (lf 10268876947)) (node (lf 94902964506261946789871642) (lf 1116978477548273692) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 122606687084582) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 7305577262904345001996) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 1135020366734786638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 963869282075574316) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1004413777510744084) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 8707628896098669903892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 15570616456) (lf 981894675969933328) (lf 15570616456) (lf 15570616456)) (node (lf 13893165199) (lf 8264961099116549947444) (lf 13893165199) (lf 13893165199)) (node (lf 16712114357) (lf 107758515617860) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887652990688889487364) (lf 117658683621392) (lf 1062957271447273528) (lf 9887652990688889487364)) (node (lf 7852171285) (lf 6863008534118911098904) (lf 7852171285) (lf 7852171285)) (node (lf 51133398212635) (lf 9298167921729048674362) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 6567806576947399835656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 109962102112302) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 810733702350274588) (lf 1548349) (lf 1548349)) (node (lf 827461) (lf 891787499385962504) (lf 827461) (lf 827461)) (node (lf 3326211) (lf 7231889365801174908940) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 123158389456992) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489772093634) (lf 927851479636181036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484331) (lf 1004411579695415334) (lf 16980484331) (lf 16980484331)) (node (lf 3473719) (lf 1062930883168108564) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 8560172049193664806954) (lf 9597689991)) (node (lf 59927477723179) (lf 1135030259721961488) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698602707) (lf 927840486801653812) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 963859940656201752) (lf 1062977062656868408) (lf 18143082815497)) (node (lf 65424767508519) (lf 8043681219631762702360) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846287716380) (lf 1008916275210747976) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975724) (lf 1044909887320424456) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1677910037) (lf 1135006073083625524) (lf 1677910037) (lf 1677910037)) (node (lf 103916399665309) (lf 9298059818845317169180) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577798375) (lf 765688908842614796) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 945832893065134092) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 963853888912556048) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 1135026961187029036) (lf 13490512069) (lf 13490512069)) (node (lf 13577380161132323242088) (lf 93464864456746) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3547567) (lf 8560199058696801173524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 9002812839971183280166) (lf 155655)) (node (lf 6509830169) (lf 123151745122320) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 1008908577555300398) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 108858027065400) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268778629) (lf 3424633) (lf 8707709977384637136946) (lf 10268778629)) (node (lf 11289920813158069854226) (lf 900803493190008856) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7986667591) (lf 7896107283534492270646) (lf 7986667591) (lf 7986667591)) (node (lf 136905775554793) (lf 134148203995228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 7453376426261984362564) (lf 14161436819)) (node (lf 66524279136309) (lf 9150593950447406153752) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 1135024762163953750) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 9002920909869565952008) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 963880282359513160) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 109955994992684) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 1004396185324437524) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 8707908114877520871436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3490139) (lf 8707745999584586399782) (lf 1089541)) (node (lf 1315106070263595012) (lf 1008905279020367888) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1941645) (lf 1117010363385823278) (lf 1941645) (lf 1941645)) (node (lf 13724936103172250566708) (lf 1004413780195098684) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476787339) (lf 3506559) (lf 891816085010481208) (lf 11476787339)) (node (lf 31339638579221) (lf 1116976278525034520) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120885273) (lf 900822187572265018) (lf 8120885273) (lf 8120885273)) (node (lf 16980599019) (lf 8559919828922833928200) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339658901) (lf 117658683621420) (lf 9003056051943247773766) (lf 99516339658901)) (node (lf 103916399648939) (lf 900805692213280796) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 630578720997998600) (lf 1990819) (lf 1990819)) (node (lf 2105597) (lf 8559955859918876213260) (lf 2105597) (lf 2105597))) (node (node (lf 18143888187405) (lf 117658683834454) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883271) (lf 1116991671687872556) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 122605479362580) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 7305712375291212873748) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 909820588183715882) (lf 13221666949)) (node (lf 10994736874783114616842) (lf 1135017065582231568) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1695945) (lf 8043618184630142189620) (lf 1695945) (lf 1695945)) (node (lf 16443547829) (lf 1062957271447494724) (lf 16443547829) (lf 16443547829))) (node (node (lf 85771370446980) (lf 136350381572112) (lf 1062958370958917688) (lf 85771370446980)) (node (lf 134702322573461) (lf 819738702581776408) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126021967331868874) (lf 8043708267617806041160) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672658419772) (lf 7305676339897124077576) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 123156241842222) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 8264961085922410414108) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 945830694914506760) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 8707628891700623392780) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 1135030264486920288) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 1117002666804314156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 122606687322150) (lf 7584211051) (lf 7584211051)) (node (lf 3211577) (lf 7453331363877431509012) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8707755008982864412714) (lf 11208351879)) (node (lf 7315234829) (lf 702645107840745496) (lf 7315234829) (lf 7315234829)) (node (lf 14698569875) (lf 963869283820683316) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 122609103241290) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 89620399128600) (lf 7748515319844572790844) (lf 1224996691971784712)) (node (lf 65424633258007) (lf 9298059816646293913624) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 1135017065582559304) (lf 778331) (lf 778331)) (node (lf 1139548161054703804) (lf 7305757404690416893960) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1677893641) (lf 900819991971561526) (lf 1677893641) (lf 1677893641)) (node (lf 16980091037) (lf 8265105201110486532124) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 122604942196748) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 1098955282677432332) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 1116976278524854288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 136347495825452) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200706664) (lf 1098971775352168490) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260741) (lf 1098959680724238356) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 91265639579686) (lf 1138821)) (node (lf 15100813469) (lf 98959536537616) (lf 15100813469) (lf 15100813469)) (node (lf 15772246155) (lf 963880277192015918) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 122609640030264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 3219847) (lf 9002893911361545863218) (lf 1138699)) (node (lf 133602945179827) (lf 1008889885857513496) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 8265069186607118663734) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477940) (lf 1099005867393450088) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 15944596496389) (lf 1116999920441557020) (lf 9002902928456405270596) (lf 15944596496389)) (node (lf 1405189058262908980) (lf 9298275989428408090648) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1925349) (lf 9298167939321234718810) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 8707908112678497615880) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 109962102440008) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 123151745138732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016073) (lf 81370236256276) (lf 16712016073) (lf 16712016073)) (node (lf 3162407) (lf 747678905762365460) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 891803991859052582) (lf 4630585349)) (node (lf 1324114369164140550) (lf 963870381587218448) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 61028197556295) (lf 1135026961187029038) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549875) (lf 122608163717180) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 89620666875920) (lf 1044938474622779448) (lf 13624500363)) (node (lf 7852171315) (lf 7379508360984463310872) (lf 7852171315) (lf 7852171315)) (node (lf 8120770585) (lf 8265105217603160948794) (lf 8120770585) (lf 8120770585)) (node (lf 16846315707) (lf 6567707497755597504520) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 123158389325868) (lf 9003074068540780544074) (lf 99516339626117)) (node (lf 138001394393259) (lf 85769423536156) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1004393985495842824) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 747674507715854348) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 1116992771199516716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1062972117538930708) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 8707664924895688933396) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1062942977796014122) (lf 1543577607)) (node (lf 128655344099490) (lf 117655261069328) (lf 128655344099490) (lf 128655344099490)) (node (lf 15034073288) (lf 9297996781644673400884) (lf 15034073288) (lf 15034073288)) (node (lf 8121147479) (lf 909835982755938374) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 89620398571544) (lf 1044946171204288568) (lf 3154255887)) (node (lf 134152566751380) (lf 7600896311467144855576) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956382669815962) (lf 8265105225299742343240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 7231925392399170682888) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 138549404860462) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810925) (lf 8264979100320919928860) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1044957718224109576) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7231925394598193938444) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228692) (lf 138551552344176) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 40136939708425) (lf 1135020364117164076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 1004400584847409194) (lf 7449927727) (lf 7449927727)) (node (lf 3359035) (lf 9002857866071852417044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 9003074050948594499626) (lf 13356032135)) (node (lf 61026049810471) (lf 7379400274593406222360) (lf 61026049810471) (lf 61026049810471)) (node (lf 14161584277) (lf 981883682330198068) (lf 14161584277) (lf 14161584277)) (node (lf 9150697582724241866934) (lf 1098989367538212938) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 9002893916859104002108) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 9150512885654113337368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 9150548944137946316878) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 8707709954294892953608) (lf 1056863) (lf 1056863))) (node (node (lf 3825410057) (lf 100066497790006) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 8265123215508996046876) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1004411577950584844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8707709956493916209164) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 810733698323546128) (lf 1826977) (lf 1826977)) (node (lf 128106595131529) (lf 900818886352863278) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679251) (lf 1004410480989077554) (lf 7852679251) (lf 7852679251)) (node (lf 3211591) (lf 765703199876530214) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 846767995585265702) (lf 1138823)) (node (lf 1368227) (lf 123151745138704) (lf 1368227) (lf 1368227)) (node (lf 1663173) (lf 1117002666804314158) (lf 1663173) (lf 1663173)) (node (lf 68727597867061) (lf 127558314950712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033287691) (lf 3441021) (lf 9002920932959310135346) (lf 5033287691)) (node (lf 133603213598867) (lf 810731499300438040) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951382) (lf 9150566945342316298294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 6272523563778688778248) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 4496670764) (lf 1062957271447470148) (lf 10182836929063844724740)) (node (lf 1531963) (lf 963856087935975452) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1117015860944175200) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 6567707499954620760076) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1135017068199903304) (lf 14698111123) (lf 14698111123)) (node (lf 15369576645) (lf 819754091852234796) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 1004410478975811604) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 765693304271880212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 172037) (lf 3375457) (lf 7231925411090868355114) (lf 172037)) (node (lf 1368201) (lf 1008908577555300368) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 136347495825454) (lf 13893198023) (lf 13893198023)) (node (lf 16980582645) (lf 909834883244310596) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944059559941) (lf 100066497314832) (lf 909834881834975288) (lf 15944059559941)) (node (lf 7852204085) (lf 8264952076524132401176) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248285069336) (lf 9150566947541339553850) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 9298289549712696230074) (lf 7305577260705321746440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6641530511650192507012) (lf 138549404860460) (lf 1099008059235991644) (lf 6641530511650192507012)) (node (lf 1126003273486450858) (lf 7600869292068403839004) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315693637) (lf 74773166489608) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 8707610877302113878028) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 1117012565295038554) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 1008908577555300396) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 122606687027238) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424565) (lf 891794094777892884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 8560136020396645777450) (lf 4764852231)) (node (lf 4094009387) (lf 1117012562409111568) (lf 4094009387) (lf 4094009387)) (node (lf 12470512453668972421186) (lf 900818889037381684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798647) (lf 122608834805830) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 107212584632344) (lf 1062964968028782648) (lf 13892706443)) (node (lf 31339772796967) (lf 837753101091291160) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 8265123239698251857992) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 882780298319167496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 981891933230809140) (lf 14429905047) (lf 14429905047)) (node (lf 11658900734476825231388) (lf 8043681221830785957916) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7047274535) (lf 666609717040283660) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 846753699786588172) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 83565970915344) (lf 270351) (lf 270351)) (node (lf 7047028805) (lf 1135024762163740716) (lf 7047028805) (lf 7047028805)) (node (lf 131407344877774) (lf 1004411579963850794) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506491) (lf 8707745989688981749780) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 97862709346354) (lf 9739988966106397196292)) (node (lf 1466419) (lf 8264843990133075312664) (lf 1466419) (lf 1466419)) (node (lf 14094467220) (lf 9150593965840568942644) (lf 14094467220) (lf 14094467220)) (node (lf 8121147497) (lf 1044950569250971730) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 8560199080687033729084) (lf 10134659219)) (node (lf 135801968418967) (lf 963853890657894424) (lf 135801968418967) (lf 135801968418967)) (node (lf 8657838173) (lf 9298167932724164952142) (lf 8657838173) (lf 8657838173)) (node (lf 974959) (lf 882780299929878536) (lf 974959) (lf 974959))) (node (node (lf 720660063086346376) (lf 927843788759089210) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17181409440) (lf 9150593952646429409308) (lf 17181409440) (lf 17181409440)) (node (lf 66528037642313) (lf 76972190040076) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 882782498953134092) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 1116978477548142608) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 98963563118638) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 122607492628530) (lf 8255332435) (lf 8255332435)) (node (lf 3342663) (lf 8707628905994274553894) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 7748434242956652068902) (lf 155653)) (node (lf 2214830097) (lf 113254932512784) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 100063074762798) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 107756703440952) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268778631) (lf 3277175) (lf 7305757427780161077298) (lf 10268778631)) (node (lf 63225878470707) (lf 810731499300421656) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 7896044233139708969014) (lf 1761367) (lf 1761367)) (node (lf 8658034745) (lf 127558314950748) (lf 8658034745) (lf 8658034745))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 8707908141265799938108) (lf 14161207443)) (node (lf 135252212498582) (lf 9150566928849641881624) (lf 135252212498582) (lf 135252212498582)) (node (lf 876645) (lf 9150593984532266614870) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 8560181037701221892104) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 1116994973108994106) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 98959536537644) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 1098955282677751820) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7453367402570055188518) (lf 1335443)) (node (lf 160535408967724) (lf 927840484519739408) (lf 160535408967724) (lf 160535408967724)) (node (lf 15906463885) (lf 1135020364117164078) (lf 15906463885) (lf 15906463885)) (node (lf 13724936103172250681396) (lf 882808887433527356) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10403029131) (lf 3383707) (lf 9003056040948131495986) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 981868287690653720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272537) (lf 9298276005921082507318) (lf 6510272537) (lf 6510272537)) (node (lf 8255332411) (lf 7453115184498247565320) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312403) (lf 109962102112300) (lf 1044943972181180486) (lf 10537312403)) (node (lf 94905178124558541550665770) (lf 1134992876326191132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 122608700391487) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 7453151215494289850380) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 47833655336967) (lf 981883680853491756) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726059) (lf 945837291984273428) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 801722101290909716) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 846770192461004842) (lf 13221568645)) (node (lf 1400875) (lf 1008916274136809488) (lf 1400875) (lf 1400875)) (node (lf 16040714383) (lf 819754095744565300) (lf 16040714383) (lf 16040714383)) (node (lf 16980549861) (lf 122608700588100) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652997285959254020) (lf 119857706909712) (lf 1098986069003108408) (lf 9887652997285959254020)) (node (lf 93091568025198314593337364) (lf 7379517368183718068248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 1116994970223247418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 765686707202113544) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 117658683621422) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 9150395794262824747036) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906709733) (lf 1004411577682149384) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 7305676342096147333132) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 1117015863829921888) (lf 103914386186381) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 963880277192015916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 909818390569893926) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 1098959680723943444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 8707746001783609655338) (lf 10134560903)) (node (lf 59926403964941) (lf 136347495825424) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 9298086853637220974644) (lf 16309215443) (lf 16309215443)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 963877532842246168) (lf 1099005860212703288) (lf 10035172900632860393480)) (node (lf 65424767508503) (lf 8265042148516679974936) (lf 65424767508503) (lf 65424767508503)) (node (lf 1567320846489067548) (lf 9150593976835685220424) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445872513900345131196) (lf 1062924286098341896) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301641) (lf 1135006070465912884) (lf 31337759301641) (lf 31337759301641)) (node (lf 139100906021021) (lf 8265069172313467502620) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 801717705861644300) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 76971988418572) (lf 3522833) (lf 3522833))) (node (node (lf 778263) (lf 981868287690473488) (lf 778263) (lf 778263)) (node (lf 128106595147973) (lf 123152819290156) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657386792662171752) (lf 122606955757610) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178821) (lf 9002920916466635718676) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 846767993437749286) (lf 155659)) (node (lf 6509830161) (lf 7516553232) (lf 6509830161) (lf 6509830161)) (node (lf 13893197963) (lf 102262098051118) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 122608834625592) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004101) (lf 3449251) (lf 9002857882564526833714) (lf 13490004101)) (node (lf 11289920815357093109778) (lf 927825091356885016) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 5839052823) (lf 8265042165009354391606) (lf 5839052823) (lf 5839052823)) (node (lf 141303956283625) (lf 134155384815708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 891820484533469252) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 9298167903037351002136) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 9298276023513268551766) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 1044909887320719368) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 963880284506996808) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 113254932529196) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 801722103908155412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 9003056020057410568204) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3539291) (lf 9002893904764476096550) (lf 872488965)) (node (lf 1368103) (lf 98963563118608) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 1135024762163740718) (lf 15906414733) (lf 15906414733)) (node (lf 139104933028083) (lf 945859282216828988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 3539327) (lf 909830483788398648) (lf 13624270987)) (node (lf 64325255864371) (lf 1134990677302951960) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967241) (lf 9150485882748046737466) (lf 8120967241) (lf 8120967241)) (node (lf 16980599003) (lf 8707493781512778776584) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537345173) (lf 117660831105068) (lf 9003074066341757288518) (lf 10537345173)) (node (lf 103916399648923) (lf 963856087935991836) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1004379691844468744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 8707529812508821061644) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521677) (lf 1117010366271782998) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768226848834) (lf 1135006070465789996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250155) (lf 1044916484390510612) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 7453286327881157722132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3260771) (lf 945849385739550762) (lf 882786900221427845)) (node (lf 10994736881380184383498) (lf 1008919572671741968) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1843407) (lf 8264979113515059462196) (lf 1843407) (lf 1843407)) (node (lf 9298276040563618513076) (lf 1062972120760156228) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1171471) (lf 136352529055760) (lf 1098987168514752568) (lf 1171471)) (node (lf 134702859460757) (lf 9150404799263056248856) (lf 134702859460757) (lf 134702859460757)) (node (lf 999919527894007962) (lf 8265069196502723313736) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792889672658288700) (lf 8560054936911655288840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 123158389325870) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860077) (lf 9150404801462079504412) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 1004418174752014344) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 9002776796880513089548) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 136350381572208) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 1135017065582231596) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 1044926379995160614) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 846758099980615700) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 1062942977796309034) (lf 13355835527)) (node (lf 59927477723149) (lf 6641530511643681980440) (lf 59927477723149) (lf 59927477723149)) (node (lf 16309182611) (lf 9150548929844295155764) (lf 16309182611) (lf 16309182611)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 83570400452632) (lf 882808887232200764) (lf 1224996691971768328)) (node (lf 65424633159703) (lf 7896134288639582126104) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 9298276015816687157320) (lf 778327) (lf 778327)) (node (lf 1153060609204256956) (lf 7453331357280361742344) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3825410069) (lf 963870386754863158) (lf 3825410069) (lf 3825410069)) (node (lf 1135011022429913244) (lf 963856089681149980) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781959) (lf 882782499154460684) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 7231970430594467725324) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 1134990677302771728) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 138546787516460) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 122607492333618) (lf 1990771) (lf 1990771)) (node (lf 3293509) (lf 8707908119275567382548) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1062940778772758566) (lf 1204357)) (node (lf 1319065) (lf 102258474074128) (lf 1319065) (lf 1319065)) (node (lf 129207314800843) (lf 981894675969933358) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 6174531640) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 3375485) (lf 8707755013380910923826) (lf 2885787659)) (node (lf 102816485367955) (lf 83570400264216) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 8265105215404137693238) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437736) (lf 1099008059235991647) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 8560235113882099269700) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 85764994334748) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990885) (lf 1117012562409291866) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 9003056017858387312648) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 109958679560259) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 7516569644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 122605479067668) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227943) (lf 6936723450620822208532) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3293533) (lf 9003074048749571244070) (lf 1409392645)) (node (lf 12282290311) (lf 1008906378532012048) (lf 12282290311) (lf 12282290311)) (node (lf 43435743043599) (lf 123152819290158) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 1044957721713770556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7453250302387237781643) (lf 10939105296) (lf 1062952873400696888) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 7600869289869380583448) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956272712) (lf 9298122885732774887482) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16846250203) (lf 666607515399782408) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 10939662380) (lf 9003074072938827055186) (lf 10537312389)) (node (lf 102816351084699) (lf 1116978477548290076) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 765686709819359240) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 6936723446222775697420) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 1008926174237950042) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 900822184887795756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930667) (lf 1099000914557960212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 9002812830075578630164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1098971775351849002) (lf 2617319431)) (node (lf 128654337392778) (lf 1117010363385823248) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728595) (lf 7896107282434980642868) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 83567380365336) (lf 1062960569982206008) (lf 5301739535)) (node (lf 1098981675319574676) (lf 7896044216647034552344) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 68725987057755) (lf 963880278936961096) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 8707664918298619166728) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 819754099167117364) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 9150422815860589019164) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449944167) (lf 1062924286098661384) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 8560090967907697573900) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413228684) (lf 1135043456478969976) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7047028807) (lf 1008923970718318636) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 122606955462698) (lf 7449731119) (lf 7449731119)) (node (lf 3391803) (lf 7305793440084505690132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 846774590507515954) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 7600761203478323494936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400341) (lf 9150566944242804670516) (lf 16443400341) (lf 16443400341)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 89620667007004) (lf 891816086486958140) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9298086838244058185752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 8265123242996786741326) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 9002857859474782650376) (lf 1007735) (lf 1007735))) (node (node (lf 84122774184073) (lf 1135007172595253302) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548449) (lf 981870488190664732) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 909804096918732812) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 9002857861673805905932) (lf 3473693) (lf 3473693))) (node (node (lf 1269911) (lf 900805692213133328) (lf 1269911) (lf 1269911)) (node (lf 15638012041) (lf 927840484519739438) (lf 15638012041) (lf 15638012041)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219)) (node (lf 3227975) (lf 6936741474914936373286) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 8560136018197622521894) (lf 1204359)) (node (lf 1400995) (lf 136347495284752) (lf 1400995) (lf 1400995)) (node (lf 1941707) (lf 1135017065582231598) (lf 1941707) (lf 1941707)) (node (lf 66528306044981) (lf 129749620613176) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2885902347) (lf 3473789) (lf 9002956961756329164850) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 819738698689396760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 9298140897932261146678) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615731) (lf 630578718380752904) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931262867980292) (lf 98966985670700) (lf 1098986069003305028) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 981870486713892892) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1135030259722092640) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 666609714423037964) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1135017070347386952) (lf 12550627467) (lf 12550627467)) (node (lf 13490495621) (lf 837768490630152236) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 891794096455729172) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 6936741465019331723284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 801734198334734378) (lf 4630683653)) (node (lf 1908903) (lf 1116994970222805008) (lf 1908903) (lf 1908903)) (node (lf 16040714443) (lf 138546787516462) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028021) (lf 1004413780731969604) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 24740152582149) (lf 102265520603152) (lf 945863679390810168) (lf 24740152582149)) (node (lf 64325255864341) (lf 810731503327019032) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 9298140900131284402234) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 666607517815701512) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 98966985670702) (lf 9003074085033454960744) (lf 1237015)) (node (lf 1126003273486450842) (lf 7896017197248293535772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 893029) (lf 122604673761288) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 6567806579146423091212) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 1117012567442522202) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 102262098051116) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 1004406082137194534) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 909808493555810324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 8707709972986590625834) (lf 2617434119)) (node (lf 3020251149) (lf 1135026961187029008) (lf 3020251149) (lf 3020251149)) (node (lf 12470404365078690807826) (lf 9298059832039456702516) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 1044943972181205062) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 819744752580083736) (lf 127550328897592) (lf 13892706439)) (node (lf 31339772796951) (lf 9150422813661565763608) (lf 31339772796951) (lf 31339772796951)) (node (lf 1567320846489067610) (lf 981894677446475848) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224719037) (lf 891787497708126216) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026202252887867526) (lf 1008905283517022260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107381) (lf 8265042150715703230492) (lf 12685107381) (lf 12685107381)) (node (lf 7986798631) (lf 1004384090159480844) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 882782497342423052) (lf 3408145) (lf 3408145))) (node (node (lf 778273) (lf 810731499300257808) (lf 778273) (lf 778273)) (node (lf 4899512329) (lf 1008926169741606956) (lf 4899512329) (lf 4899512329)) (node (lf 62129856946281) (lf 909820589593149482) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522875) (lf 8560181044298291658772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 1044932977064607794) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 702645112269930520) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376283284) (lf 9298167918430513791028) (lf 16376283284) (lf 16376283284)) (node (lf 8121147449) (lf 1044957723190165586) (lf 8121147449) (lf 8121147449))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 945859282015502396) (lf 10403094675)) (node (lf 135801968320663) (lf 9150548914451132366872) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321697) (lf 8265123247394833252438) (lf 6510321697) (lf 6510321697)) (node (lf 974943) (lf 8560172030501967134728) (lf 974943) (lf 974943))) (node (node (lf 87971199107220) (lf 963877535123947578) (lf 87971199107220) (lf 87971199107220)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 122604942491660) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 8560172032700990390284) (lf 3408159) (lf 3408159))) (node (node (lf 1826967) (lf 1134992876326060048) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 1116991671687872558) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 1044957721042681906) (lf 8255332403) (lf 8255332403)) (node (lf 3162443) (lf 801731996895559718) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 801731999311478822) (lf 548869)) (node (lf 6509830173) (lf 117653515894800) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1116992771199516718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 107758515421240) (lf 16443662515) (lf 16443662515))) (node (node (lf 110511187370119) (lf 3375481) (lf 846774592655032370) (lf 110511187370119)) (node (lf 63225878437907) (lf 819738698689380376) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839151175) (lf 8264979114614571089974) (lf 5839151175) (lf 5839151175)) (node (lf 8121032761) (lf 129749620613212) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 981874339434151964) (lf 9003056046445689634876) (lf 12013756563)) (node (lf 1107986125593821334) (lf 9298140881439586730008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 9298167937122211463254) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 8707754990291166740488) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 1135009371618508858) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 100059182383148) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1099000914021089292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 1062926485121892364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3391835) (lf 882796792604295206) (lf 1597587)) (node (lf 160535408902148) (lf 963869282075574288) (lf 160535408902148) (lf 160535408902148)) (node (lf 1941701) (lf 1008923970718318638) (lf 1941701) (lf 1941701)) (node (lf 13724918087124272316468) (lf 1004410481660166204) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 3408255) (lf 9003074055346641010738) (lf 11476770955)) (node (lf 1482805) (lf 1008889885857529880) (lf 1482805) (lf 1482805)) (node (lf 8120885321) (lf 7896107285733515526202) (lf 8120885321) (lf 8120885321)) (node (lf 8255135803) (lf 7748263089678137262088) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925139) (lf 109964249595948) (lf 1062958370959097926) (lf 12147925139)) (node (lf 94905178124558541550665754) (lf 810733698323693596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 14966030399) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 7748299120674179547148) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944730714125) (lf 1008923975214694486) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 1008905279020367916) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 1004418175557320724) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 6936777493816350752788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 882798990016839722) (lf 10000375941)) (node (lf 32438747504683) (lf 109958679560208) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 7379535397975390371892) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664461493) (lf 1044942872669577284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537246859) (lf 123156241842192) (lf 909835981346619448) (lf 10537246859)) (node (lf 103915996995733) (lf 7896026202248525037592) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357895706) (lf 9298276008120105762874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 6936741458422261956616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175955) (lf 117660831105070) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 9297969746852769595420) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 909801897895477256) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 765688908641288204) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 1008916274136809516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371817700) (lf 1004413778718703654) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522871) (lf 7231970434992514236436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 9002893906963499352106) (lf 11208302727)) (node (lf 4094009357) (lf 1135043453861691408) (lf 4094009357) (lf 4094009357)) (node (lf 14430134419) (lf 8043744285419708792884) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 945866978798223434) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 981891931351760920) (lf 1099008059235991608) (lf 1224988445433233416)) (node (lf 30239992635415) (lf 900803495874592792) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 9298167929425630068808) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 1098953083654176776) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1677910025) (lf 1135014320561684532) (lf 1677910025) (lf 1677910025)) (node (lf 12685058205) (lf 9150512887853136592924) (lf 12685058205) (lf 12685058205)) (node (lf 15638257831) (lf 1004400582834143244) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 1044912086343680012) (lf 3178773) (lf 3178773))) (node (node (lf 516111) (lf 1008889885857349648) (lf 516111) (lf 516111)) (node (lf 110514274869385) (lf 1117015860944044076) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200723052) (lf 1044957720505810986) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195205) (lf 1044916484390486036) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 9518817189505810874372) (lf 3539279) (lf 882796790993584166) (lf 9518817189505810874372)) (node (lf 10805813401) (lf 136347495268368) (lf 10805813401) (lf 10805813401)) (node (lf 15772377291) (lf 1116994970222805038) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 111057050353720) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490135177) (lf 3539321) (lf 8560172053591711318066) (lf 13490135177)) (node (lf 102816619602099) (lf 963853888912719896) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 900819988549009462) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284712) (lf 1062977062656868447) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 89620667564060) (lf 8560181070686570725444) (lf 1220629)) (node (lf 66524279119897) (lf 1116976278525575192) (lf 66524279119897) (lf 66524279119897)) (node (lf 13060808272824844976194) (lf 1008926170815397978) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056415) (lf 1062924286098636808) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 1008916278633300040) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259681833026) (lf 117653515911212) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16712016101) (lf 1004400583371014164) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 9003074034455920082956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 7453376409769309945894) (lf 1409359877)) (node (lf 56628540203047) (lf 1116991671687872528) (lf 56628540203047) (lf 56628540203047)) (node (lf 129755929673868) (lf 1008926169741606958) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712114419) (lf 1004418178241675324) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 10939293740) (lf 945859281344233528) (lf 11476885643)) (node (lf 4094074931) (lf 6715425574329711493144) (lf 4094074931) (lf 4094074931)) (node (lf 6510157849) (lf 9298059835337991585850) (lf 6510157849) (lf 6510157849)) (node (lf 16980598971) (lf 9002641686692668473352) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876933) (lf 119857706909740) (lf 1062960569982353482) (lf 10268876933)) (node (lf 138001394393267) (lf 981870486713909276) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 666607518017028104) (lf 1876069) (lf 1876069)) (node (lf 2105593) (lf 9002677717688710758412) (lf 2105593) (lf 2105593))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 1008906378532012076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772246187) (lf 1044957719029415956) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 801722103706828820) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3309923) (lf 93464662835242) (lf 1105927)) (node (lf 129205167022219) (lf 1117005965339246608) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101190345) (lf 837768494254080052) (lf 15101190345) (lf 15101190345)) (node (lf 2023543) (lf 1098986069003329604) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 138549404860432) (lf 945866977925742648) (lf 1140973579)) (node (lf 103366241173652) (lf 9297978751853001097240) (lf 103366241173652) (lf 103366241173652)) (node (lf 1126021967331868826) (lf 9150512912042392404040) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672121417788) (lf 8707628889501600137224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282175639) (lf 10939662382) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860061) (lf 7379535384781250838556) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 122604674056200) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 801717703244398604) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 136352529055856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899528773) (lf 1008919572671741996) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 1062972118746890278) (lf 7584211023) (lf 7584211023)) (node (lf 3309881) (lf 8560136008302017871892) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 1098971775352143914) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 6715317487938654404632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929206034056095482002) (lf 9298122882434240004148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 8560172059089269456956) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 8265069170114444247064) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 8043744299713359953998) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 846751502910849032) (lf 1056891) (lf 1056891))) (node (node (lf 2214797321) (lf 963877534855512118) (lf 2214797321) (lf 2214797321)) (node (lf 516155) (lf 9150548916650155622428) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1004410478438940684) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 846753701934104588) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 85764859985936) (lf 1319063) (lf 1319063)) (node (lf 15638012101) (lf 1135043453861691436) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 1004406082942500914) (lf 7986913395) (lf 7986913395)) (node (lf 3342661) (lf 9003074038853966594068) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 7231970444888118886438) (lf 1335429)) (node (lf 15100813465) (lf 109955994992656) (lf 15100813465) (lf 15100813465)) (node (lf 129206509461643) (lf 1008916274136809518) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727329415221) (lf 14966030392) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033271307) (lf 3391869) (lf 9002902918560800620594) (lf 5033271307)) (node (lf 133603213615283) (lf 1116976278525018136) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 9150548930943806783542) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477928) (lf 1099008066416705644) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182728842672787832836) (lf 1135014318951071772) (lf 8707809066472044118084) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 810733698323677212) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876163) (lf 1135026961187209306) (lf 1876163) (lf 1876163)) (node (lf 1153058960071049438) (lf 9003074032256896827400) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698127515) (lf 1117002669690388552) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 136347495284780) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 1004406080929234964) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 7231871355800711905300) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3342685) (lf 801734195918815274) (lf 106501)) (node (lf 15503646887) (lf 1116992771199516688) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 1117015860944044078) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662517) (lf 891820484734795844) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 10939121680) (lf 1098981670956531768) (lf 1155085)) (node (lf 4094107701) (lf 7896017195049270280216) (lf 4094107701) (lf 4094107701)) (node (lf 1549291054145536024) (lf 8265123232001670463546) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16846250171) (lf 6936642379230459625480) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 136350381572140) (lf 1062977062656868444) (lf 12147990677)) (node (lf 138001260109995) (lf 6862999529118679597084) (lf 138001260109995) (lf 138001260109995)) (node (lf 860261) (lf 801715506838388744) (lf 860261) (lf 860261)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 1008926176385433690) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 963872580610506796) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722712109) (lf 1004396186532397094) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375413) (lf 846758097833099284) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 7231970447087142141994) (lf 4764803079)) (node (lf 1053944578863022218) (lf 1135024762163740688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 8043681235024925491252) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896983) (lf 945864779774967878) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154239499) (lf 107212584615960) (lf 1098989367538040888) (lf 3154239499)) (node (lf 134153036538004) (lf 8043618169236979400728) (lf 134153036538004) (lf 134153036538004)) (node (lf 53332555816989) (lf 9150548940839411433544) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 9002812823478508863496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 837768497676632116) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 7600959364060951412764) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 1098953083654496264) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 8707664920497642422284) (lf 3293453) (lf 3293453))) (node (node (lf 846763051944411276) (lf 702645106632753168) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4899528713) (lf 117655261069356) (lf 4899528713) (lf 4899528713)) (node (lf 16040943823) (lf 882798991828877354) (lf 16040943823) (lf 16040943823)) (node (lf 3440955) (lf 882786896999645204) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3506545) (lf 882803388063350834) (lf 1122313)) (node (lf 11142328850567594852366) (lf 7895909108658213191704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443285653) (lf 9298140896832749518900) (lf 16443285653) (lf 16443285653)) (node (lf 8121147509) (lf 115455097012306) (lf 8121147509) (lf 8121147509))) (node (node (lf 5570207763) (lf 89620667023388) (lf 8560181066288524214332) (lf 5570207763)) (node (lf 100617327796375) (lf 8043744270026546003992) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 1008919573745631310) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 7305793433487435923464) (lf 1007727) (lf 1007727))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 88520954912905) (lf 88520954912905)) (node (lf 2105533) (lf 9150566931048665137180) (lf 2105533) (lf 2105533)) (node (lf 66528037642343) (lf 945832893937762316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 981870486713761808) (lf 1269903) (lf 1269903)) (node (lf 1044945627757707400) (lf 981883680853491758) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986896979) (lf 1004418177570586674) (lf 7986896979) (lf 7986896979)) (node (lf 3260743) (lf 7231889380094826070054) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 8707709970787567370278) (lf 1335431)) (node (lf 1466531) (lf 819754091852234768) (lf 1466531) (lf 1466531)) (node (lf 1663117) (lf 981897974504865838) (lf 1663117) (lf 1663117)) (node (lf 68727329300533) (lf 129757338239032) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5033385995) (lf 3506557) (lf 1044932977064902706) (lf 5033385995)) (node (lf 8929061901273753084066) (lf 837753097467314200) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 9150593966940080570422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 6936606350433440595976) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331460) (lf 98960543219756) (lf 8707908145663846449220) (lf 10182836931263069331460)) (node (lf 32439015923739) (lf 1008892084880769052) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 9298276029010826690656) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 6936642381429482881036) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 1008919577168183374) (lf 14698111115) (lf 14698111115)) (node (lf 1876165) (lf 900818886352863276) (lf 1876165) (lf 1876165)) (node (lf 16040960235) (lf 1004411578487455764) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 7231889370199221420052) (lf 3244331) (lf 3244331)))) (node (node (node (lf 565253) (lf 3473761) (lf 8560090984400371990570) (lf 565253)) (node (lf 15637733513) (lf 1135009369000722448) (lf 15637733513) (lf 15637733513)) (node (lf 13893197967) (lf 1135043453861691438) (lf 13893197967) (lf 13893197967)) (node (lf 16712114405) (lf 945863680263340100) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957921293) (lf 109962102112272) (lf 107758314094648) (lf 24740957921293)) (node (lf 4094074901) (lf 9150395792063801491480) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 1008908578629353530) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 8707529810309797806088) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910035) (lf 100066497314862) (lf 1677910035) (lf 1677910035)) (node (lf 1126003273486385306) (lf 8043591149838238384156) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852564549) (lf 882780300131205128) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 765688906225369100) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 1135026965952036954) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 1116994970222805036) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144620) (lf 882796792805621798) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408183) (lf 81370034929684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 7305793452179133595690) (lf 4764917767)) (node (lf 7315234859) (lf 123152819290128) (lf 7315234859) (lf 7315234859)) (node (lf 12470512451469747699730) (lf 8043708256622689763380) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113038991888536552793096246) (lf 1044957722384859206) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 113259295359110) (lf 837759151089598488) (lf 129749620588600) (lf 113259295359110)) (node (lf 65424767508531) (lf 9297996766251510611992) (lf 65424767508531) (lf 65424767508531)) (node (lf 1567305453124927516) (lf 9150566955237920948296) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224653501) (lf 909801896486043656) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 900805694897848348) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 747674510333100044) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 891789696731381772) (lf 3440913) (lf 3440913))) (node (node (lf 221207) (lf 819738698689216528) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 119854284357676) (lf 57729259970569) (lf 57729259970569)) (node (lf 70926084186217) (lf 1004413778987139114) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277117) (lf 8707754996888236507156) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 1062947375842525234) (lf 9740205143286557491204)) (node (lf 30240126951443) (lf 9150287705672744402968) (lf 30240126951443) (lf 30240126951443)) (node (lf 134154513055892) (lf 1116991671688364084) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121131113) (lf 1062964968028889170) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013707411) (lf 900809546141335580) (lf 1044938474623041596) (lf 12013707411)) (node (lf 100617260679318) (lf 9298122867041077215256) (lf 100617260679318) (lf 100617260679318)) (node (lf 12987084341976450695200) (lf 9150566962934502342742) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 8707745983091911983112) (lf 909407) (lf 909407))) (node (node (lf 84122707067016) (lf 1008908582051905594) (lf 84122707067016) (lf 84122707067016)) (node (lf 581699) (lf 1116978477548830748) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 1044912086343999500) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440927) (lf 8707745985290935238668) (lf 3440927) (lf 3440927))) (node (node (lf 999887088542466190) (lf 3087368208) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175328519692063694914) (lf 1135006070465789998) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 1062972119552196658) (lf 7718199347) (lf 7718199347)) (node (lf 3195211) (lf 6936777503711955402790) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47628f3c4f323cd112627b844884a308741284255843a095294ec21d04a5132e27984ca88330e2420c4239843608e28a9c0ab22a50a7610f829c8543087c150446f871611ba1e4c3870791127e27a849e893b13d424e449b89ea126a152c21f05490a7e10f829e8547087c1514259843a09621e5c38707950f1e1c383c687870e1c1e143c5870e0f1224bc4f5092d126627a849889a713cc26944cf89e6133a266c4f30999134627984d0a50b0e1c9424257843a095a8d1c4f52345076610f81d8a537151c3265299825a05ea3bec77d03d54a5e01e8394a52b147432647c1911a1f02949c06b03fd4a469468626a51f189c1ca928d8fda21fa945c0ab04a94a262b785670d214a1e033807307ed4a16039857107950e561be8394a507199c940c14f060549fe0c481baa4fb081c42281bb0ef31f8c3bc527b8d5e0cea0dcc0bf23de06e293cc14f05fd222e446888aa4ef49dc93c81b3036a3a6293ccebd035e3aa293bceb71d3e06c477752758e0a1c2c371527386fa00f408d9221072949c627a866d07761272937c3890b5e14b2936c0472329140610b8500a4d7166c04a850f049621443d2c7e10f4949a60f981fd02f1499e92f820f03ea074a932c19d067d498e383859f0dd149862b7856b0e2d497e1078178a4bb1abc19e525b8b36098c8e752598e560dea3a6c8390e99462e10a836906f51ea68c587a8a4af034c13c52558aba17e4174850f04661d1442852538d5e0cfa928c19503a9095e2d780b304ad493e38d861b0d99493629a8580a4970254126473584ca1cd2924d15107ed491e53080bf16f549165f08b77017e296a921c4b319a549065b78bd9017e295291fc4ab094a12a4672523d94fe27ac05f8a96a47705cc0b58f1ca4730f7c29a8394a46f1c2c3818696a46b1c74366523382a2126a918c039072d48be0f681f502f548b6050824ca457181423d43978a760e5a39ac53b0b360df404a80390e691fb641c87eca45307b40fa8180a44f467408d476d90721db2912c54b0dc21932911c37d036246ac8ee92218fde1dbe3f0876ea43f146c28e86ba8f3f1cc410c837a8f2b1cac3744761841a1c9427485d106e6034c18d883b107e229443a877b0f52228c3b08873243a09e407480eb0bce17a4122855b00aa0254016859b0a6209343d1879f1072220c39f884b0f2a003c2878233028e19640f58701030a1a6c19f521d8ba20dcc0698276a437225c44c886ea43317442de85e6a42f13a439284fea42b14f42cd80952396092c909d1850f0d48468f987270e2d483e1c384f709ea0f2a906c17302d63ee2905c0a104951ece44887b28307150429e912282ff05fc0f78182a413042c23742f386e20bca903c7490fcd0e4e0198392a40b13d48ae8029032207fa901c8a50f51480627484ff037247fe41e91fd91321dca8fdc21523f305440c051f78bd247d68c58808a3e71aac354852ca3e3169c2ed51ef83c203a28f6c6ad0dd147ae0c584c6a3d317442f451e78d6211a42674841908621028f2c04701f600a242ac14f10a9478e353818f064d47862788500a3bf18ec37341d98c22042c15041d783ae07b40ec51cf8a1e473c2e051dd856a03d408e51db8a6e08a28ecc55f00c20eca8c8c7890e93224c3a44855842a060239cc45508f11a663f3873910aa464234ac6990e0a1a528ebc8630f15475636185c0a3a71fc43f2438f86fa0e3a8e8c5170a220fac1e351cf90be224442351cd8d8618a28e5c03704d608aa8e4c5990b7d471e0af8090a38b0df41cb51c38b3609942df51c1842a05f28dfc20f02f946f60e680caa377032c0e081c703fd218e4418862a373072c06551b784be089a3a0c7ed0e821e763c782268e7b1cf443e86288e6b09343ce87350fca0e5a8dac67102b60c0a8d7c0a5235d1ff63fe88910fc946ce3fe88910f0d46c601c825d0a86089a8d7c01b0026028c04891ad82ee05d40ff51ab8a7e00f41cb51a98c1e1ae415151a781ee04728d2c541058608aa8d1c67102b6126a8d0c3830be603dc230519f823a46763c6876b90d61daa8cdc0c50ffa22443a851998d161a3438b51978d5a133a8cac0a70195464e2cc85c0a323142c2c051878d6e0cea8b9c0a704a91e4e09d8021019503ee07e80fb03fd1bb62c091870f251bae37587030dd9453e03880288f37087c165914e800f001c00191728e8b1d143cd518f8f321fe641c87f8a2db45b43ce518d8e0217a4451918b914a21b28c4c8910ff91fc639a87f0a30f2244429518591221e728c1c7f30ffd4606001917f8b36092a8bec15103fd1f463a287d0902f1cf440b517b8ab20ec28bcc58122ef1ce442a51758b02142c31047b58e7a1ed23f9c7390fe545ce2cc8402a2e320044418814a2df1ff48b6c89110bd45ae38e85e8900b1d04402516991221e4a8b3c8830f3d4596003800508bd458e0769161907e457e43a8760a2bb05540ac8028a2b7055c0a98028a2b305340a58028a2af034c07541e783ce078435083290d9e45563e988a51129039605f80e4a2a7086c12851518792112c1e5514f81fe181c150514d83de07d40ea514b841e053c0c0514983e207dc0ea5145858243828a1d14522860aec154908ca28b0adc8a251478e06065419e5143a286451616082af2101450e83a82b3216d4506035806f03fd0e461be8390a27f00c401d80371d31) (ReplayFast.packedGroup 6 0x31b643685e6945f4cd45174bfd841e04b40be4a2f945e31ea5d5c191024a074a5a2c477085d28be5d58c7f145e2d1497f8bfd042231b492c8c82a67f1744069880f10121d943d8886d267d31b6392820d269e4a842de8c6d016e4cba9a7c5d101a620ec41f920322be21cc99fd21d267e03a29a6c7050e161ba29a5c75910d14d263348716a68f175421b53458c161c5a9a1c5d504ed4d061089250a67f09942f3533d8b024cee8bb8788a67320143c152018072031263ac6b7067d31b697f914d240213540f6820f18ea2afc2528c6d266f118c267870b0935480697f84d52402075299ad2ff0f3d4cce39491e0a6630d5c7b9532f81a617448ee424b869e092a628c0d301d12d166288b44a65b136c995c71f09fd314697f879f145e314463d5329848a4872628c20525fe31fc5d58bfd0e4a02fc06985d12612477462885b30b7a320c993c6af0f294c960c493238d420ca2990c1d906794c7e2d2929ca2fb13d48be531d8d5a4b9a98dc129024200a2989c24706514bfe97f836b26254c66096817ea62f1ab498ac19725b94c4e6418c7f25fe0d0c1af8bab18a24af45fe5311819204d40e852ff98fe28bc5a2820525fe2d141b08bab17fa3144987c0bf26114c36114930b8f221fba984c0d3048e03a4983d21d260b480c3ad5303a2b60c12980c0d908714bfe5a28c83175628bc5fe8c7f25fb081405f80d30ba21c74962c5bd23b9196e26d85d289a71ae426945d3840e02fc95092c5107e07848af80e884971a840c4836f09b61c7c10384e9107620f43e991fd10d60ca419381bb037a1b3c366917b012a166c2fa80f50b7e217c8c287b3108e092c145865b0ba62132961c5cf25850a6e359819905360d0297dc1d906814be60d084d0a5ef47f43be48a18ef2228297ac18f0d4e0ca2979c1bd255603a2978c39908f14bbe0f881fb02f54bb60a78304a5d7102426652e9885211ea91cd23909fd4b9e0cb84d0a5cb118c26552e38b9e10da970c5710791131e0c584d90d3e131a96fc7e1113d4b7620484d0a5b709ac8e592d9a3ae1702962c20725894b5e107812d03a14b562e792c9086d4b4e20680b4a59b1c7496692a0a57b1a8445685d1048e21b490187d3257a09da0f3c6a10d9e079c44a920304ed4b4643b85e8a59f1024378c1a10d7213422f5c711093917962f586f10bc94b3641e883f10d621cc36786f70bcd4b2e05b92c987f210ba963c5c50c8a1b8a962d2a123fe06f2961c0d5086d4a36946838ea5831ab426852bf8e661f9295ec1e106514aee27f92b9908221da95bc87901d54ad6404875aa567175413c52b190f217a2957c1bd255b03b4955d15f0ee94aa640b87eaa54f1a7c26252a5a4361b3a92bc1fb030148e6367922390d620f290cd2a122c203aa90ac84109fd482e014812302f948060cb8c74a3df018c03281fea3d747bc0de5163a2c64a828efc1eb109d477607485e710f31d9443c51d58a7e4a3a8e6c0c7005146ee06a80eaa3731f7442251a582161844151517b8d9a14e436741b9840a06e28bac047237545ce2999174a2a3081c90048ad8e3a4862455c539239922a629c91d481cb081407248a7806648e2129c21b04a522961b99256872f0df41cb48a384d648521c9c37d0725226601e9222912f1674905489389d647aa448c37f22f5223601d91a4910701048dc4875807a4772421c72723bd20e610e917284ef0dcc13b44078702101a27fc4e909fd0eb61bf83ac87670dfc1d942f586e20bd213cc37304f1100e1c0840285e30dc417842ef86e20bba192c36f064909d61b9827490570e1c8a847e3807a0e4222fc38308bd0ebe1bf83ae87630dfc1d843b586fe0ed222dc38308b511761c1845c898f13ac263443789de10da3bfc7e30efd1f763f187dc8f8f1f8c3e347b18fc61ec23b2c7e30ec907ae42181ea8eef210c3bb480d908620323f0c84310551d8e4218762801f1f8400747918fc21e423acc7e10eb11d3e3f0874e8e7f20e439f4835907220d2410c83910411d5e41c875690e721d4439480b90ea202a3d6c8750f591e9e43a87a68f7722343dd4819911a2062435c899112d209e44c88268fab22643ea47b991321ee2426c8a510991d0e4528742904b22944124809914a20223e9c8a50fa51ef645287bc8cbf21ac32f487d90d621f2419c86b1065207e435881e8fbf21ac3ef47cd90d61f32418c8831061200644188008ea7220c3a9481d912620723e5c8930f95211e44888468e672244399481191222042380c8a90e012216456870090a3229c380484f91561c02426c8a30e01197e442865e8a1f2134287484b9096143a424c8490a1d211e423850e8f0b21442874783909e143a0f5c78303d51e063c081ea8eff1e140f5477b8efe07aa3a1c77b03d5003e3a1800e8e7f1cfc007473b8e76003a39bc737001d1cce399800e8ee7081c27484ff107a22643b981890376225c35086cd107622943e982b5064d4a8e21d841886470dbc191432786de0c9a194c36f0651131627584c4891f13b4247443989de10e2200c381080110161c0840487ff0e041ff446187061182945c21d2515465e27991968a0313c428052638e1a498a919c4f5246549be10e926ea543083490b522d8b3a48b2904c611241146ae1be91aaa39714f48e5529f842647828e8c06923a146a610f91a8a3c70dbc8f151d986fe)) (q (ReplayFast.packedGroup 6 0x54162598b7aaa07150c01f8228aa0315042fa822905161ecc3c354fb81f253eaa7fc543007e089aa7ec741238953ee2ff8460a9f30b6c18a54f782d601fa04cc09900b2003aa7ac3e90b2953ce954845ea9e313b422f54ef8aca1652a76c5450b2953ae0d280caa9d3166c2e0834f24595226a448880a9cf015403f54e58d02189aa71c015003a02423afc7c10ebd53861358226a9bf166c45454dd897e10122dfd1d70b7d536e1ec94c0a9b30314a6bc4d9232553563438580a9a7025c201534b818a4d2c8c954d18f461d5ca37548b8d8e522aa67c52304b153360198395240e01f2a65c7f10fca0e52a64c0330fde1f9c3a7917700fe0c34926548fa53a523c128477b8f821deaa63d1770af9531607f82a4a98751243d488a4a983015c03f54bf807605a4a1a54bd8a461932a5dc03f29734cd411454b780ae05a403f54b5853e0a7428e94b3803a08e2a58c7850f22089aa57c0310566476a424c8490b0152b62cd8846a957167420154a98f0e08a2a53c4b119f9525629982b5292952961d9845f2947205c3fb54a18a6e4cf48ed549f8062476aa4ec4a51a21526e2a082b30451526625584b114a1295652a89eb094a29828c8d191044d525e27780d903d5519e07a82b128cd52562fa9476a92715c40398238a92300ec15c816928cd523e28d948d803608e2a45c53d0456475c8c954898f2208a2a43c17300fd521604b94838f1e1d5c06254818ab20eb2a3fc069079151f6050859d080951ee04b80c4a8f30a9c11454778cfe189a311c78d10fa188aa3ac10b0c220a92a39c22328db51b406154718c0e0a7aa37c095018951b63a9878aa8d70f741ca5469814e0942a33c11b233a476aa32c3d90ab2015c1d954638076518608d945fa33a08a2a2ec4770d25516e1e885592499516601f8390a8af15941e454558bfe03e422f545384821a5aa28cabb289f2ae426a8ac0a89b08ac313887d0f19512e2fa8626a89317442f3544786de1a844265445967231741a78c46a88700fc3a0838ea88300fc01d8f9ea68b183c9a2543f8d421b3aa1ec03b044550ee382849ca68f03649a3539b82a205ea9cbd3970d914cb626a869f0e3e081c9968355273550e61ed924ca86f00c42a082bb286b01fc8c88228a8670154019807f2863481c1c8514f83fe04148a7542f83421ae4267542d8e4e18ec349542b8e5a1a4aa14c72d253d509e0c494258d420c9aa11c71f09aa13faa10c72d23c14d461069350a83f0d5c1239324a83b136c0de541b8f821f5aa0cc7d510a1505e3c88784a82b17844398700a827488c369541189621294686540fa2b600a41488302a81b173c2f3540b90e61dd28f2c0a7043a47929bac20726e90bd618681430caa0bd2a04d40921c61a0c89e54098cfe1a1c8735407a4862c2c57284a715f1490e91f92431a094fde5f38bc709662a4a9f9d3f327ed501625784ad14fd500ea008be309ae2c92a00c4d509b62c729ffd3ff2802128c66f84d519d950065ac84db19b14ffe25684a119fe135468653f3895e4fca9fec5bd0da54fee26a8a80a7f31a7c91c53f7a7ea335c2588ae0a7eb128c2528ae8a7e712b42508afc820b042408281fea7e3128c53b53ef88c6125a65cc6a10d3e32e29f6c19503fd4fae0ca833ea7d3065c20784d0a7cf2c4c26a8b04a7cb4c449d38028a7c7084492c52d38326036c969538b82924e2a9f0c24725e94f7e2ca8242a7bb072407d53db854e4e848a153d9814e4f5a9b1d36307294f5e2d28254a7ab063c9e9c7d306514f469c381a125f20cfa9e7c1f725160cfa9e6c6a727214dd60c486a709ae0ca49ba81bc98db213463651eb840a1d8c3bb91eaa797106421753c981aa08149e3d32d22c3458407447b58e4a08343da53c5824604bc01447818f0203a29e1c04101954f06231849aa55b4ab40db53bf8a9619329dec05504654eee2d68258a773081c99653b78d3e1b3a9dac2bd056a0bca9d9d37503754ec615191a90c22133a9d7c04301214eb60a982fea757034c95b88ac9017202c41f53a985fe19ac15153a7832204940e853a584fa478a9d1c27d064d4e660a49398a74303fc14e539f82b612729cec15109394e6e91186cca73313b41b7865d04fa0bcc3e3888483cf091c0f352398e3e48e29cbd22309fd4e269c484630e16133a9cac38b071213329c9c197024a11ac0e8841f09994e46123921d26e60ca29c7c24724394e360ca81d2a39b07d40a6814b25ae4c448e6538b8cba0bca9c4c463099a126c208915ca70f10449c2c19f09a1482e905818102fe04bc8ac520b810a022c8ac920a98ff173c3ad8763101221dc63f538381224e0600e813aa6ff1c7410285bd26fb02fc8ee537b829219748ef5379a56a03aa9bbc8a103794dd63bb87daa6e71f543d552cd8b7a4b329b8c04701951dce26d8772909345dc424536f811e47ea9b6c439086e156499c8404a6d7063419353698eb21fba9b3c24d00aa4d9639f87a2a6c716049b0d1770fcd4d7e02191ef00514d7622a847aa6b715b41e453598d5a4b729abd1fd03794d560a7817ca5f3095412885af25f14a9695288aca6a7091419f4827904e20f29a8c0d501d14cd698583948f6b173c06a91dc8e77050409f828b0f6a1cea641c18919054c8e3d485e6a5ff06440c9802899070d3c9914c7f88720f542f44c7b832e07523c0d15f0f01) (q (ReplayFast.packedGroup 6 0x48246fe83651b5e00f407a9575072d0d9627a84f3071648246fe8e85074a001c724853b06ca048c23a846f1d2617b436191ab071e1fac43e82b30c51466e1f5954495ef01a490748aba3361012003c0071cfa55b474983a50b6610847378af70e1e1c24278871309e61a3c74286e3097e1b0c68c84a31a250e9e2cc84bf07fd001e1d2956d1d2614e41c284211cde16641c0836515ee07f427a81f309e648242398dfd1b5e17d407a82b51d0a05ec455873910f621fc72f9189108e1db41d3800702351ce627a84f728bd0e9674883a51b021ce42168e488e7346ac1c684f509e61ce46d7803d08f60e2c9048dfd01ea55d43f147398e7210847378af703fa13d438984f708ea3a1473e84bf090e00fc72f8391250a55da39cc7391d091cf639e87eaa35755a41e78e5e8e733a4c1d28d811d2210b4724853f0e7200fc8e287eb10fa46ac15d8e1aa7b3557c23c51ab9d220e946c08365026204b42108e6f09e213cc8d58dfd2abe39f42f984bf0c522cfc26d8c70a3571c3c0fc827b0bea18a435e86c51c6a0db49ec83408e73392474984f509e636bc240803d23560e2c90487ef1bfa1dbc07a82b502350e9639c956d1c9200e42108e6f1d0a025c1c08af709ea13ccabc8e7d0716482423a8dfd1b5e03d40d881170ece1dac39987eb072255a41d28e5eaaf355b47248039084239bc7428af703fa13d438984f7097e4d742438e5f250a55a41c895778fca2044a7d8dfd2adf0c143cd556d86ca2bdc0fe84f503e613dc23884771cfa05ec2438e5f28bf01a41f383c48e733a1474887390072109c72447399d260d9438484f50e2613cca2f84270e7239f41c592091bfa04c434782b3145e1a0c70d54df8a3a0a82a2fcdaf03621504161945f023d22668e2930b2a15108627a84f309ee55cc6f3956d1cfa10846d78473020211d4724846f1d0a3a4c291853f083202a46c08039238a1fa4431956f0eab0994a6f4421aaee360427a84f3071255b473e92091bfa13dc3aa8e910b46108420c8e491d0a008444c846f0c0a3a4a3aad5771b0200d4ab98de7012a13d427983892ada39f49048dfd01ea099474281b1018a1d543b58116aa1f543c3f7557789ea13cc1c4956d1cfa48246fe80f5084a3a442118e490a7600f48e295758fde1dbc158811aaadb55b420f8d80aadb55ccab68de6aae713cc27b80b30b5e1062ab6d56d1b5e1074748957308363922ab9c38324621cd43f7831b0f22472c1538e1b05760aa47498dfd01fe55c630382a2aadb55b4ab7c41d1d2155b6ab6803501ee043c1c1836515ee07f40f9817b090e397c08b94150ed60f9c3f592311c9155b60d88e84aad7006c065556989ea13dc1e683dd078a01a46a9556789e213dc57784a315e555962d285c6aac704dc53c556189e213cca28555f89ea13ccaa5541589ea13cc27b83c3078a146c00d8418a7cf008400e80ff241e37f428d94fb083212fc7374c67807e53f255fc6490dcd0d96387870918ce4f9c373836906c919e61818305052608dc296436598ce1c3c38493e70dce1b8c38986911d26386c7428d2909e20aec55f867915761c8c2d984e709e613dc55c8ab509ae29b41b28ab1157a1a9c2e79414a7cf1c243898c670d223a4c74284f109e6557cab093e72ac6135430d8ab8aac7386c15d8ac0aac32c3455d861b1615557e74284f109e6557c53c555b86ce074a633ce8509e213cc633955b2ac2192453cca792ac62c0426d8b06aac7135c26c8b0caac3319caad955f83e607e41b3813703a5556e7428af709e213cc55d8ab909aa2b0431d84a3157d319e70d8af703fa13d438984f705720aa46d78dfd0f3611d418292851cfa121c72f4af78e1213c427a81f309e6319c57b8af91d0a135c26a8a7715fe0dac1bd534381b24d0a633cc6703fa07cc0be4d0589e213dc2294c679d0a386c0fe84f503e613cc09681311a0a2da463382bb1d2618ec0c0955b09ae33fc256808f19a1556e5b784ad011e2d62633c4f509e6319c26b8b3c96d32da427a84f32ab534160988e1b09e213d463481fd0e1213c427a81f30e261a5c0c08d050616325411d8304aabb081caa9d55309fd556e68084d716e12da627a84f309aa136c5b45559896e555e40e87e6aaab1c949509553a57217a2aa8c6a728324e92aa1c3cd08a5490e33a84f109ea12c49214d2d9a5a36043438d6a9a5b360469685352a86216c3f6838eaa9f0404237554d895631a2aa5c38b241155261618228aa8f35cc9428d609a5b13d427b83cd07be0f446968d732a8b01a41e255438a6a13d427b945b1ae64a146b0855b0b020f341ef83c500d234b2aa0c729253d54fe35c81a1067d4fee2fe86a105194b8603992e094f329e49fd8a7aaa7b4d842bf549987b614d4a6a4a55a9322952a3bc53328ed08c60308230a9bb025ca6e488d84d62232a9dc25d1d9d54e62868460aa6f09ac3cec7570f3954d62b283c6a33f099c8cf5533a99e0a8aa98c32b04ad54be22f800b076554b61608267045554ae35684caaa5314dc113519f857e06bc8cf822aaa4f4cec1135525812e030aa91c31b054954862ad80550461547e19582a2aa3b025ca8c551b8ab20f6402b83b0aa33166420155178b36099492555158d5e1b92a89c55b277954462ac83d90b01543e3b7811aaa1b489c8e5550b807e08aaa84c03700623a82a83d2a92389) (ReplayFast.packedGroup 6 0x335c21a843309fa13ec26184c1091a122c8ef427f87c2394433f853309ea13cc2ad80550b02214c42c91690e6621f4a898479071648246fe8df30bda09fc3134de18e260264384868f08ae001c71a867f1c36378271ac0071c6a156c2ac8de69c6b001c38987090d1e3784715c6871c45386e29a850b0ab615646f38479007213d427984f7071648248e287eb10fa189c70d9285056637d270dc2b31b71379e27a84f71ba24a147324de1807214d41be80b709e213d40fc84f31bc239d48e287e52312379c4238cf319fe34442528b0525ae4912679c4f109ea13dc1fd8cf919e6135c2528b67025a559a6fec4f509e6553a6f3c4f509e614342f694dd2a9e3a0a6f0c0390a6a47143f5887d17c611e26efc0ff05452f8e29a84f509e60e2c904810108de17b429185150c42189c35e86c30566171c6ff44578132001c7358e8d012e14cc3d28be308ae39148e287e722ee19fca1c4457800e3a3429987090e2611cc73c868f0cfe115c1f083d51b03353c39c8e5a88af1e941c084f109ea13cc27b8d81090e396c94287391b96353c02a858110a6216c399874d08ae527403f4d8189ea0e6466b4be38f4a00040028039005a39146a784730e7239e472d85f3090e0f54a5247a589ea13dc2ad85590e83372c9428e5a813302dc00381f303f202646d58da303a2025c3a08db31b02377c5f184711b3614d401c91c50fca1fbc3ac80c5036a1e946cb4be39b5602dc0f981f903a2369c25f84f109e62c745ee81b52802365c3708be29bbf025c1538de1102214dc01b8ddf0f1e1d5c3f680c5238a06d46cd8d9708e20b246d3882d1b1d378615387871bbf14dc01b822a9b0302646d58da3016e07cc0fc81d10e8236cc6c082671b2d36062a586e104ba55946c5482d897e53ea3d2c6e1102246241b687a51b4e12fca6e94fb0b3a363c1958d8a8f4b1b842a5870f09ea07e4279838b241255941a04741812e001c29885990e82369c2388d9b007247143f287ef0fd246243ac886310591d062cc8381000e12fca6e88032312205c3f2885f29f648c46c78d9b0a9e1d046c5826b0a62464c35e86c71b2e0cac164836c8e83181c00385310e121c4c13291930d7a1b1c6cb82c90d2e193204cc00708ee11d404c8d81012a1d0473c8e6b1c8a0e0c2ce8535007247143f287ef230a20446ef8dd31bf603e42ff845f001e211c243804f0aa6483c72d4741800e11dc23a80991b021e943a08e3c8f4b16743a08e41097e537440388030f4a205ca7d8df31ba6377e18d825d24951d0629a8039238a09743a0431d863a48b26e9c60701fe0b2c1514d818e1e07e46ec8ddf1bc2379429a8039097e0f6c8e287e50fde1f9c3f4918910221d648bb886329ba53ec6c085091ba637a430380ff05960a8c19f92250cea493204cc477016e02642174d81812e1664416c40504d6025ca6c40998b4a152c003887508ee11d404c80b703e607e427981d5105a390471e8e451c4e12fc0da8b1c905b00dc29b874107b60e523a0c0370a6e1d0204cc0370a6e13d427b82671b5e389c7198e2f1c5612fc8e287e522d2462440894dd29f614242868def08c2116c3cd800b090e0b647149285046636f2003c82d000e360404c826704ba09ac71a8de71d2236be2d28d298a9621d637085c6905b20b472485432356510a414d2a929f513962a1950a8843010404840079d0a20b47248099000e057c27984f710ea1f943f788110f2220a4272842108ea011c73e8487007e386c72f93e7027513960038829094a21d43f588330fde1dbc4168e4909ea13cc0d284df09ca34a46d7847b007a0e2c9048dfd1cdf03d46a9c2b1023934a604c8475039a39f471a84bf0d8e39bc2128e90905321d43f787910fca20448c48099000e057c2108475008e39f469488291c3604ec0e68d53084a39bc25f845d08b6003428684049c3720b4724854328f120a604c84751cfa03bc07f88289aa73a44387870909ea38d437486c704d22f6a694c82d007e392243ac82d1c9246aca2c44218842001a416c429073202642388e7d000e11dc6d7816b1aa61ce472f84871d0a13c427a81f303f236040e881b116d612bc5ac43b180c2157c1d848299bfa17fc22f43a5896233ca04cc0991c920e94414841b1cdd20a67428007097e39f423984219b5e05b470d4099807e02621b2c26528dd02661b283a51d2614fc8e287eb10fa1f943d987ef000e34a427a84e709e639f41c592091bfa17d404c8daf08420acc31344219d0a3a4c2fa8007095612c415984f109ea18a463484d9026e2daa04cc5f50ede14fc1be82b510ea03d431486270406062c9fd828d05161364262834f028620a441687c10fba1dfc17a809926490e96003870909e213d438984f30d1e0e94a4e8cfe874b13c427a84f30956529a1b2c455071a11e2003c4211cde0e942cc80071c923a141b28e7d097e55b4a2f8e930be611840068005080a55a63fe8396a8bf0d9473e8e85084239bc25f80071c920e94ab694fb1bfa517c6d782cb2ad155b62cc8815102e20043f5840500060e5aab4d45f1b5e001c7248e8506ca39f42108e6f097e0e9429d8599007e0e5c3f287e923122044431840529f602846fe8de70c0e03fc151832b1c6a1b1c13485c0a8bf001c72483651cfa0e9401e80f7072e1fbc3b7811b0572386a1b2c3a5000e392427a84f30716)))) (q (q (ReplayFast.packedGroup 6 0xb04701832b110139266d18d45006214dc6dac7871b6a08a26e7ce1b1bce17cc1c185751b7a02646d38da31a8a00c429b87a51b9e396442387871c9254a272cc5970b3210646e34e1b870636f42ba827f1c3611dc27d4e1b9b7a15d404c8da704fe368c6a280310a6e13d427b88a71a5a1fbc3c882292a5239249428e1b1cc6220412f81cd1cb139262ba8dbd04fe02646d380471b9e097c1348db7110207348ca44fb89ea13dc27d4dbd9c9203dc07a8dbd1c5618447014e499b463514a488db2910313d427b88809bdf14dc15c9491001652fa6d1cda31bdd386e15b8db29b8700ec8cf4dbd89ea13cc07780f708de38aa6d1c3eb1b2d33ce0e6937095ef167441c8dda909300ecaa447a58ab6156470d85750aa6156c2ac8dc31a8a2bdc6de827f0f4a0a9c2818db319e60adc6f384771c52181c6e988491b460cac1ed8e491bb6097ca214dc38ab615646e18e1b9c06386c6d94e59a4da376a70dc2a90f49370e1f080770f4a0a9c2ac855b0aa607f438484f503e61c4c27b85751b66060434b817319e61a1c5748de70c0e370c942839907ed370e0fe87131b860c14907801d0541380e27a84f71cb136f62ac855b1b660ae43d24cf385761e923b4c7490ed12bf601d811a910338a49428dbc8f4b156c2ac8e1b1c5636cc2ba8afd04fe02646d385030a1646dc424842319e611dc6f38e0310f6220440887910452001423084bf0f4946de01f83db2971386e2ba8afd04fe156c2ac8db30d0e140c285847508e6379c424803f1c352bf62ad85591b661a1c38985750e121a5c0fe84f503e613cc27b810f02da05f44778afd01ee03d471592091cb337d49428db895fb07f40f9810f02fa15642ad8db302da1c4c2ba87090d2e1a1c2788b0b09ea2bf42508ae90a0649cc1cc88489c5713d427b8dc9250a3962701c5030a1653926f7c23b1b85351627a84f71a8a4a146994db5857636ce27a84f71c1a4a146dd4da789ea13dcaa34da38e121c4c34b92249b2f13d427b95449b1707f4389956e9b13362415482b71bdd362670182af1bd9357602a94349a9b3534aa68aba9a9b128c2588ab699ff121c67f4d2d84fe02642158d2c84ff02646ae827f085636ca13fc0991aba4ce4003827f1a9a362c6da9325000e362429b83810f061fb46cb838f1b35365e04c84291ab9362e04c8d5d000e09fc6c5936104fe14dc01f93351c55362e6a680070a6e02646ae8d970a26153c6cd803f072a1fbc3c88da31072362a6d1c537236d106627984f7015210626a6c5990b36368cab98d8a84ff09fc6a68d9a9b2f001c27a84f31b2e369c1c5920908e2363c6cd8537071e1fbc3c8803f04520aa46ca4d97813235740038d9726c310a46cd5339883e368a6cbc03f070614dc6c483950fca1fbc42387910bda17fc6c79339002a0a8ca94825f04d2362c1958d96a67314dc6c48383007e0e543f288470bda1f9c8bb87ef0f22089c926825f04d219d46c58d970c9a029c1b580caa64b13d427985f30bea369caa58d8ea2c708348b1528f8a6252b2749c2a106812e067498b809a5b34b423b8d6ea48b05cca194e91a6c24932741c6c30c4139f61ed93629bd317cc31340998132001c73e8de91d05392627a84f70ab615647244e838a6e55cc7418e91006e089c3c787ed072a106c72651ab804204ea748c3cd282a0f54731427f84fe0f446cf4de99bd20264ab98e7d1d0600dc00385371d2206948d54e919bd20264ab98e7d1d0600dc00385371d2246aea9b946e9d23026473e8e911bd13a4e68b84d71a393a46003859b2ae63a0c01b853709e213dc74985c11d22106c72282270f1e1fb4aa183949d2700dc29b88690f225382748c4f109e61364a008bdc9bd3026473e9573000e106c6f480370a6e3764742878f0fda4712742c0370a6e5382741c26b04ba37a273ec41d013139d607f813a9ccb121c66b4e5f87be0e4a724ce63250a373a71ac3df299138ae15391da9c370f6c9474457a6d20e5213fc4f509ee0f341ef83c500d234c204cc0b703e607e404c827f1b56074422b84829b1313d427b855b0ab236249428d9e88af36d4003870909e21c4c347867f08ae35341cc8d489a9b0f841ea8d310e72367a6a4cb6109ae339222bc4f109ea13cc6888cff09420e6466f427f8132115c13f8d491c36001c38487130d1e11cc71584bf1a9a0e646924d4d87c20f546a687391cb138ae27884f509e6344467f83990942349270dc099000e378633f8e2a9a93001c73a8de10cfe35226f0c7090e261a3a6a4c007073234941f083d51a921ce472a4d2589e213d42798cdf19ca335c9fa84d7025a2d82679c4f509ee156c2ac8dc7250a3952667c50d0a1254ba64dc38126725372424c4f509ee156c2ac84fb9b824a1471c427f88ae0264003870909ea1c4c27b868f1bc238f4728867f04fe13ec6e08c9b097e212472083cd07aa37f471c851d0785326e6e081fd09ea1c4c27989bd08f248246f9830719360b6c70448498ab619fc2998381109113ee728867f0a660e0469284f509ee4a1471c855907aa10cc27d8849897e39046fe8cf30bda212227dc4f109ea13cc67f8d11094a023c5824435898613048ef443389e213d427384f309ee10ca13fc0071ca219fc04b83811a4a1c4c384868f09e213d427384f309ee350401683e104fe37049428e3907ee10ce6678ce519be) (q (ReplayFast.packedGroup 6 0x5392741c5391d0546de29a91b6a94b0acca8053f989aa4fe2a33c03b28cd52762e894c2a7fb1c749fe541d840e50729e8c6b927a147360f791cca57b0d3495e477386921dca99cc5612671483e106920e99af135c66b5499806e5382699c03b1a6510ce29a8432a92f156ca4c549180724712a3cc373292d51ae1ab865aa2ff09948bf529782ae4a5aa30c0312a51517e01f9508a84f0d3ca1353e386ce4f8a918c37d2461462e395918aa87306541a04e5f8a6a397a44cc543113145fe04a917ea86b14fca35539f8ce24e7aa0ac5610ac61c5aa00c2a929f14fee32a82f2887313fc4058438a7eb118c9f3c197099d4a661079298a6c301c41e2535d83ea07bc0e853398b3e151429653358ad20f1a992c06d03fd4a5e11a8304a51f444488986c3221901ee8c8807a91cb4d1415148e391c62394296527390622052921cc3701a62982920c27d058948fe2eb852ca41f034c8b092a0a41316f438e85e6a38f03542e78438a33f086439891e0913300fc44c4e6f814e0962731c7070e1a1b8a72cc7270d1d3956108837a9c93190c34a4e2b8b9e555266bc18b19ad380e10381ba9af30834a114cd7840e06f2440c4f109e6336c5ad84db19c110ce1e8929682f710cc2388d791cf210cc23b85751102121c13f80f70aea09fc44084331c060f546bc838d1afa05ec66b8e2b02da385a715c0352a1a386e2138e8882f707f427a81f302f6353c0b5839915c135e644083d51c0610cc6bc848709ea07cc0fc8e2b1c3611dc0e84e2b890e13c427a84f30732334426b8cd29c370e645ac4d7991020f54701843308e215d46bc80991c3605b47094e1b9c0607cc0fc8575086611c46bc8099021e07440d881fd02fa0e645394e03885210ca6e3c4870bfe03e4a794d8b890e5152219c575086622041ea80991b16371c29a87a51ad600fc6e8c68726c5371e44083d51b1615d42198d2d04fe11d429a87a5083e37447098e1f1c2200fc2438599072a1f943f89189076600246e384049ba322046c583d50d0e14d43d28dcf807e4d8a6e3c4bf1c2d36f607b80f51bed36de27a84f31b4f18142374433886608ec6d38db582da05ac69e4da7821e07cc0fe817b11020e8c2ba83f707aa1c2427884f50e262b84572869727e9362e44083d5074607f427884f503e613cc2ba8d8b021e369c6a083f702f605ac5708ae315ca4fd431d8aeb09aa39126d3cd8b09ea13cc6da8e410c0a11bc07785370076335c6d394609b6b362c087935c9b4f05b47044d8b91020f5421983a30aea026413f8d6f08ea39042438e451b1608ec1fb4d8b89ea13cc66884bf083e38f26b0c6070c99354e0e6926c9a8b17fc94748758b4a21d2699c2b9045134962a592250dc2148c2e34419908e165c20c4ccf865651a25f1c32b06d92da6164864c8eb312fca9c94dc886722040fe870909e213d40f987130aea0f543ac8b691b822f8c08784331a6605ec0b58ae515c2121c9fa8dc908e21a3a5f1c099085235825b4c75911020f543d287090e2615d429a803f16d209fc5f18dc908ea372c3478d451a492f8e1bf8487072a1f943f88811199e211c2f985ff1ba2362c6dc4b699b9600fc44083d50a6a0e543f7876f0fca1fc408787590f4a13c427a81f303f213cc5b48cd119a60ecc26b800b009e015c5ac81171a66074406491c696d300fc44083d50a6a0e543f7876f021e0e343ac84f109ea13cc2438dc9071648246dc848301ea39bc5b482b124e52da6252923f022a190c62c475991020f543d284f509e615d41cc8dc10a6a1d641c592091b7200fc1ca87ef0fd61dbc43e8be304fe52546e886051b9611bc5b480f51b4e35840d88d53022d369e279875909ea0e2c9048db911020f541cc8dc10a6a15d401f83950fd621f45f1827f292a3744302846f01ea1e945b48021002a1fbc3b78d5329d6045a6a9c535095639f25b4cdcb072a1fbc3b787e50fe20ecc0058b691ac2368c0d28d529b47008400a80ca9a9313645b54b6989e213d40f981f9016e06c40e8811716d62da4258863b24812f8e23a8dcb1ba235145f147598732370429a888107aa1e946e484870eb2204c40b87f30fd60ecc691c00107291d666e488810732121c6e085350eb2371c1ea87a5071e1f943f891890766333c0048405097e372a3acc575083e358404c8dcb2ae636dc44083d50836370429a803d072a107c3f78d610eb206c412e946e886722041ea810f0e1213c427a81f303f21c4c27985751b9610cc6e384231ac207440d88b5916ba2d6c25184d51a922d8c31d868e886722041ea8d23021e13d40f981f91b9610cc6e88da308e235840e88dc90362121c5ac443387aa1c2438985750c2a19fc34784329b47108c6e384f509e6372c1f884711b92121c25f8cd09a8b19fc6e84cd78572382444083d505620ae408781fd0e1213d40f987130aea37b40be86972abe384c24383f115c2490c66b4af78ff21e3a453c02f296d220629b84f509e615d46de827f110238ac1c5920908ea11cc7018de709f60acc8db48818aea36f404c8da71b46351401885370f4a0e0c70d8de70be6220445388471b69229e2cb841915ee3952440ce1b1bce17cc1c18dbd0aea02646d385371b4635143d284f509ee4a146e784251b8e392442385970b3a36dc053825911021e3c3f688a7085a13ea440cda31a8a00c429b8229295e) (ReplayFast.packedGroup 6 0x3dc412e905aad4b07d426756a389ba1fa641887e8899302c426481a2a977150ca5d56a184b6099c7a14c958286051464a52bb8e4a4aec2f354e58e4a539427f569f84be4142b4ecf6904ba414ab43c26b2d0d5a6e2b484410bb55a661ef83d3225552ae05094aaad2f099c12d8f309d37096c74d569589ca4c2ca2c56938a6e44f2b48c5370a7a150c88f4abf86d22afab47d01504be3fcab46c5f50c515a2e2f98628ad131ff4201407b80aa01eaaa9c7252aa55a1e12f8e9aad0b0974838553baa763ab2b41c44723e15a06832825b21e159fe8ac8180acfb09ac96c5473812a0974a39567b8a7a08a2b3cc25f1d8959de12f9046aceb091c829567384d6438ab38c7d90f5a4d0ab37c26b1ee159b67b9825d20b959ae32486e2acd3091c9a156678af617a2b32c18b09ae380ab0fc6532c3d598e2a19442acc312749f952b9a572179213ac24704e9597e09b82d6acbb05ac7db565b8c7a1a42b2cc55b2941595e54b84af179519e6aed8678abe349ecaf8925cacab2d742588a72aa5f4fdc258952eaca70e1c1c283f6ab6b1a7c0c584d909891b3eada86cea3734ee48dc8c82aca3152c6b055958ad256523ddc7bb2481574eadf95d2ac9f07d40fd80b522b159361b78655061609f444287c70fba077e9fd81df064d493e911924eac9709f442887d5284d59260308232ac8f04dc0eb56458ede2172b21c0d501a630823e1c7ad0f8522861aa88a0ac1b0d5466152939f6e0ac483a47158e2a58349498238ac833b9c1e990c4ac0f0a3cb03833c876b01841da5191a32201fab1fc653146558f62528c2aac7712c42558c2694ab057c52a5639820211e2b1bd1a51ba611eab1ac349169d58ce0f7830495f74cec11242ef82860bba50fca1f2c662bec5845633896212ac6814afb89462beab18c569079558be30382a0ac1b01bcb06540fa52e503ab16cc5d18b2135462b562b8c363472b14d62907b60f847745629a1de0f747785627a73e4fcab12c5472bad58862889620ab83007c00d8011046a456c03a54078e1a1c1c31986e4a7e74fcca034999828a050c6454991ab9657024c6c99913225894251898c933326644e35625895a2642609c4ad0946304a5b7c4a116dd26664d784a1133126464d484a71321588e10381beac43144c2ed561f8caa3252b0ec18b031232eab0dc53b2999583638687150e0e5832b0cc0a5014607fab0bc04901955856008801301bd584e083832d053958462d48254ac1f02bc0ff560da4c208e2b05d60b1a121284674560b895a128c66a5609811e57d2b03c1f50605581623d84830c0a1932b01c38b070a11e2b00c1ed24b957fe00d83c691431a7c26c818b114157f61c5942f137d4beea1792f925f52fc61868bf0abf716a494e55f980ca0572563c4a3158d57de13e8a88aa7315a4a9c55f5826205faaf9c51d0a46176a450c1bb1142493aa56c33b295a0cf2af8c19d04a957be26a8be0abdb1f6c19355eb88ca126aaf4c1f5232d579e23883f6abcb0e6424155e383ea0d02af0c4690812132aaefc047027557762cf85c6abb7086c10f8300abb31c3438386e6a767509c1a781892765575e2b08594a47f176491f55d5852e0cf2ae9d5cb0a59574623493e6ab9f1c1c38886310d21573624d849702b20f1aae5c38b070e125aae4c21f0716184429655c78e0e1c44ae2c5930d2d0146028807c91af234c46b852c927324dc49c852c926724c4499852cab871a9c0c784c497b3570c5f384a117b1570e25684a717a957068ae849cab7f119491955bd88ca125aaddc0df03fd56e60a893c0ab6f1a7c0c586cd2b6b22840dd55b38faa1df2ad8c6a1064956be195929cab5b13acaa855ab896228baad4c021003a037aad3c15b060d5696391861b2827136c9dc83552825568e5f3830d175d55461b89550a4fb49f427f55a18e0e1c44348559f86c20da4151559d83da133aabad57519c612cc68d474982864fea39bc7490e6d566e2ac94a0ab3300fc8e2559781f60572acac3b70bb5564e325839f0aa156462548bd8876b157c1da558f82b60c12ac6cf13223e0f4c894518190be21a48c287912302089a118c55f04615526aa49546aaef041cabb558b83164ddc9db5589aaf213428d9d1b30809561e19582d2ab0b00ec1134ca388c650ba0dfc4db277247fc0df47738e3e1dca50fcd1b161e129468449df9946287c4ee830b13bd287e186830f143d328e51b8a2f061227aa622cca3145e31141868abc9947328c187830b1595328e6518309161d547e164951eaa7b0294a9e5583808a0242ac0c4a519a955fe0d08340aafb12c44f454afa95e08e2abdcf091e2a0f4478055798342065c1b65577865a0a8aabac4af2adf12c4674556d88c611e2ab5c4b117c9559e008956aaa9b2a4c2518a8eaa9312c42558bd4aa8f2a5c5f384a517b1550e3a687a2aa7b07140654793808e1e4a3fcc7990ff24762a9cc44100e60f1aa70c01329c154de38387110c82163c348552f895a2a2aa94c0ff0541543607d813aaa170f641ef91108f2707343c95509820a11baa80c13105ad53e62588b1ea9e70fb40349534a9d7481c1c954e5907e178643985e0a9c3006c04854d982060a82a64c069078d530ea9e8394a97f0474a5cc00d018952de10393f8a95f006c12a54ad815e095203dc03100f539f629a8e7ca4d7099493554a78a66))) (q (ReplayFast.packedGroup 6 0xcac1d48cb08e7b1e3c39c8e5b06fe1cf4192873f00c2047c11f8dca8e8335f401b809b0a8653f2146cd7d006e026c43a8e8d0a820a3473582270f1e1fb420d8e451b020e52146c8751d1a15046be809707021d0401b809b09e213dc113809f0f0e39143998325051a026243ac8750e8313d427b805500ae1d0243acd7d110e39acab98de5012a027c72284711cf20e0c43a48879afa0e0404b809f1c8a21d643a83250e7921d601b809b09e213dc39f878f28c2001c146c3ef08a5027e04d85431b02510a04dc28d110e39141be803f0a864c3470b8d4f233639ac04d8d7d10ea026404b832507264cec95f409ba33639ac70b8d4f261a221c7228543007e0df41468d2709ce02dc2158e8904d20e4c71987e50fde1d3c99d94bb00fe586c153815f04121e4c6d5832502c21ccc04f809b0f014cee02a811f047a372a8cdd5731bca097c12e8e89084a35f270bc4f71c2e396c27a919a9c2f0a34682811f00c2001c3d2930d110e39142a1945929761f943f3916922ee08cc2c0830b1c2d34161fa8d0490eb0a342a3826b04ba099c7448de510ea38ca986c8871c8a0f346c08d4f1b2e396c1e88241000d36061e684f509ee0f7c1e980072e6e396a443c4291afa09ac70d473d88ee36aa146c28d1bca097c12e8886851b3a342a095731cd64cec39e803b058659346be826b012e3a241468e45261a5242146c5a5058600ec19287b70a8252a4ab98e6b07021ecc399828d04a6372c03080551b010a3618d832b051a37eab26ce8d0e7a0b0c192933b0f6e029c6678dfb2c9a1ecc146831b04a15936161803b0a8252a239ece8d26765d1c003964d0b4a15043de86bd085635f42138e450e7a0aec70b473d8f6e1cf4a4854898a825224b45564da67636ac744826b2c995d1e6d58575013259366a98d7ca67738cc1338269110f35f42158e888f7b15142e3432581ee03d419247b78bea17cc192cdfb2abe39e2178c5f308c1077e2a183dd2885063629b9461267654420a3c30b04fa1954350871b0c36077c3db8887112a490434486cb0a62051c3eb9427064e0c940f1818d04be59342ee85550076089c3c787890eda45dc08b84b30afd051e30d86a10e3609f418581df112a1b2c3668655110e1a2429887b7248200ec08787c105e21d249fd855b027a07940a3964d0bba1ef48cf91c11611591610b817c8f7b136c25681172c8a15fa0efc7bd0fa6077a3ddc7bb0fad5d1636586f70bc55d0e0698780ae830d8492e573f8cca125ab9ec63f0c5e14b2b9dc2cd02f95ce616491b4ae6f15941e1572d833e5cb2b87c0412e1d50f6b93971d09a14dde9bb86cc882b5c9c296841509a1489ea1e803b01ea489ab9ac6030c0a4f9ab99c21506f55cc62b2947eae5f45c4b80571d8712152cb8e572d833600a2b95c40f09954ca69019328ae531c1c34995d689a7068426957278d621ad429657258a7e5242954c53f25515c8e3c896b0ae43158c334852cae2b13bc2759714ae3f200c41984de90471e44411571d8b4614b2b8dc4ef09d602842ce8406ae3313bc27584ed09d233f41db8cf4ae2f13b42748cb317aa0d3468356f7ae0a5bdcb865713ae260e52b8ac7f50fe220043f2840100060e52b89d55709695c0627784eb2e014aa61ca92a92e2317cc27584ed08b549ce27584ed0be65c34939845aae1b13ac274970cae1f02a4014570b89d613b42f9970b072d5c3636184dcae174aa422d570989da13a40b584b72df6204440d5707903e1fdab82c4ef09d616641ff548189de13b4a405703903e12dab80c09708015bfe0d896fb24e6137ab7ec1b109bd5bee27584ed01ee1172b7cc4012def462441756f5820200a2b79c7f128c95bc602b83ae813b461404e824d031a1ccab77c599080938d62ad80550fca38d48b493bc82f703640bd56ed8c5a18e491f56eb8cce1c5ab74c0732dd145068a08238a0bf417c83183d91d915ba62b883c6adcf2f345cf861b17955b96336849ca7770ccc9dd544d8a825132306c60d0c121c5ab71c6690e2e183424f5155a2aa1b32b70c6030c021c5ab6fc20506ae02fc0de55e18d6257829bec20526f94ace06c92b2adbb198c330852cadb71cbcb6cc3671ca95b5e2c396d6acb71cacb2d56d78b1a47ca041c66509390206041800101015b562b68716ada750542ca56d1a45e0742b20d64121995b3e35586e89b4f120c6d3847aad9b1744b3356cb8ba209e43d49666ad9317442f387a904f1599e3909666ad6b091cb5a417b8baa4d1c0bd8278ad8f053c0bc53df8436148428c93dead8b04b40e94927924a249c01456c38c0e0a92b60c5110a36171aac5c20506ae02fcac556bf8b42171ab5ec63b0dd55aee1b496b6ad73086499956b78c921baab5ad343268e05ee40687ae823f05ec0034119823e001408c555d8e4a5572b56c3872d595ace6878d1d09b22de2af5c6692bd51d261868748ab7b19a4ade53018baa4c02a1ac03328695ac629e9498aba31ac4ae855bf8cd256faac7c6712b1d4fa635a93e8886b13ac21a514f870e453aa74c26329d14e269ca93888e77050c39d5249aca64922b57cf671ebe0f447ae554d8262120a99ac441266955266718cdd09ae2d7aaa3d5472a925532b56c5690a5959b6b55966c9e8709ac12f8f42ad5709a4b555685ad0a3e2ab55c26b04be3d022edc5610bb55aa61db939ead4f) (q (ReplayFast.packedGroup 6 0x236c0df871f1e8618ecafe836c837f236c31d81be91b75e2446b41bf8c2a23a425088d7070a0e2c23d810f037e23bc26d9653133906fe1038385071226fc4ad81bf282602dc46d48ef821e18541c4838b09a64e542658dd3030a1a6c9418e030ee21ddc3e9889f0d9a259c4c493a312ed23a647088d7070a0e241c5890508f211ec30a810f0262256447389a9040e23a431d89b309b61c7c1aa95b7134a134c4be8dd327664a0c13e896e91d3238448288d711ce26a4103838b070a11ec0988959021e11e42948517135e1934391975b134a062c26b927d06a224b2473c38b070a11ec09884790a52145c10b942126661932470c8d7070a0e2c096847a91af235c470919f13512386470976d233e23a2470c8e111d25504bb248e1aea614a428b8525070a147c1c59429136e11e423d86150c76272c4a682110d3e5e541a1835f039a24cc4c08247031e0ca43e9889511c21c744e148e386124c3a470c9b713961a7c1c283890d96236e2d9842e91af0e141c584f908f2238c25288ef2eda18ecba988f311ce135438f869f0c2a14a428b85250a3e0844bca88db06860d7c36688d727aa2382471c38b070a11e430a85290a2e149428f88e3096226bcbb6863b2ea626cc4d284d50e3e1a7c4a382112f2a0d0c1af86cd125a25f49eac895048e4f52474c8e90956271a477c4a3094a23babd2c20f039e5e8e0fa817caca7023cb295557aaae0e42bd0c5930d295e261c2838b2f115e7e1a18f42af3b4dfc499579b86e62532bccc5d1129953962e794e4af2f04c416757958e5e0deabc4c6432f115e4e3f281daaf23199c349578fa0aa09747b548e791ce12944db5507870e0e2cbb4482d807e150ca83882caf1b199c180578ba3121f94a485789826211fabc3c19506715e1629e8599282e08aa633c54318cd5e0e8d484ca9c6b38d472f5781857652eaa75d4eb00fd5dfe38587030d255df625f947cac93157cb24576b8e161b928b0c0d320cb083407444898912131248bc20d22c213fa0f3c34d03cd2426484976b122d3e9e7d39064aef7173cbbcc20d257550fe2de943eaeef07b41bd5775aeea271c39289ceaeeb1c8439189c2aecb14a428b8385071611ecbb28478aee704b46d357718b7a5a72bb7c21106d64962bb5d76b13955db6013838500320e2c23d84790c8604eabb5c4d7137d3a6e74d8e9e84974ee43b9824a9213242426c84db136d242648684d512115da60a88498aecf0a3c1685765826e1932b29c5932ca55d8e10b9420aec31994ae5575f869e50fa394c7290a015d7631d9602aeb70e241c5952aaeb307d40f781d2aeaf41b4880825f20b141b612d826920d95d56123974eaea7065c9ca57518e1a1122ba7d351260a4d0aba6d571234a041c8cb555b8422556aac3d58705ad5d2e0a8817cae935d2425984ad15755d2662c84b1156519063208694a71706249c55747829e5cce18297038ada19c4a3f56f58db25b02b63cbbb028e2ebab45c20709ae49f291cc4db040e48e2b26c56d0cca51fab0dc59f0b421c5aaddd6192b7552f628994bcac1f042c8d155d5857252eaad3c7110e0e1a5a31cc62d0c7214b2acbc72f1b0155f6382849aaad755ac54a4c078612301aa96c155093554563959514a9fb0734aef54f3870e0eecadf852ca9a355f452f54c38a6a156ca6154a98a760e3a0b1c16301e22bf2a52d1a52369521e0a894438cca126a413c69f0316209aa0dc20709ae13fa9c5c6a7104d4de690d85e2813f17d4156809ea6d319c4ad34e9187be3a4472f5349a9a2545a99dc2152d8d372e8738dcb1ed54c7635b8340a61f0d2413e93a528364e2a986c55b29a94afe0b994c0a5730154a43445980ae0e0c3f8873308b25192915c571236a08e22d7c43b2dd102ce05985af04a947b6b8187f6a337147428a8594a2db10ec1e34fa785660b041618fa6a0cb419415882bf211941967e982af1f691dee0a1877b0e913d2e13185c122da48b20dec189069e06f27a1c72f2e65209e10384d7242e209c2624e8da4561932744c27d20e939e627a93489cd74d141524e5b83120c8a235c19b08d61332722c32d054938ce2a0952c83b7150ca4840ed80865bd2073c0e703b603b2364c37102861dfa30cc6190b721b2270dc0d526f2471a70bc6b32ba937ee1a992cc9bcb4ae49504dcb84ca41520a3c349028d370e3978e549b57065c98e91ed084a07526cbc2510156583a6c0c6670d2d35f6102930e9a9f14dc1124d278b12163c2964d05ab2e07fa443c25b1e9503069b480c090eb150c29b90c08f8b146c28985948f6f199c181474185220bfa39ec66725d918a697f81ce89cf023c0bf43a99e86419412e8f7e864b10eca79428d8a7a16fcb58428b8b36170204fc55b05b6160442991690f6608cc005828a81370254399405b81363914214805a8137026c04f8d4e8137150c01f809b1a0a001c113878f0fda0e541e683d11b2e396a02fcdfd08f1016e3a08e4500b6106c735405b8e82391402d853d1c35016e6be8097051a353c3a08e450e72396c01b809b044e017c39e805b1d19017e27884f701320fcc229405b8f6e026c01b82270f1a21f43c7876d0f0e20448c2809706fe349c27884e709ee0c94161873f1b86518c08e8629289a018402f805b1c66080c0d3877d03d61f543e284b105ea52946fd94272abe48b473c8de508be) (ReplayFast.packedGroup 6 0x1d22190c32105ce0ba48ef47798c860b423bbc21f043a50e23a4c59304850b5616a89188d9f1cc494f42d5928a24fc3bb88d905aa008c293821b043a22dc4a88655061a252c3a4893d06d20d9c36789530e361de444486890aea090c694894f27865dc23bcc94b0e9224f41b489530ef22504350892d05aa21ac4db47499296251449f877711b222dc4a8830d125a0b543bc894104fa051c3a489530f7e0dac3dc88f7022a49024a5c945127e1ddc46c88b712a20c3449687791282087c4a48e891279252610f85190a4e087416890450c92097c2e390b4916f251449f892d043e008c10d80170e5e22dc4a48e5511ee032c05f8f351eb60b6c7a84949916e086c4a78945127e1ddc46c821f0a32008c293801712920c2449e83692db6254c2e388f7019616f405f8f3b05b63d5a4a4c945127e1de44a0894912ce24f24a4c94f0a32008c293821d002e0da4b6d89530b8e032cbb846cf8eee2364496836906ce254c36788f6928b1ddc46c821f04364da44a2978d095625423bbc21f04361ddc93c893e8eef085449682d50ef225044a489a9127a462c4d7895311ee24643508189116e252c3bb889f136f253c4d9c71d0b7a1b2a4a5c0bf283a50844a549a992923d0c3bc894112cf09f44a7891905aa087c28c80230a4e087400b8967057226cc4d485c71a525dbc82180cb04ba3d624d9c919043e008c10e825f0b7a09ac7cc89531e7a5dbc9b849a9843e008c10e8fb3208209746798f5692cf087c293821d210240dc694825f20fd252649682d50ef22504295821f043a25444b3893d04fa0c2c8409075206e48944a4907e92cf24b44a8894f0e420b543bc89412316254c35089190b7a1b2c44a87d30a32149c2e389af1352259a4d7c21f02560d9c16749a992321de44a080230436005c47b942719060b6c12e80cb1e75259e011821d216a5a741b393c32be9252612f8918925b0d0c3bc8941043e252449e82d1059e19244a9834f13510b5649683430c2a1de44a0821f12ce24f416a8919069626a609b88f692cf24b44a4c77912820d1448c492d929224f449689530c3625443bc8941043e1464293821b2f1a24fc13e8919129e171c2de82bb20fd24b6496976f11ed252649688f70c2a087c4a1c367026e0b52496c615043e25244a98943125a24f24a1c96711b2250c4a881a5004a005c153830f022a04ec4cec21f05663e924b3c94312a225244a981a50ef2250410f80230436087400b918b127a49e449f8919061609f481b825d01963d3a4a1c94912a6467c4a58615285a1a5433289450b2612844a149498ef225044ce896711b2080c4d4810f123225240df8777113e26944a749a98c2a1de44a0821f04365e34169893f127a0c2413e81151f49259e4ce86bd0c2a259a4d2c71d287d259e7a18779034a0db410f8966933b185410f89510c3624f436788d912cf04c416946cf8d9e252626d89488d9f080c4a8871b0ef225043508189043e0b4c08789190d9e16f44a74779843e08743bc835d004d1de610f821d004e24f43bc8949a33e252a3bcc36112a6087c10e851711ee1b4c4a4899d0c2a186c4a8877912cd26761b08953043e087428b88f70da64cb44a447798f8e1de410f821b043a1cbcbbf978d0d260cec49f864f0cca26341a18945127a59940a493b492cf1b4c4a4871f09ae081c42284fe8da706844b346d18da61bbc368498d8e161c141ae977706791e9e1af953e84df063c353832904de1e9c3ec498988ee11cc89a42898466142c1444981867a0ce44bec5ad107125de83e867f210125c66738b5d09b2336a4b7c55b0a6e16024b3c21f043a1ae41a0495f803207ec06d80dd030203b40be495b92b63ba41ec90ee92b70f4c1e88ef092b314fc1ca494d841a4cba4a3c3d9217124b61b482d092273b741e88ee2921b0f4c1ef90c8921359e477249058892114a480c2411c9123ceb43953a8f971f2c3c448ef87be41a2474c72f06f607bc47088e7847a3602470c6670609235e06992f72dbd23361af8e548fc300cca7547378e161b9a294c73700fd127e388849e8a4b085428fc36124b1145e1af97868913186cbc7438ba7d61c0c72a43898e2211221c3c23904850e161b1938c837f0d3c93f402786720cec0f6870306f50066013838500320e1c1c581bf2b961264a83870503de11e423d838902760b341bd4389837e5d84bb79764837f235c0df85172ec6270c0df88d70a2e5d8cbae89cb2f12257cbcd88e1121a23a42768529004e0e241c597990e3a122426984cb13020a8c34d928312e21974b254489837e235c28b97632eba272c38e979911c22434bc4895f06aa0e2c1c284790c2a5e6c47484ed121226dc0c5869f246a227c44a87e10912213228bc8d70a2e0e141c5813108f5145e0df88d70a2e239c4af451791d2147c32981bf09da235c2948517070a0e2c23c88e70c9a2634bad808f136e270cbba9799042a215492c897106860d84aa889808a3f06fc46b88e7138d06fe47488e111ae14a428b8525070a147c1c584a3037e244c23c847b021e04c4517864d2eb626f446683511271233626b966523fa20f44e792a11199236eacf9258837f23a425088e111ae06fcb298900837f235cbcf81bf07160e1423c861508f6043c46d84d70316380c8fe883d2eba081c90b89d291b7135c103871f2b6d06fe47088d72c06))))) (q (q (q (ReplayFast.packedGroup 6 0x2034a1180eb01d200b4961809711551cc66bc897f0baa1cc4468c27305aa2724485835f276a24c2398cd790baa25fc398929f122a1c74398821904e60d0c16a88f5257a16f445688fd10de1b4c435890711a24eda6bcc97f04e60dac8cf890a937309cc16a835f277622d24bfc97f233e231a4bfc5d513724e8c16a8d7d233e25fa4dcc9b91af2467c4e44d7986c209ca4dcc5d50da60b542e889b901a64dfc9d149b98e3a09cc1a182d5118a22d434f84d90b7a4a924d5d1fd2dbd24be49186d3125d26861239671283d1c069a3930126864acc1eb947d100e1ffc3a787f3298212948ec45d5a33e23249f5890f05aa26842ea84ef138209cc1b9940f13a21c7c1af893513061a8412393430f5e1eb4420880d0e0235e4980864f091626e41d193ef1355503e1b58272a7d723248cf89c113424fac4e8827305aa0d8449a8983017e5d529f5d3c9017e24d2955c20505aa1b4c4dc89350316136405f96df255631429f2c24706c2260a9eac3cf1f054f361238982a78b09cc16a835f06d64ecc46793bba57a22f29d9c27306d60d7c16a93b3041a467c4e493b5a57a25fa9d9c2d518a24c243b1898710ee22b29d1d19f12614c960389324a72b1364ac54abf8e562afa9c6d15d03a1422e94181d08f771eec9d25039a072097c8454dab84221cac1b58daaa6f303740144941832e25029afc4632bd24f0290cc20d243119a624b939f0cd20a8299cc0010016046a991d1e103de4f0295bc20900f21fe695b96668b0b1fe4b2445838b0a140c2c1531b805e53da31cc5692da911b68c78230821b11b4303810c8033006431c40ed803203b2693c0191a4d4c3e00c973ca6070064a1e52ff80325c3a20ac01908294bde00c9726a5b70064b9052b180325cb2314c0190c514a0e00c92fea4ff0064b6b527d80325b7293dc0192605495600c96eca4830064b3f523f8032593a33cc0190cf148ae00c95c0a44b0064a075211803248fa905c0192671481600c931aa3e700649e251e580324f928e6c01923c9460600c91cca2bb00649af515b8032482a8acc019242144d600c9204a0d300648f9505d8032456a7abc01922b13d0600c915c80530064014452d803214b2798c349274927166a68a2e935b00648cc85ad2e79269e28688a8932f00ec4d4498b934e265c4c784a31315269e4d384ad094226b24d3c9c5094e269a771c4db2aa9391612f826b1e6125a6139896912e60d842de89749c673fec12e8f3a9c0719d4a9749a5869a269263dc03907212756039922a93a71ab4371494d84be25324e7c1071c89272e01b8e32938f14dc699474182a61d024e1c0a7277526be103927c92bb00dca39494d8a7a460238ac56b0e29252616a8957048e247219cc18f279909ce139976f067124fe392894c8f7f023c3df4893804a005c394813a84e71e7c139821f043a0ce493d893f0672087c4ae477989ae224a139c27311ea2524011801701960b5445a80d3126213a4103821f043a0ce493d89230312092435e821b126a1c944e189210ef226bcb648fff0a7a09f496d49af9386248419c872b0e4a0b542e880d309d2087c10e927b12460dcc19089af05c241d24d7c72509d21d0c0f5886d0fb6179c19385b30d361ba23bcc2d501a60dcc10f821b1e6a3d44173878084e7252410f821d067249ec16a80230436005c12388fd12fe1de412e825f019622f479a80d304e6260c392937c8ef3087c10e833924f60b5412388fd040e24fc13082630ef2261439188bd265e260a4a4c94906720b5445a88f5126224d490e85d10e4a1ebc901884110da506c2f3892f0b661ab43ca49a9856617d4a264949843e087419c927b129225fc10f821d067249ec16a8023002e032c45e96ab12a6260a4aec64905a1252610e82d50046005c06596ab1292242c459890f12a7174439293232439252610f821b043a0d2c7fa90391e8202fc4e188bb05b609f44a488b892a325a428b898492970bb40f54329864e254c1944941841e5b1249ec71d1351234626a91e11215145e10f821b2f190ce616a821f0a32149c10e89c312820ce44b988d10a2e25a42e389210b7a0d34123905c91a3250419c89c311f614640118527043a005c2e380cb12420d5cb364339843e0ce41678779026e252c3cf89410a32008c293821d002e171c065893d2cda0d5c4688950927b24dc46984b112610ce64a0833912ba258219cc52b043e009428c80230a4e087400b91430c9a1cbc7a18e5506f604ec0f683390b8e032c49e966d25260c24469495d85aa087c10e88b912ba1c0c19d8957257a24724aec79f12ba395447c946b123925064d7852b043e14644a0894b0c9a450c4b149c3843e086c4dfc30105fe26f638289b783de0dea4a0c9af0f3e25044e449af843e009410d821d002e1cbc7a187791caa0decbc688f112c6245409d81ed12ea045419c8309127a3eda4d4d379276d259e1088c7a92a7092492a4951843e08741ab834d12fe145c485494f842a49624a5c21f2f2d1de610f877891a323442588910928b10acb23494191e212c44ea493f927e2504491835111f925061a2834711e924fe48e8957069623e249ec93d123a255c1a68962927b24f41a48353124524f649d8345130d24b631d869492331c942e792b126a123de1cc842e91b321cc8af821b0b9e46ec2f48077116f15d412147bf8436) (ReplayFast.packedGroup 6 0x86c10e830124f20bfc38595e311bd123633a85210a3212342ca4659843e087415490428ca3087c10d892124f2234a22cc21f0552429200fc459035214ac012801f0a32008c2938521002e113449984ad0896249a30ec2730046005c8de445987f609cc10f8023043a005c17790812f1e0ac406581cd1f890bbe1fd827104e6087c011801704ba0acc1618f4f237a2672138c21f043a40dc159905480f709cc1a182d506e6087c10d821d1192174413888cb0e4201ec46284eb05de22ec18082ff0c9e1c2c0fa8341117a1a9c0c788b528324c4a177c07b118a232413888cb0e420b542e883fb04e60d0c011821d002e0c2c32a95ad117a22d41af836101961224467407b84e2232c36988bd043e086c03d88b105de22ec9b484ab118501ee1fd82d5043e086c10e815f24f222ec185827d210240dc7fe89770c3a091c120807b1da109c61fd8517117609c436988bd05de5dfc34a824124524b740d442ef84fa0b5410f821d11620c2481b8247116909c6462845909d6145c45d83fb04e60d0c16a8373043e0874bbf86950eee090445e827d274a063c3eb87db0f824c64458830902860bbc768903704e205bc0f54459918a145c45d88c907f6116412086510e025dfc32c470191660fec1538025002e22c409d8115133a3f1232cc27306860b5410f821b043a057c914817f0682043c45e827d0f763b4481b8ffd048e150403d4651918a145c45d82d50ba20fec15382730686087c10e830911620ddcbbf92290d260d04327836d117a1ca4ad68725118d116634a83fb854e09cc295851907f619341b5848d054e146429583fb0c9a09cc00f801706c24f7c03b80910e5211644e68993095a270222cc2d508b222fc49289791afa23fa22cc459119612b4463445985aa174429585190a4e148406984590ff2261449c8d7d12211166106820512150fee31d848d233e0a9c0d48273004a194422c88c913a2264c25788eb07f60db4955890e87f704b427191c102fe10a40a88241246e0fea22cd19f091a194430a845889c7083c96b812d2f45116616a872f08b2138c4cd89250cb24af447f88cd12f1138e39784e3095e23c425089b10d4747ec332945289c7083439282d50cb2138c2de932f04ba254a271c72f0e4a0b542e88517124223d425788cd11a6248c09686a1238205449ae892b016e138c9cc465985aa034c2e8937f265a1dcc497465185aa14ac28c85270a42231c4e089c901a61744bce88d08bab4f3449a44e385aa034c832875b240613a42e8872527662294490893b12460b8ca2344c391a22702260c7250bd1123622581a888b3232432b88ce87fb034c90c43fba62a5dca183c21f1f6a0aa47e241a985aa175439886510cb206a4176c20d01a61c9427485d1101e202499f87b10eca21b490e827901d603a4a2485e900aa00b42cd853107c2170442f8867230a45a43a687572a2e544c03f946f03121b220d4c5d50ca219642718731041a0b5439284e90ba24b0c8e381a90e020bb495d84c109860c1a176c2d511560fec1fe838101a60bb49509219241e38ac41d802d00ae14c42ac88250b82473c42f86a3013a116426242ed85aa22ac26b84c10986123410682d501a60e8c39284e905aa17441b9821f043621842f4918d10ee21b4327848b28f2480c09e82ed04f12186298855907aa464c42f886710c21fc43ab917728de160400084a3076522ae1fe820d01a61c942e8921d2e9e1ebc90188410ec621b4a0d80eb289217a4016853126951c061fc87310cb208342ea872509f213a416a934f09fe1304261848d016e0c1c2d986bf91ee114a183c3a305aa17441b9821f043652742f38c6d10ee193c2459479027a0bb61768307093a25b2246c20d05aa034c39284e90ba20dcc9a887810eb631fc2469203109a09e41768584835319642ea865109c61cc40d482d50ba21ebc90e92c30e4a21dca2485e90a62097c145916f28f9138e13982d513460dac1b08929120635f44bd41a9841a0b5406982730ec603a40d489a306d624a405f890283530834069876301d203ac392884109fe13a41b992c3238e025c1eb86bf091a07ac0d484e3105e4624b77947d12a51afe06985d10d7e21b4901921d04f251f48c191d88d7f1744a2485e92dde460ca3246598ca21754398872504e60b5446088cf06d60d8445988b5117a081c0c4824726861ebc420880d28f2506c980813d091a23141d188c308c61262328c5d50e62194432bc2d5137222cc9dc883f10e622b445a46518e6208342ea872505aa194499780d30ba2179c43b876301d600b403b886d2406203405b827306864fe4a4e86bd09f21464293821b043a171c32b845304865a741e683ef02e650cc1d4465785aa1c0449446518b7a24a4328820d0e4a4ee446c883e8ca316f416a85d101a61c9449488ab25a20b5406985d1041a22ac3d78279243a16d42dc85bd0e4a13a4328880f0eca03ac0748055115e23f2328c2d501a6174445587af04f248742da85b90b7a1c9427483732586471c1c080a100c219441ec88fd26a2483c3ad84d50d7e21349b686590cae1612328c2d50f5e487496180a10702471c06985d104f2156c2da85b90e4a13a41b9921907aa135435f947d26da213c3ff865122f123f63ed827306860b541b9802d269251bc3508751109e027419448ab8b6a16f410688410ec6)) (q (ReplayFast.packedGroup 6 0x4fcca1684f314f2074438486930c86558415c82a91b1e2306aa592e8916b11d423b879b116922fe3848713117b190c34948bb8f3622e638981fd060a22d471c88b11be922d627a83cf1b8237cc72082db0552121c62048b38a860ae43a848b18a860aa43a848af808604ea455cce70dfa2baa42bc4f509ee5cda3ebc5351b9d187600387a50a6e25bc42d88570fda218ca2c8e270fae393469682bf0c391f5e13486c723260a2c3eb489385621d42440c03d023a48841c848678b1614b2430c48723b1217e27884f312e2220426b84d516c51f066a08d390f823562407cba5174e13545d642f1adde003417847d98a820accb4647d79c7a55cc6ec47c18a820acc3a847bf895a128c66c47ad89ea13dc2b283e907851dde27a84f31bfe552c740475f8f2253fa3a8d5992616540a398c10f058600ec114878d10fa11f4aaf94951acd1c064fe89f709aa27e237ec4a5095e3362369d5030a864c2cacc4669800e38d408f46598b9e1c9496191f50bcd195eaa58e128ca3014c294461f81aa173c962461d8076528230bc53f252256622eacdf7090e37d2295d1e326e64aca290d5b32625145e09b955a89a706cc717405f80be120a261c4f509e612fc67f43fb803e31f21d2d55f1be50c8e31d9274860f5a5c7fa825d1e690bd64c6960706061c0c4db42ef9f1e097483942e78b86171493e42e385c62bcc2518aec85c712941d242e184120bd43af80e885ab036c06e91f2845f03fca7e41a98cd2055424c41a18cfe0f6c1c787eb0fce21f48bb91728047068435c953f067a02cc0ec84d2803f2d0426c8c70802f007c13981a9002e233c1b488b8802f06a400f82d506e609cc10f80230436087400b80d3045e24744b1836106d625244ab88f90196062410280bf05c23cf46b181eb1e7e04f416e82ff12a908be1398369035209cc117820505c508be0d48273045e0d744c3422f835224ec139822f03120b8e1b38914845f0b5412380d304e60d0c170822f0df24e444e8422f85aa0dcc10f821b03d604f411782ff12e908be10d821d045e0b741738ff285c30b54123827306861ebc3ed827184ee1bdc989422f84e60d0c16a8373043e086c10e83231fe21f6c0f582e1206d06a60d4844b0352113411788c90cae231a117c6bd045e083410284c2845f0b54069801f04e608bc4b089c1126a09241b3890e849302fc9e3422f8e3a0b542e880d3003e09cc1b9852b0a32149c290822f123a249449984ad09d224e428b892104921ebc3ed921d04f20d9c1ae88f512460624190942684930b540698763095e03ac46980772be908be38e82d50b7a22b4997886d2406097490e41e5a5ae0db203dcf6b05663d3a00fc2e307f609cc16a801f00f609c449a93e50da501ee00f82e307f609cc16a8377119a1754138401f803e0b8c1fd8273043e0ddc03d88cd06d6079484086fd0562187418341e585c6079430e82c31339079628c85270b8e0fec1718271003e0b5410f821b05de248449188af127609f412486170c3e3d3c7fe907f045e505cb58407b84e60b542e8801f05c601ec1fd8023002e032c32c86d306c21bf40f282ef1245079613882d5043e086c12382490ca2248445788f5041a09f40c48f4f1ffa079401b8541045e1a94a5846fd843e0874840978f124209f449146d38046005c06583fb05c609c415382730a32149c2e3836d06361b4c8738f6b2a2e484cb5846d3854e09cc1b6831b003e0b8c17787311241196601180170196007c17183fb0a32149c10e87250e3a194432c85c712760bbc6e546598046005c06583fb04e608741b0892305de5e3a328c271054e09cc16a821f0636091c1b68921126209f44499081091b0b0c7d241e585aa034c139834306e60c9c3eb87db0fb21f743e087ad114a12340f286fd05e512364a5888488b31d44a37401f85b20b8c00f83fb05aa14ac10f85190a4e086c290821d0a2e24e4138830105fe091c38581f506822542171c01f00f606a4139834305aa14ac10f85190046149c10d8521043a005c17182d92f1a0c0417f89cd0e1607d41a0895112720ce424689bb262a032a171c01f04e6008c00b82e30612248422c895106be194222cc2e3061224840af83fb054e09cc16a821f043a091c24686590f260ab415e8f9885c7007c1fd82d508b21c043bb82e30da624d23bbc2d50da6234a380c2d50a561464293852112721b4e123870085c70fec17185750d290b8e3df8459063601ec1fd82a704e6008c00b82e30da60dac065848d124a1ddc3fcc2410d291dde139836b0eee224c0bf47778a5614642938521126612848fd892a8e030aec32c46d3854e09cc1b6870112750b8e16a85d10e3a1b4c4369203243a091c490827d05c51b4e38e91e905a90b8e350827306860b5490187d3114a0c9c17181e3288d116622c86d30e63007c16a807b01a60fec1398373126e24d4491892f06ee17441af836109d623d449d820503161c7434f937b12561ca633286928da709cc1bb86d3119a260c380c48d016e4f12369c023002e1946065848d85760fec32c825d07f6087c1548f5888b3007c03d83fb04e614640118527002e254415d865112d20d7c1b084590196171c7c7445984e602fc1af88fa803f007c15d801f06160c3c32883fb05aa196412386d312e61234185830f11ba086c1218459011e15ec4b546d3843e) (q (ReplayFast.packedGroup 6 0x17c2f693f3079a16040fc80070a6e216c42c87ed10fa0e3ca538e50856b0e649f9427f856a07e413f816d03e50ad60fc827f000e0ab4704853508f6557c4498dec855b0e640f9815f0e1d07ce0fc81fd0e1213c427a81f30e260ad408782ad07321d62156c2ad03f2001c15a94671bda043c27984f5074b552c23d42b5855a1c4c0fe81f9056a047c1168305000e14dc3d2827f013211dc23a879b1ad638247098ded06fa566441685ff0fca106470842ad8e2607f40fc82b5023e08b418280070f4a0ab413f874508ee1e6c34383a5145e0aa46f9803f1cf90e9615a84f109e619240989562855b1c4c0fe81f9056a047c1168305000e14dc69982b928c61e3c077876d1b6e36f4156860709a50ad60fc80070a6e0ad432b84fb021e0ae4a3384810ea20e9227dc657056a07e427a84f304fe1cc415d82a909f63802398c1f9000e195c15a87130e121a4429b84f109e61d447288681145e04c409b8a7f160a135c5854657856a07e400385371c12388c01f95990fde1e449ec949b1bd913eeaa58478845f0b1c11744c3aabe37b215ac1f9098609fc27d8e23085235ac15a876b0f1a109c4468e1e89f707e4261827f000e14dc15c89c728ce518c3c7878d01ee1db443e81190362195c3988681085a18ac361877689870e6427d873903f21c4c3848691000e13c427a8de1098628bc09893f2898707e438987090d2211cc0878099000e378426182bb0cad130e7068d6b1c26108c2618e1089f707e438987090d2213ec0038d3d1ab20aec3408a2f0e1e04c4934470f83f21c2427884f50e261c3a32bc4291b0d0ad627a84f3036200d408b82b501ee195c6f647598d2e05f49f942b581ea046c15582b51c4519a629a91c50fce45dca4b44fb83f2001c3d6875907320f343d280310a6e19a427d805500fe1d3c42e94d489f713ec08f8057286e3942334c1f9000e1eb43ac83cd0f4a19a472f8e9128661fbc34087c08f5b1d641cc83cd03f2001c7048e5f006650cc3f787ad1b651f066f387ad8e9e53023b4c3df29751d663a2807703fa13c427a81f303024fca3a2c1f90e121c4c34b473581ea0aac08d470f8d2e4fca27bd18910221d6200fc01f09b6135459f44d395fa03bc6de82c905410e4612f828a855b2bf408c80f709a507e63d682ad0e6a13dc0fc82a91be907e627b82a7055a07e41cc8e3907221cd41e681fd09ea07cc38984f32a9611e43cd8dd3060a516415b87ef1c521e441958ddb047e060411791b11ae513de15681f907320e5c71c4391855a1cd40fc8399079a13d42798da708f603bc00e955f072238e46cf8df505561d121c8c4f509ee217a156c73503f20e641e681fd09ea07cc38984f30722557c18182ad02fa369c077870f1b3637cc0b682ab0f820b6c6e0823f1a822bf43b488a68e1f13d40fc839909e60ab46d380ef0722557c39a83cd0e1e363c15c87448e1f1cd4154870e8f8313c427a8aaf159222fc5638acc8e8b05b401e950f0fc51c3e0fc8397879a52ea156c1f907ea1d1438783911bfa17b423a955f0e6a07e41e6842b055a356474b817300660e5c90394c0855b1a0c29f838f0fd621f47418627055a37fa3a2c70f072237f42f684752abe1cd40fc8399079a1f041fa8c7b00721fbc3a787448e1f0e44389870908ea1a4caaf873503f20e646f98e51055a1a0c5178131026e22d46a0870f02e648f46b748b587ea07e2387c3990e1e1c2427884f31a8210ac0b986e314f11f066c38d67055a1a0c29f928d0c4d1d1695f87c08bab05cc53c439183f20e6423d84790e6a0e4411e8399079a07f438983051b9237043cd94591b8e36e21c8c39908f211ec1d183cd03fa1c4c11683050f360e448ec88610baa390416d96490f321fb4a2c439188f211ec3f887e50fee205c38981fd045a0c143cd83a30e8a17546f98df7071e0e4428391648e8b1fec3a2885785b6592239ac1f9079a22d439a8ded117236ec42b88c31c25215e0fc83cd0732382442b84751c4614fc1c787ef0f221cd46f683f51a7a00cca4d48b98e6a37b445a885703f20e6470483cd047e34f401983910fca1fbc40887911b16384c23a949b1c451cd645a885703f20e6470483cd09ea13ccaa584791c26374c243831b28b21f943f8881107ea34f402b83b30a16116c25f8e112ae6107c20e8dd51ad61cd470f48b583f20fa4706485783f20e6427a84f309ee369c00e88571c1a217e2b283ca90af07e41e683991c1236543f187ef0e9e00f41fa8db5298234f20fcc857116a383445c87130e1213d427881f903fa07cc45a88bb02fa4fcc3498643285a3654279885f2c5a074415888c11bd922ee42b88b51c1a07f411e8dbb0e260c1438488bb118a1a4c23a879b1c2637b4461c48710c2528ca2a48bb90ae22d470688b987ae090469e48b58e2607f411e83050e12230c45d88b9118a1a4c32188b49173215c11e88c311721c4c463942d1189231e27884f310be04b45718ae509aa2baa45dc8c30e2607f411e830510ae1c2427884f3118a1a4c32188bb0f3637d4154942d2c5923160fe84f109ea07cc9f98241030122ee38981fd060a1c24349864308ea11dc45d48b98e2607f4182870909e213d40af93f30d2650b4321847508ee1e6c45c84f109ea13ccb168309191a129464548c3918605b40b982411a61230e0fc81f309e21c4c27a81fd02fa) (ReplayFast.packedGroup 6 0x942741c40b0b613a0623384989cfb15147064e79873211fa735caa72c7630da728c04702fd1c6e391871b1a3939365658b11161e051c56d4e418a8e1b5c4634db586821acc6da4a6f94de0c2c5364e3d8a8a53b4b6086df0db2231a4aac9550e2d24962de8924970316f49fc4b759702136c26a8b749c731c4438386929c6b1acc35b8d269c5f583c8da4e298aca5b92713c5b125b5388e09380289c3f1acc1a04dff8e1637fa6b3cd6711a1384e34090629c231b842a58e0d91b2171a704d2890d22199c11c4e0186162a72646c5ad191937fe2d8866e9bfb51d42404df78d7255fa6fad195014e0d7c1284df38a9652f42e34ded8b8a170c3374de791824efa6f0d195014e0d8c1284d6b803635aa6dbc11511413236199929c98b332a46468db718b1376e9428dd9a94a468a6eac0bf168523fe39788fe9b9f001c1e44dcb8ed622fa6e4d4b30541371e0f8928b0a3622fa6e0c70b065e0c0a6bccd791f8506a60ec81a89b7b1684359852c9b7739e4336852c98872aec1868c42992331745758309192136e66dc8f7707aa3df26dcc3db27a936de0a38ce485370a6c1a08db58d6e14b26d9c17302da3afa6cfd23b02da3a626cdcf810d023df26cbd23b1d39365633f8f668cdf19bc335852c8133295404c4d8f8ab63ce26c5d2f71b134ac4268425984b2361e29182a48b5716ac38b4d79856241fa6b9c3e107aa3a8a6b7c5a50a5935ae010815c90bf217c0e481c317e1359e19881fe9abb1b6436f871699b305cc66c449580e212526acc3db215134c669886870d06441a6a0c68121e534f669e90ef07aa43a269ec3cf07b643da69cd58d2a163bfc1e88f0691df417c69c88ef1d9534e61e883d31d992c1693e869092b7256c58290e89a6342dc33f90b2813f1a04299809e9a5b3e7c0b490469a0b029c4c0825099ff02940654cd982da3ada64bd65d1db1322e45382f911b214b2638c16914f131a60fb81f103a5315638587030d21310615c946297e305740ff4bd98ab64062582d0f707be3baa57ed0b705863eda576c63705ad2b9693e875893eb27d41ab8a4a95c757cc9054acd8ed608e2563d28303fd27f607f802893ef062c34f937693c714dc29e8f8a82a755c414f81531335274639389cda0d21b8a32bc657261d27267ab91be938328bc5f88a9a937711c424c424f8532093c01449b9ae9228ba4dbd39d127526c697b84ca9097212ca3a49ad806a1db43ab94be934751d4169499da906088a4cdc8e1060a158c2ca4993a1b206c47b148498a8221224c3c53d0a823fba4c2c4bf0a0a141ca6e917108b525fe8c488112dde003422e479d806e1e744bf49839e8212624bfc0372a4925eeb8384b492f3207c25a44f384d613ca4bbc6652b9925d62788a2e92e74c3c389496d8b3246ca058c0b1015a22e24b5c8a7054125a64b48f8504ba41aa4b4c25f04d63d124b1c4a91a0d25862cd8f4a92af4bdc2684955a5ee1cc24a8d1a510971bc4aa542f18a7216641c084bf0be6212c2878801102e0bc2278c4f1095a129c634494ba562104405a49498822133249dcbd917962f142518bc69273136c26a8b5a926f06740cc8028926b1a4c33082a0892b12549ad4933829e07fa13ac5d104e924c606d8452925f190c16b492b86123a22494d2db13210bd6147835d05e9249e231972a924b062c38e835709b24edc96f92a692470cac8d249218e2e001c99a4217842e5d2a48ec5432b31245621d9284922301bc03581fe921f015c1ec8169005e01fa485c1c103fd241e35783610dcd240e05781fe91ff199c34841cf842206541af81ce91bf07fc94188de91fb199434b48fb87d6127247cc361189923c629e8224800f001c9924639800e18e2475c0072719239600389ac91bf001ca8648dd800e56ea46cc0072c35234e0038d0491a3001c6cb48cf800e39aa465c0072dc5232600388e4918f001cb6948c5800e5862306c0070c19230600396e0917f001c8a048bb800e5baa45cc007235922d60039414914f001c9a24893800e453a42fc00727b9216e00393ec8f83001c8e64105800e04123d6c00722b91e9600391ee8eef001c8ba476b800e49823acc00722b11d4600391988e8b001c8d740fb800e03ea38bc0070e2d07fe00381fe8e73083c9ae817c8e63001c30695088e2749f4349470f800e0704a864709800e4c941e34657800e16a44d6461d800e086c36a86db0b86498429640f381e6069c08e44fb8a6a0e5227ac6072a3d13ce8e5803728d913c662c84a318a9134e2af88468987062cb45441980625282156c4a3145d09fe0188d5c83fb09acb3141f98062539a0f9c02104b1047e1ea88c28133279c4f184a313d5017e008938080b7010c0478e74800f016c0fe84f109ea1c4c0fc81f30e8a017c08f822d060a001c04c8309061e325c2528c9e8133001c153827f00be1c4c0fe81f9023e08b4182879b021e02640f9815f1ad61e4c6c4400784fe017c23b81f9000e0ab48db8e08855b07e402f811f04fe11dc3a281f302be001c27884f50d0e4fcc51783cd059a187202fc74503e6057c27884f500be0ad423c405f83f209fc02f82ad05520a9c087809903e6057caaf8101228653f46b342ad80be0ab471184790566130a02fc1f9000e378420c82ad1c46382402f85ed0c2d10663a281f9000e378429b81f302be1e9427884f5055a)))) (q (q (ReplayFast.packedGroup 6 0x23149b8494781fe2322137c24704dd244e4898eab07b63a82489c3dd07c23df2486c947121a244aab5d6951f01558e77383dd218934e600e80df273123be69c825f11dd514e3319452a2830c8c3484bd98ab22f6235dc3370d752ed658c834f17693b3e8a08eceaac32a1c54b830b1509557e91e80bf14dd556e16090c488db11b41d85557816610ba4a3d0c1128e3b6aaa8d69f21c545e60fd9178aa8304940e08007005154ee10289e6aa5f083410389d6aa1748f453f8b1313d6542c585552d8696331aa93c357069a2d52a8fc4d91a21543eb3b90c2a2bb52ec85f4ffb9ff609a48ae550da97642a2a85d3c915e5542657f8b0d09462c4aa83c6330c8a14b2a81c2a528ea54b22dfc53d0b7e08aaa7bc2bb05523b5aa62d07705664312934c2d1298a0b5a76ecedd24d23b6aa75cb6b16b9539e0fa8956a9ab434c33f90d6a9870c643e582288d7716b435d54c1ace63d9a9b0d6e926c152fe9cc82a0a967598c85454b187c23bda86cd0d907ed125624a8448a86350c48df54a78aca1122472c21d11c9529610e8047014e3d5c3bb54a386ee323438b525783e2495aa4ac3bd00e9520e2b28dcea8f31ff4a55547387d201d2a36ce9306d924863978375124219946e754638cde0c129b0d58f07864d842b68304a8a719941e4544d8602125417f543f84d236ca4dec497137a1262a1eca71257a29aaa1cc66f060112eeaab84baa7ef16f458951538b5216b43a84f3d85ea08e279ccf391e7a4fda17ec37706ea3234a4795fb22a61c5c17e8d66a86f4e64152541fa50e49224bcc7eb0cfe25e2315cd1f0956341a312c62b0a0e18929cac5bd0e3a4e52711c1391c4536566ca8f6aa54f1354a1192191076078441292a6a4e307bc938541d92a211e2a0cc4d914b13b761ee83cf1db92ade25084af156d505e2de85e4a82b02fc66b5413820e0cfaa07d39905454fde7ad826b21694fd64b581d901fe11f29f6cadf1986129465a53eb84ce3e2a9f2d66f22094c062919300a7bf226488c429b85360f222c2c4870b094f7658f818917754f662a0913c910f5aac44353d5a7aa3dec0d98f20a7ab06d40d78fd68537487c31c419983320a6a272c2bf09c9072e0e581c503fd37fe3888dfea52b144494a53cd854657cc46453c78e164fd26c0d0e5056641f2396c72d1b014f165d395ab15092f165e293c52b222a5a9e2c4a709662a3a9ddcfc1056241f29dbc54b11b21b542e353b5945627742528a2698d731e455e84a518d54cf629b933d044d4ece37891a4a74758bc9ccc107020607fa8e7c72b239d4e5eaf988c08b57169c2d5538da61e5682465c96f0a6e549a2f5c5eb11952f165e28a8b09562f2a864d38d21820f3c864538d87aa0f6c85c5345807e4d129c0c70708914dee3938b04a6ef020c8de53698e4e1b9a9adc1f108914d2eb4a90c10cfe43129a4caf723b1096619a8258a68b00dc01d8f20a65b18f437553258e221c34309921088d311a44d851cd8e4e4732980c5150b8d4b7e3b5852ca5bb55ac5f552bf962e2eb41a78b9c96eb13e45ba424f843a093a30ec5c50c3946fe1eb92be92bf07c44af462984e618a2079c03501e50e4629e8390852f1acc14b460f8c1e46fa38dc7210e35249e35a89269293067c4a449078e56241a1f6c3ed2e614b460468089258b005c01448d7840a235a3bdc3710ef54aae388972887170d7c1c552a584ca4d2230cc7210c310a36135828ca523083cb684fc5857e0b047e2526b8bea49aa946d53f2a954a2605580af117136de1018db69c03380410d82fea5030bfc182821f0cdd49eeaed927aa4d30f5c85c4e9995762c2c56c8e991619498600c8692852f0a5c19d4e93804206747494b4996722d245b0523b9872300c61b8bf9028e302a62ccc5919cd2dae53d84a916d52d9e59a930116cd043608693bea427148c2d68ecd0e2d481e7a0849a96932d3c5b181471691041623d81051b4d47d638f93969b7736ec38b51ef95162f2c2588bc6a39b49f458286d50e2d46fe197829ea37b46f48df91cd152547a60ce917ca39f1ab438b51cda37e12a45ea51bfa37a12842578a8e9c4f1c2c71351bd95162f1c2528bc4a36747e449d51af926655dc93c51ad858e0bfa8ccce032cae4fda156cba7055a2e8a670c6391b9d25c61c09784927325c449c8b6309ae33828c1c27303aa075c02192829d8f09747634f4784ce096c7a3517983ea02d482e40c18072030463d50459eb609748225175867e06644b5833aa2e7416412e8f6e97e31e945f848cb91965b942964e818cda15ca0aac1551d0145be823825d1eb9416e134825f20b5459612f8eb0a1b301c40a883ca9feb097c1348ff49d9f4364767515da08a097c85a5159807e530a8a7c25f04d63d228a0c25f04d23b1a87bc2c91ac1221eb368267110d39467289240a1b3096c779506b82d629e282fc3bd00514066b24848505b23b327fdd05304b642d27d2cffb04b6407a7cfcf57005203ec0be4f4b8b5a4a727a2ce9d04d63b9279ec2671ed13ce6134826b1eb53cd613590c29ad709446b588d09e0f5a74135825f1e7d3bae0a886729d97323431c8ecb06621c22766c5630ce53b2e94e82510a3657fa751c66502b93a660a38ac89d2f08244fc4e018cde0c0a6cfc66f2501365e6cf8d96980f0c2464f49c1938238041878c069c0338045554e898042) (q (ReplayFast.packedGroup 6 0x495c05a53f1a93a28ba64dc537193533c627484ed09de33c2170c0d505c129fe53d93f114fd527651584a3144d4a2694491f2a28b49f434b858712e5421e84382a921613f168a282b71f89507eb018498a7b7162ca834afb8a6e2bec2c05303856e556a979d6ed15f9187e38e861ea5a756dcae94259a7b62bf20ccc0af04b100960128198a54f031c96952658cda53aa915c35f26813a062ec8e80a42713e4b2551cf86c254526e3c1f71b8d27f610f89fc9adf08746b743298dea0ca2190c36f0641054e3038152a36746cc8cc5173840a4bca46bc37311ad389e3888e268b5316a490949b7936e4662720c6dd1c8127de26c89f69917087c645470f83da1c3a8a4c54b26053e3615d90a89a8312c426b8ad697a72fa45ee84d9163d2546b08970e8e6f1a0c5b346c5a63e241cab24679ae7a2a62232c4650856109c20e80172bca58e423c813905a2184433c96c10d8a1ef42a283f507d216842d287372a964e7cb0182a5093a0cfc38297768e6f1bc46c58957245649a2362c465084e58e416886792d8211e4308844b12a21154af281390856591c1538451083a0f342d98017229255b46a0824517a6090c03b86c50e6e34c47c6826722e51cdea858b6722ba58f40b8873706ae30fc68f8a6712a6348239bcb7716f62e0c4fd92a716fd1b1696e91cf26961cdc36294f914f1473e5f38bef141e2f8410692a69a830f3400b96031a82473c11682432b1e4b4447d82a50e1649926a0cf471a822d9a8e7d2dd293a1c6c9a586c52e55452623c82d10c22579409c96392a961bc48e7931f24d25b048bc914924e3507c121514984764b44182870b270d2e8682b825d1ed92d9ea8f8b7b170613545bb4951ac425d52232c42b084e005caf2963908f245248d593d7084e11e4b1c842b08a2107422585b3002e2544b3f89c52ada11945b385c30b8a4964938852c96cf28bc5b38f4714f212c41fd4b67a5ba2c5c5d0977b174d25461e69143234a2544ba481d92a7e4e7cac783a307d208b4af48f4714f22d9c82282c12ea52d9eb6f81712a3e2dec5b389fb16fe2cd4b25933eabd34b74a4e871b2c1e5caaa4ecbe7172e283cb25949ca29339541089149229a259cbb781350e0a0754b60930101124a5cb6b949508dd4f7e5d384b115093e36343868304ce3e3288ed70715f93cf65be8b7916624af45a94737a23a457233cc5c30b8a241c39592592bb21cdc0f78679119d2f4e2d293d704a6006c79e46c5abd2447436281b517d228445f687b517a544769ef86812cc64472b01c1f503f6580abaad5d92bb9595eb9481b503663c72af4d4b32cae1a04af457539ed642dc1309054933b00dc4ce5749abb2241c39588c883ab4a0c0ea5743817e2d0258bcbad162e136c5d3573d97de12c45f451ab802646aab98c135024a00a2b96cda32bbd583eb078b99142252745f6560f8c36583ab95cb15164252744f7551faa3e136c26b8d18a827168c3de4bc18542504c14f4347868e0d545e057299f6e42c40d88f5aa45707dc9155727a2f20c0ab90c267208935066a0917304ce54326a0d4bb2d42350487741a18a660682af8c5a52be24c7ab87c1f30e2d5c1ea949142addb377c8a1552f841654bab75c2a1053e041c9295173a9763d727a3cf4722e55ba6b3190c49f8b0aec8814afd9fa63f1457e56e3810e00a2b70c08f263119be1f48448877319bc29692110b1608dc1dc8572a28b451485856df856e34c26decdbd067d5b76069877a9fa70ae415b82bb1fa55b5e11e96d5a50e08e2b69c66f0cf15b468bc82fead8b438433f90dcad5708f4ac7569d9a6228ba86cd0d903015a6e91f8180ad334e6414e5697ab2a125aa75c3bb092d2d662e785d11541064e0c980b494e72daca758b59094a29ca307c60f2c26372ab46d57703a15a2e0e481c30f495a1e0fa849cac7b1b4c876533580d20fac99a55418ad251fa311c6230449444e23c963908dd1dbe3b78118a05b444c8ec902ca5b74b6c9ce5479838e5502735d47918f52a8e735963d15462aaab1ece6b2c7658f2b3fca2f145612c44ee56798daa1b6c4635639ac72120aac8d591005159ce37b92baacdb2984b368a2aac1b0844314434986920d1cb06551faa3e347ab38d6951df559b65318a35028e28eab33c7210bcd2a8e25184b11545473e39b91ceacbb037411c5635a5c2468ca49556b88860fdaa22d1a51ba611e2362c1b50d8a55aa657d445195e58d45b14caf86aa0d1c6575657ad2a43ba5b5cb6b095e128453b56538f36076423d564f9626136c53f564b8e361c7c3928d20a6f3036c9bc561b91b25a6c38b5619a732233a39bc7050e6d3a061df8e80ac1f0d54af45603816a3d02affd0690dcd57f62a185410a6e4482af4d66321e54f9eb3190eca35346a49f355b78e0a56daaf1c1970999494620e89048993075c9288dde8213042426455cd86e65d0a8c7d18f2c91572e80b90e921de420c08f90eaab83598c7d4434996fa0d245a953ed86aa0d1c9f655bb98fa2d041a78c4cab6f1c2c3888dbaab6718e429655ad85723f32ab0d56106120c3c5d9557b86960d5c6574337aaf65a6488983d9224107ce2d6833703e6233aad5c6830d0e3e32acfc0d3049308341245599a0d21b92384c00703fe1c2406d8028ab233d5c03a558d8cde4bb2481c0ab1205562e9458d66aaff03240638f56aae7) (ReplayFast.packedGroup 6 0x5794288848902760a9c22583cd0d2a146428a852f07d608ecb6888272f1a55b46c480cd19e2551c04c8aa3143e1a6c1b985d111d61c6c636867d297645ba475c8eb170635f466348eb8ba24af49bf8b54904f11e422a869522261214a5d88eb25ba089447a87870fe240b458d8be117ce209c5f74b1b8d064d2a475d16f11d62c6653c8b67096228fe1868b4a91d73dec12e90608e7334b47644489811e094e42a96d70485064e9cf9685234503063889703089102f62a285110182090c10880bd229604ce91488be817b03042a2854b085648ac8cf8243017a15342888695090604dc8cc80df87ee5b542258dda818302f42a585450d2a153428c8513233e5dbc215841d24564a7406080df07d611941b381332ada551a099c5152ec204ca06fc21108a6538ca7080de8183023c0608931032504ceace93c50cf246641e697892dd2186caf78be6817b152c2a2854d0b66467c215841d026648ac289929d0422146405e844b254e0304a7180df91d6120c0fb80430386024472a80692701030658c8738817b08ec03b922b04225dbc34a81a50a321454288962123a2114c1e68089011a023c8c1928321160d9c1bb8ddf2da202f4678885f0ce6033406f871701261a6c0608a1f06e6174412992130bce31b443b886d0ec6480c58d82772a76091c51e40bd8a2a377c03b86950a32507cb0180ed11be024c9c480cd018202f42e882532426179c43b886d0ec6480c13b82471636277c51f8a21091228f258dc20d22ad094e2e88e9904a621dc4368763240609dc1238a3b0412455a129c5d1115a599c68f40bd8d2a14bc622978f22de0e3c3f7879104a602f463c962b1a35094ea688a64817b1a54909820d22ae457c41f84ff2ab6365433f80bd293641f2060c695138248ecbc7916f242603041298bfb181a30f461d81471809030634a80c11b2a2872129c20d01d61d8c43b940d0bca19fc6114133885648ac20e8211233e152c2a286950a9a144c288824304a604cc22983f721b25b5423283671bb504ce28c851508964a9c09983892226065c48891e487131464288939f0472004406e8389132104ce9708443078258d44ea9135234a04cc0264b19810a481258ad3f323e64bba534c8bb1d4527be120817e91eb54d4a7c8a6913de083458c8b231e86085458e88f522b62c8458a97990e4a17443ad8763240621dc452921d0bd208b412285750e7a1a5491b8e490c7618bca364b19a9f229a48cf8b1f095a128c58c936f16352c76a7c8a6900ee05fca9a94f914d201dc914979b16365e742518b230b265e8491b86150c7611d42678b25163a500c911579d89422c62bcdd4f914d201dc8fc94f9042a29a2a7cd79b163253e45918593233e2c7c39788fd094a2c6aa7cd19f29f15e6e8cf84af163d4ade06985d1256d5e668ab8b14aa6b467c58f52238d3e1c7c7a189ef0686083436692232845244e48982672c51234e1f4953481f703eca8588d29e6b3cd47ae424d8b360932900d695217d115e01c845724015e562d18d289e333c6412f8f2ca4c31c9c17385c324c1188e2a08622aac30a9cab055a3ab462a4abc6c94b08d600a2bc4cc67217d5676ab093c4933b06c44ce5323a8ae3262290c36f01a61482572c54515ca53b28b6c56507d245b28f0c46326464784385959caf0f02149145785806e089a8c8c03123215dee52480bf16c15ddeab283612bf55dd63068dbb08dd5dce03180deaee30efc24e4ec787ba3b1a895cc671df53c161df92d29d8f0f3c7824e9b9d36099c7634f09a2560f541f08f08acab59545b0576d84ae10ba1cec39d009944ae89583d71e295d9626a8a90aec34e7c889575b8e465d6abaec81108b916b62d68254aeb71c945f55683ad8255946de45698ad25a0a894d14f07c223ca570c3e107ae44a2562ca7916ce12cc49c48a7a5825b044ab46bb914e1aec38b499993322b840a48ac4aeab156c1194609892215b43048672aea748140be46f58dea1a22b3ec53d2cfa5ac2b9ec63907915cae0598448ae1f025cb7741838a86060aae7c63d0b8a46baa9bd5cf2a6e48426dec2731b79027e8489123223e40ac04f90c2a99f3cdc04f8f52a81f23cc1d483df229d46be139906926d1461e49c8f46866b02bc19a94cf281d182e93c92ed0e0a182c8d7837a852f461c14b57078d5e210ab76c25f1d9155eeaf89564976b2ed4abd8b63069a2d3a5dacbb517995b7e208842ead8f25a41e783a8921b23cc1d483d312d10c8e191942c866f243415d8336ad0b1244b0d53b78e161c0c9db567f9eae47cc0be564ba1ba3f040d88f66ab5f453c47983d912d10e1e28e85150b2a0e1a64cd2e104852d2e6508b4b09b232626c3c32b1b0e56ba9ffc53327fd0a5e14b852ca29f453cb4253d9845259ec9ec53ff8cfe18820ccd399033147a68f4947487f724e425683fa931705444c58d4912923d5a5e9d40317a5352649c8b6727fe129c6838d4919f958fe6718d03094e346aa9dc6552c7d54b6101953a9e9b097c7a647318e6256a42375527aa4e54b45c1505784be415ab07c2092b9957de58f8be9069e2eea233c02108ce481a0d4d39f035157a679b825d1fed574eafb8a86aab7348426a8d14aa3f5b1c5f3551591b256caa85c1c30275281606980d9140953ae05180de914322845ee4c6f98de129463e510b86fa0dfc885549da452))) (q (ReplayFast.packedGroup 6 0x24ea487d1791bfe0c122dfc9d525c114ae1ee94ba884701a41f38090825704ac3c787ed084624748494423884614ac85385bf0a7a04ac3c588630f0e462420d909b2142025c8c9849509b25bba295c4270a5610ac7ac452b8a56424a451c3dd257114ae095878f0fda076a095c8a31eb25ac4853812b29fe308a095c0170a5642944518f592d62429c2a285bf04ba099c8499043211a1694ab286df0db222d484082411dae04acbbb8ae4825704ac80580550a860f340b987e0914710a4849854329fe228c846842b214e097c82180a719e63ed46999080914709a464c4897814622e2295c52b0b7e424c1ed852b0b7e424c01f812b201614dc1ca87e722ee525c84045bf88523d641358427214d14ae29b94ff2f0a424c211c4291eb10cce02b931a836714dc1ec8057232104ae44b812b1f6a08f4852890f210104ae211812b1eb214ac0d98267211a0974821826b214e16949eb833306620d7c1ba83772356562c0a78dca8a5704ac7ac823b1dae08f485290810a56425ca4989d525c24a1447f844f10aa551a295d4610f1e1d3401b91be8847250c44b82d106860a9c11e90a5293e1e2c431878f0fda1e1c8c2812b1eb230f401b822d06ba06cc47a82fd2086108c853859b072216fc12684f3114617740c486a1064e4dcc45244239cbe308a0d9c26b04ba429c98f90428257108c168812b084634b474c908d2e5a3ed429581b321413a66153972d1f4d34b62119143034a08f4852812b04763b5c211908d293e1e343e6852b03823414821825b21020b4469694931736425c0c6830d150934b616c879f27be0c4a295c23b1dae08f48528fb51a5a05a4840412b884608f4852815f02563ed47d3852b034a225c696cc05293d14ae211812b1f4e423411e90a504763b5ca4f878f0f161fb44318e5f212601242169195214e428482186c7072104ae211908d047a4294023812b19fe4dc493680a90146410c84d825b11ea14ac45c8ed68a57096c29b94610f0e1e2c8c2886329d2429c0ef842d212504ae0908047214a086c10781c1025624444c08029014624cc34a825921021a1c51741218242368a211c52b08460734936904304be326621590a68847108c11d817e8847420411e90a504763b5c2118fb5121f271c15c81690f1e1e343a687cd121e425ca498c6d85b20c42211c793054e527c3b487872126462421184732136428484e8cf3085a12fc04996ef214d14ae11d8ed70a563ed484082d3057205a40bf8a848a5708f4852822d0a56225e11d8ed68a57011c0e6834328c21e1c8c29189019649b40549043213651f4a5588970a5648b261ec097012a426c05990429847109c8494c05a33a04625a5c05f00c6004438781c70f491d4e34387d68a135ac414687890a12531a145c09522ce1d4c4319517018a0d3c1454b23808254f467980a31172538258fcb1f1e2a0f6c7804b1f87ba0f848904b1d9b765cf257bc6a1069e48e24c8d51b15ee5182233c99108ce417a58dc62d1a4d2536382976a929701548c84913a092097c86547e9ad1a075a35dcff704be40aa2a6c6e322821aac3548d268a331fa48e24495806e5214bc24389929a0e42099c9110485037e0fd84948183508422940bda33e252c1ba81f103da04cc06f841d08a602f42a6854b0a321454b1c847909060e24a7080c1115e03b49eb926900d25d4419f43898a9a14542a580df0a221514229841d129611e458d911304861aec1c4939f29191aee2a282430a9a14542a580df0a22114c20e894b08f22c6c889837506f204cc2e28695017a10aca9c89d509221aec8cc8913230d2c6e0f881ed09a2118c386844928fe32624a5c13301be1074229854b0a8a1a5405e842b0a9a2c6c0608243046a2c7458f894b00262c8c23c846327e52c8e9eb8545048608d406f841d0b8a114c2a580bd0856153434a85190a2a388c8898389236a056c22181ff2aee2c8c49c8b259e8e46ca591c6951649252e2e2854b0a8a1a542a685190a2a04ec0149379054e0bd498f894b222646d41638b23164b244c8d94b23976a24e4b1e4b1f8a9a152cb1c4b1d8a96153424140c18a96153428c94e10476538c58f9379018249ea58dc13301be114c20e8b1b0a9615142a68b1d164301a458f8090963b538ca7084530a322c7422481f70f5a120a58ed4e10a321c4458e8991163f010c2414b1d8d2a4fca58dc54b0a8a1a542888243292608e400d838927e504ce2a28511042a2c6c121885502652c6e06f841d0b8a152c2a280bd085615342d9823b0116021458d821501be1074229854b0a9a14648ad85190a2a24c422487110e1a4e746c491129637085422986950a321454288947f08865d1c8be8f9f256206740578b1b2a9a0db4698911d257e0fee1fd8f469637553458d911d145d037e8cf80de91d758744754b1b945e0d0c1b686f116ce2c6c58e88f513f62dfc5c18dfb16f52c7658e8a6114ce52dc52d4b1d840a02fc5f08be727f22fba58dcf6505763e22475c205017e4ab2297c25d20a112262e785d11845064e68f937f16f5037e2a6854501be0224943824281bf152c2a684792bca151434a8511091211941bb852f011a04e41fb82432492037ca4984931b82064a297c5c50a961534b1c95e50a8a1a54288848908ca107405e842b0b6604ec1ae82c7263e14bc1fb8243104f2754924452fac72) (q (ReplayFast.packedGroup 6 0x37ac73991950b320694745971f07fd0a2616d82a905113bae94e932711a2146c291814f1dd5562e09697a4aab70b9cb2d553b8d861f62a9cc6871e0d54d60ca835f03a506460968190958f3f541ea8fd88253005c0948175158d54b6107801703f6018c06d9752a963005c0458085158d4a4609692909d8f52c41ed8ec6a96352c41eb83d51df952c6a58910eaa43198434949f7840a27da728c0411ca1546e69392368e93023c3a4551186ea372aa85c18b22e554162de92baa44f0ac491352d98a7a4b64113411f9e9e3d9c7b18f5f023e3ccaa7ccf39035e23d2a74c26b1e314f668ed93d8891b1234a64c96d056204aa246c2b30919531e86983d921c552de08a855ea7834f0423196a4a7f7559c11c53cda152077c76c534ba976446a8ffc4db040e4ee48ff81bca2b32f2c5b08cad19d229246be8c1aa2ab0f444b44fd1a8d2555a7e7cf9b056240da7d8c2a905723ec47d483d11f553f3615482b91f613f2e5e5830f15153f2615d896c9a734f340108d389f8f288c62d8b39188e35f45f94f9d9f3a2f22737ce6f2ed93e7605f8b5e849f093c63a48e78e5e239c39e4f9587b6575278fc0db2e613ade34b858f12e539964818f9e958f083c563489182fe022c7cf47e18cca4f0210dc54b0436181cb28852d0daa1b6c3b547c38cfe3992314c20f0c5100662a2868d0d16162446c80191c19157e0fc8fc70fc23f44214841b1e3e3f2c1ec8fcc83f307e475b823b1f290a062af8061007e14ec1be945922b24d8cb3194bb0fca16dc12f87f122d2211c44883b3046259249a1830b050205243e193fa9f2b07e475b8f9d1f9200fc7ca87e11fa214ec7db83950fc23f4429d87e722ee4c327e4c1f91d6e0f6c7cec2411f9d07e601987e11fa214ec7ce8fcf07be07f48aa825f1cbe1f943f787e70fe245a43e8874f22ee51947e494b71f2a45649a5952103f2034c90e820929734c1407454b7a9260b647db81730d0e0c5a8aacf9d1f9e0f7cb314f9d87ba3edc0b9823d28663e523f0c4271f6e3f1c2158f1f006e1f847e7853704e652dc1ca966329761f9412e8fd322d23e742a593b70b4a55948aa852d0c3a1b6c2a98f950c724d8c7e4830b2c9152de7e387e107b63f3aa32d46529b612aca8847e1884e090411e8fc71d6e3e541ee85431d6e01543f081731f6d529e0258e74a213529c133826b2211529e7c782691ee9528e04281788ddf1bbc36546a58ab61a92a4dc085011624daa39c3f528e552363618624a80b5954a02950514f509fe29e827ea90b14dca3ec25d2f0951e6042808b005151b615886d2a6c714d49b147cb8f965002a10c26b2833150c01f822724631e3c3f69230a80722d434b53df8d0254429cec26904b63e8a82bd0572d014e061cc8452a6eb56dc903536ba972045a03ece5f0fde1d3c3f2916907be156c02a95212a261f5ca1996dd00f9134e1bf84d2a69701541ef94cca0af09a482b532d87760fda993d5fb29454be605988d11e9657ec06f8716a5df466433291bca5bb2ac454d8247150909e62e88278a55b573c99646f58b7a330a377c6ef0de9396693a8e58a50715641ea85808dd314b483488d90dd1497e1649570a2ab1b848aa4ed784e63b5a1ecc53d07b1410e0fb9042914700cc451460b842a182a234c51d08d107ce38181f28e1f07dc38745ad8b5a4be24c3c3eb130d108e022842281bf1c4406f525386c24c9a911c66d2ee1442e103952c92170e048854321838e242a18fc31f0641054e2a38152a443576cb93518f808e51e2234c51508d107ce38681f299ab09ccacc43b1a31e0ec2347c197002e4c54204844d0e161c0c38695e308d6338c23191d119aa1124347820f094a2b9a347ccd5002e4c44a418893018e074425184750d1e33a28e8c1f126224de28e6d6631eb946fe9b0939ea33b04b4ba55191920609520eac273041e07528c3c109085d219e2c88866a3071c8438e8ceca2f3171446388b524c1459e9678938835f595cb948f65035e3efa8aac6072be1452e123834b26e93b2638e8ec8a28317148348dba8adb126c24c856d078d21e607588790981163631f858d0d2944d68e084209fdf097c82a4feb8a96171a7f2d2372b4e16c2797c2d32b0e51d24c3c43b299125b6241841b1fca3fac2138fef08523cbc4c383d9812e5ac44b6859904d6125426c967c831b0f6402b80312322089c0c6878709565bca890d723100d4366154812aa14f0efcb9f50a584ba319a51fcb67147e29e2850c1f703e20742645d1b51916563a84ecb752d653c3e88d8f0f07a6449a5dcc18b17710d161a28338a137136ca0c5097a64a1122849c72f2e794236aeb94a70b29422e3768b06a103055c17f4d198e06362264ec3cd2cc53226663830d19111bb668c830d19391a963769512850f1a94143936a823b00f408e92212389417e2a596788323083c00b81d303ae48bc052819100825b8a32bc6571b69414600b87ad248123963cd89348bb7454c47284410bb5410e0fa8d6681fb03f4a854ee79dce0acc768502d8bea0acc33f8616a017569c8e64be3854e2f8c57e4fb5806e232a7d3d40912dd3d66ab88afc9e2b0b3c23b82d09daf24dc9294ec98ba216f40f34ea3858e0c0274cc72f2f2134b6350871f09aa455497a4c99ab6e125a61ec1f103f605f2611c12d2302497a520ca491482128c5224943abd6) (ReplayFast.packedGroup 6 0x272c9ae875f078613bc27584e919b633344c79735032e26ec2a5854710fd26ee911841489bb272c1e184ef09d613b4274854f09ba106c5e189bb19b63334669898f2e6a065c20a921103a20efc9ad49bba6ba0f0c1f189ba978713749ae84ef09d613b410981d1032e2f0c1f1844f253e50ec6774bc3878613ac2768cd108e255f494f49bb937613ac27684e919fa2da60cb8b578422074226ec75f08362f0c26e481589de13a45ab845108962d9226ec41b084e36a46d88da12e02200c40b881f106634ac2af83c30a9e13ac27684e908e213746d286bd102a116c25a8d8d0bda19d45b44bc3878611c41cc8b57036239dc734972f2df5205627594fb102a200420d97011b412d5e27784e916ae11345ae49cb93960f0c3af847709de13a46af8e4b04d62f0a6afc3c308ee13bc2748d5b17872f1c2268bc29ab70f0c133825d1ac5272e1e1875f139611dc1f58deb1a7e356c6af947d04ce09747258d639c4a36bc6eb4d5f878611dc1f58d3f28c237aa6adc3c308ee1e1c8c497011c7610ec27784e908a21074725826b179d272e1e189cb08ee38da695c4eb09d206d436384e0939720a469588310ff61e44b5889cb1c9520c61da88311b7e08fc69f4d2b905234ac43fc87f1c9534ae4148e472902272e4e5841d1c75272e3fa88012e0121fe72394810ff61e44742482988ee0f0a3fbd481106235423afc3c310fe356c3af84771ad91d7e43f8d5b078613ac3fb8d71139635dc6bd875f1a560b2c6b2882928b134ae3fb8d711af61d7c4e58d77071a21fc6ad83c309de13ac27694590fca462440894fb08b611746b2850d001a374cb298407285e468c6ba843b19dd1fde69587f10fca1fdc40b83cf10fe356c1e184eb09da11d46bb845b08ba141c00283949a570f3c1da83d32902357c695823f1afd1d7e1ed83dd1afe34ac01f875e939721fc6ad89a788ea0f0a4bcc5ff01f253c243fc87f1ada13b427489790fc61fac40f89a7096d25e643f8d6d1af60f6c4bc8d7e934f05b46b4497990fe35b401e83dd079e34ac3af8d7089f70f6c27d487f878611c46bb96fb102a200420d8d752e0a109c6c1475f8786151c1928d750a7224746b18d8288670f4472784328a3316843a843c3878621fc6ee8d830a321d7c6bd96f7083635d2491c4ed09d205ac1eb91ed106121fe2148518906313bc27696f08a330f0c6ee875f0a3235b47258e432dee107c71d432180ca018c19045199062377428c8e87007e14e420f8e688a3337743af85191c3a20d615d86d28a331d7c01f8518906300fc41845198a7e1462418c75f0a7e0f0c6ee8d831af6146628c970c8eab00cc01e8d2e8a7355a4b8243c38ebe0f0c29c875500725c2c8e287eb10665c3473b87550ebe0f0c01c8539238a1fac419970d0fde1e443f291852396272c15382b31c6237e48d289230636545c6f1475587861d7c4bc8755083620c40878834906325e43aa841b106211cc6d04865934e4ffa41ace691b425c34710888c906325e41e1875f106a399cb88881510625c34734483588361d561e1875f0eaa38fc9398e428eab390c361970d106e20cc41a879110ca21fc8e589cb0eaa1f641538e251bae25ee4918df092f31d7c1e184ef2a3a200c419970d1c8613bca8e880310665c3440b97111cee13bca8e88070f2222342398da8876b13bc27683b492b3025c27784eb2df23a521e1cddd0786392c20d8e71012e37741e18e4b0ebe13bc27584011006205c41997111cfe11cc6d88e951d0d0f0e4bd8ddd0ebe14fc01c89791ce63a3c73889591cc20c941e18d551cfe0f7495449599bba1d7c27684e9079e25643f5881f096a1a0c70e43c389de13ac1928565087635541e183dd2463118c665497ba4620f346ee875f12f6392c1f183ef1cc23a3ca4085330cfe1fc4429928292f748c41e6875f09de13b44bd8deb29320fbc1f88e5d1aa2015c1d787f51002547420d8e6ca93337ac1e684ef09da38dc72383f51a7e015c1d787fb0f2214e4a4c4deb87c60fa4723497b92f60f8c6f5497b8ebe48c433f83cd09de13b4274897b1c6e12d440d91892a3a106c729497b8cfe0f3427684e912f551f61359460a4630e346f5c4ef09d613a4228844b1bd633d28eac46319e1474e35e93fe92f725eca404e8bae3638ea6eecddd084e10ac3af80bd1d1614fc7398d7b123a358e27584e90fca1fac8c488332e36358c26e4e8b817a13ac2748d6d1c865c0440388030f2220cc26e86bd0a825594a3e8dd69bbb109c20e842b0ebe35d471d8e691d165c943f787910d7a02f4ab291b11bb925e627684e912f13a5627584e92df9358e6b186bd2ac93a2e27584e92d465c92739d78b2e011a6629f89590d324752727d1d3290125e61ed897912b138863c888369b0b0f44a40475f8ebe3a542138e4f083a39cc2158d852e024624bc94debaada33c26abc53b07291d7e6ab8e4f0ebe50846c2475f8ebe1e1c8c497052b310f4e27784ed00ae0f4c1d7475f8ebe00c429e82270a7a37ac023896d1a6638826abc75f006214f47458d850092355c3c38deb044d355e8c4841b2e0a39ca3afcd570ebe36149188e4f1d17106c74583d91ce548c63af8d8524621d7cb588d84ab9f13bc890d1212a391d7e3af84291c9d1d7e3af9599883e39ca3afc0411bd613bc275859907fe1d7c4034deb89de13ac274825f083e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b21d7c067275e01a41d68e56847f002c10983cd07ba08fc1d783ad1aa10ebe033808307860eb46a183af003602a405394571a8e34d48d1971b0f36200c2678d36875f019c6a180170786151c041804700da45b4a2b88d31e82510c221908c80db01c40368776875b005c04180470e8a019c04184ef09d613b420f891d0fca4624408845d001a03bc200802900d2394a11fc083008e019c72b8d4b00d21d1400b91f30121084e27684e92ab251620eec4ed09d212dc27584ed1036207c40887eb08b6141c1ca400b87b600fc0ee800b03d30a9ca5d41dd87b614d427684e902be55641ca400b8016020c0238b4b07b6019c27684e901220faca2c87eb103e12d43438e0a80170f6c1e1800b1a9651643f2881112f20eec69b400b87b614d427684e900660e543f5881f096e057c29a8033072a1f9c8bb87eb10661fbc3c887e51022020c05b86ff09d607740f486f309da13a43b49461054e084c22e845b001603bc28594cd29fa577c2bf81a523ba137c1348e308427020c3c98e2d04d2204a033c3a300ce21fc11f83ad04263b1c3fb87f10fca0ebc6a58e5f1cf50ebe4d38213075a1d5411f887f07463b1c3fb87f10fca0e5429a8dad12463542109c23f00ce0f0c10983af1cf611d46d643af875a0f3c6c287f10fca5162109c3ad08660f3c11f94590fca1fc41da8212875b21fc1d6423f90fe08fc1d6c4e50ffe1fcc3fd423f8106107c37c823f079e1fc43f283ad0fea200427784eb2e2a14141ff43ada95239c211fc083083e13bc27584ed07a60ed41e783af075a00240008503072a1f948c484011a8e08fc6e24519a416151ca7685190a59204e041842b1cfd1d7e1b487948df310ac04144e5810610ac20f8e4b2e0a38ea0f1c26909c9019e0f1808309da13a437c88130fe620741da883110fe36646df89230ebe34fc25b94810082019c0af8e4707ea024243fc429010520c640987f303c60f0c23b87fb876a36fc3af94811062391a3afc3d707aa34fc11f8e468df3078cb7d89790df20f0c23b84dd89ba37c237cc083077b10a46cc43bb8f361fec6e941e389de13ac27683cf0776117422d800503c50eee27784ed1026205c3f987eb075a0ebc2818d22842708ec6e641e38016141ca6583ae8107467c27584e903c6020c5b9875f14b202fc5ee41e384260e341e183bb077a4b3c204842f002e152c9db88a7099607dc3029211089220dc23186f903c613b42748cb32e2e29446819391184d20de2a586db0b8656ca1dec3bb01061d7c27784e916ca02fc52643bb84260e341e184ed09d20eec2298409085e2f549db92e4877713bc274844b179d020e1dd83c30106075c1de93e91a510ef61e180830776075c37083430b66185437f86f909d61bcc2748d0f1a261b2c44e887324122f72041c3bd002e112c1dd8213071a0f0c27584e926ba10bc21f843b081226142058cdb093a020cadb8d110a8e12cc76394b116010ef627584e909de33d40cb8b5707770ef41dd83c308ea132c9db8b44877b467c1dd875f078613bc27584ed09d226d423a8cfd19ea0ef45a2854b106e521c09892332ed256fc3268711078221fa41bc3c30a9613ac2748a5908ea13b467e8cdb09de33d4580807909663444317973f214e0f046b78bdd275e097469a44cf902e25e21dec4eb09d2467c277844b19e90eee1e184eb09d211d44dd919f077610ecb9f9769092e126438581f5099e3444580844b0966336a1ddc41d078611d44dd919f234613bc27584e9192633d44cf942f124e32c41de83bb19310ef61e1854712b10eee27484ef078611d44dd919f09d633d4a178cb10822249c4cf91a31926272c1de83bb1c464c3ca8388369397467c229498fa3c21c144c749bba33e261627584ed09d233c42048cfc92b30f0c27784e92b2618fc322883798c233e40a38cfa8ff70f0c27784eb09da13a423a942f234633f4677844f19a113761e18dd30f3613bc27584ed09d211d4a1791a319fa113467742138ebe084c1e184770836109c23887fb2b9e13723fdc4eb09d239a46d096ff1ccd16be39786968a4f467c9f944dd89ba3a1a270cd290a4e00643e244dd9b622564738421384260f343af83c31c8616bc7238547047a36fc3fd8e3b2e02200c3ff88330fe60ed471b85650b2a1a3434584dd1c96138473e47fb9c860f0c41b87fb2f2a392a3fdc7fb002e25ca3fdc23d1b7e159471b83b52e461fea4b9c3c30a8e0f342ca868d0d1616ac4b948379c4a10747258d2b2e4620da2d7c75f0b5e392c72183c309da107471d970112b2201c6cc879108ea38fc4c28d5b2f09263e38193c08b5f390c10983cd0ebe0f0c27584ed09d216cc4dd8817106634ac26f8e25034a06c46cc8475059a38fc22e94fb07c20f540778df11a7e38dcb29898f115e16bcba349bb8ebe1e34b5844e1878613ac27486bd0dc213840da8e24931f1d7c26e8e4a90ff152c36d85c30daa2c7226ed5cf1c75084e109844b131e1d7c4e584dd042621fc27784eb09d22da467a498f88a2084a43fcd9908a213bc274844b16ca06c4721421389de13b4274821319a620562268cc88427272c26e8d990ebe084c72181b11029084e26e83c309de13ac274887f0426336c666898f2e6a065c21d83bf229210ba109c9cb09de13ac109487f939613bc275887f0427084c0e88197089a332a43fc4dd1c6e) (ReplayFast.packedGroup 6 0x3ee47e18c6704d23edc19982411d69059e2148fb907b6120c0b386752cc610a47dc8fc304be52ec7cd82a70663029c41c94bd24a609420b3c4291f72059c2ba92371f8614ec1ed838f0fce45dc4b78f932cc609a412f8fb71f36029c128872f0662565ca88416788523ee41ed8fc3179610a47dc8fbf0a760f6c1c787e722ee25bc7c9841f1f7a29246c8825f1f3608ec0538eb502fe306c2d68e9115d2034c66f85830aaa155c0b781670bbe10d24d8ceb5071a0ccc7db82692cc5269e36d8716930b09742d28f9a8c030fac7dd83f11f720f347e18f9305023f02199cfb906663f0c2d2842b1f36429478e43339f72319c12f8f9b06663ee401989850c0216947e1499f865612324c2c3dd1f7118067dc8d5703fa1fbc78e879112f10cce1998daf0c010cce7cd8fb906663c7412e81de86673e6c7dc83330b26138401e8fc2866701dc006842b066518062a38fc31f72150c019823d1f260f746ab81fd0fca1fbc78e87f122d21e4405389c3045258441538751001a21347dd860120324762192c3df0066355c985832492f33ee4a7f94bb04be25e47cd497b842254d24bccafd199e12324bbc4b725290f4e31d83d28ef70fc43bd489b846a4202138c189048e09c2276d35709d9222e71a92368df7023c2c9874924521bbe91b8dca8bc31c7444d888b0dde1a2444e86fb0bc1226e38e887111365d124b9d20906a6256690d93fc924707b4bd148d7802e4b4c2b292da912f010c3c98cf32a7a225a2d2c5a5253a4f5c01080af017a171c35783610e565d042d2821d06f607bc37386490a9618ecb17821b28c5231e837825d1f1122f610a93548a1719fc01d82c3109252843c6850b10fa51da442ca8d017e29d2441c41b089121fe383871111791fde5cf8c5d0b7a316a199c7f71d6a3f0c7cd825f0665214623c860d2225213e03594ea909b12dc746483390660f741ed8f129067447c1f08efe906335cc7c183d71d5520a675682691d3d208e2a08849045200c48b28ebe9043018c224481fa9c2101c9d780630eed1fde3fb83dd07ae3f5211fca0f047e282a40ec16b244d206e01d881a8e031c0484d8a5d09ae298a40dc8490f1e1db43c38811058652248d084d9234d2056a7080410842204ea9e88830f49200621f97728ff70ae47e44333806214f4113878f0e9a598c7dc833321711fde75c83cf1d751fd620789b08fe73f2c5cf478192ae553a3bfc899217d1df62568ba68ef70fbc1214755abf63a2446447439e723fec37fc0a727851be65178b4109462cf2379cf0f26951b767fa8fa48d931b2416483612c6d1b2630382c906c20a7c37984b705f21b24121860705920d8436e82a30206374c22591c129c51b7616483610dba0dd469c46f38a9e181c10f9211233e4e02364c54f0dba1b5c1f7863b118d191e9158dd28c6b04b49f945dba4ce5d6403ecc692961002e005807c8aff002cb074521801614822b6c00b2b990c7e005831e8a9b002c8ef45398016235a283c00b0ef51416005918c8a07002c36444fb8016511a277c00b0f0113b6005877c83d7002c0f544eb80161d0a274c00b0efd1396005888489bb002c42844cf8016213a25cc00b109912de36e86d70e2d12d631a8647242110ce393854c880f01949d743ff8b86159457243d398aa4da21e1d37723310ef687082b320f50eeea5d8d9a876b4b44a3f43af924e56da11fc4b113b1084e2b683c48107151c460852c80cf15944bb9736807b097c633400b807a020c033800b047e0f0c27684e90a860ebc6a88d3b02da003433a8d33104612e201ec00b007a05ac041816d1a7500f6005823f007a13b427483db2ab213ea041c083083e09040418067001608fc01e806d02be084c1ed8e6d0a7210ac747406780ce0ed41d78d43047e0f6c1208e5c876b019c005823f042605b470543af801608fc1ee816b042508fe0338083047e10a471b423f90fe08fc69f800b0482381c72389c70f0e4624272423f90fe002c04183c3005e08fc7238565076a381c15c842b0bb6005c7258dd72cf61e1c1d7918912e63a2a1dac00d07850eb610a939a847f21fc00583e12e1238fc1d783ad047d0ebe005816b09da13a43c78821096d0eb6192949f1bae0a9c15f82b112f63892192c25f28c108fe37c8e4a8017020c00583bd00160f0c41484751c7e1394401881712f213720eec1cd04e6463a005c3c3001611d40ee845103ba019c6ce97190016112c8ea41dd83ba34bc1ee832509d613b42748cd3047e336a192c1dd1a5e0f7427784ed102a077469783dd001613bc275844d246108fe231800a83bb07741208dac83bb0f6c04180671b3a01b40af82128017019c04184eb09da13a40058da51b3a08fc036815f064a36b41ed81dd096e0014bae881a864b019c6ce83eb0aca0c941f68da1290e00fc29c94ed1b6108fe0058da50eaa34bc1ee81dd02e6364a036c3eb00d21082006c54700d9002e1e1800b0a8e08fc1d6817307ba019c27684e928b21f943f591891022207c25a8675001a395c036c56529e90036033808309de13ac276845d08b6003428684071c16383c036916c801708fc1d68173001638621d6c00b00ce0ed41d78e5d1cf60fac1d643af876a002c11f815f07ea0eba1dac00b047e057c0338d511a860fa41d7c03f00ce020c1d78d511a8601b48b68d470a7210ac6aa406d8036)) (q (ReplayFast.packedGroup 6 0x48821fdc3d521e9052e41794348203157c15c929281db1c44304844880bb08541bd870300ba05fc61e8923117a074c07682cf15da50dc19f86ff129e03b43cf8f4300ba30f410a892322fa074c16b864b06f61c0c45e82cf15da50dc19f9565054e052c0bf87a5048205f4229843104e6022c44880b31276024c79c8101033f4f9413493ea8203057c1ed868706321f243e691890f1a271c2af810108e2262c7f095191fd104061348fda81db017449182150f3e30f48be817f0f4a3d0c1bd8707129e09cc4ba8afd252a51fc045899680bb1e7c229821506f61c1c3828f43129e09cc3e089ad136a060402187b1081a208402e843f2466127491180ed0202257c384890323d2067c23a82d1228628bc1fd877c887f1e7c22987c1042a26d40c0837b0e0e103441087050f623d0c4a78273127604c4091928912ea26144438df304b10176a96805c881b08544da81810f3e114c21f804304e610340428f9e936b1e7c2298273025e3d5c206814d02a207ec3cf8453042a0dec38384490792147428887c11e86253c139923f2aca05440a78131168a44744ba47c18f3e114c10a837b0e0e1c0c7a1894f04e610a4215841f136226d40fa81fb029a05440ba957f09a2265c3e0814b1a92520c8d9906d2c5126d610a89b103021d1441089b51b4600a2410c069104126d606392049363004c72849adab16052a3bec77d145d265e7cf897f88a610342244883a6f2220a0a5c97f042a0dec3828f43029648cc0a891f9093a05f4120823b2e8e04044c2947508ea450c168969c829725fc10a837b0e061c143cf8f43129e290449d87b1029604c4afa8c3d12460904a80979715da192ca1b9683067e1d0c37f89790d0e4f924bccced19ca2d84a358ce8829708541bd870504e61e7c7a1915b0f6200844a78997130a052c4bc4997927629045a48c592c1651ac3df915892ff25fc10a837b0e061e7c4a78273176a26b4afa807729364d4c4cb49ad842a1e7c7a1897f134f24ec098974a932f265c4d689f5134e2d741ab8ce6935b33ac1ab8b5e934f08344c9499796560d5c60e49938ba2034c8ab930504ed261610a837b0e0609cc0be8181293622e43d680ab067d25fe10a837b0e06253c1398caf029625e40be818101160214a4d88b9067a0cfc05589fc92f308541bd87070e061e7c0fa81fb067e02cc482414b92f208541bd87030e0a4b84976897f03ea052c19e94df1b9d25fe10a837b0e0609cc0be8181293651fc45c833f0a364a2a4bcc21506f61c0c3828273246605448fc849d0476526cba3932091930b5461e48a388d65e0a446c6872b3521e60b68c40905f1fbc3a788a29037384c833466f8b8a005c36d86e1083a18cc908844907ff07c41bd40838cde0ffc4a7872b002e164c2c58ae308ca170c041466f87fe49640f8894f0e56005c2c9858b08ca19bc2cf95068cdf19bc2d1808287ff49640f8879f002e0ffc00c905e87ff005caec83ff24a11f1e36a89a6816302c48f947b190aa08ec9764767829e5362360c215117a30f49d1462985f22b32312c58925591816395836125f1169e302846f0a5a169c4ab41c99d3a14ac7ae41c3838607240ff460182a24cda2fdcbfb2b3e2d0a2fbd21f116917c639389d28bdf2bfc2508b0c8b0753a478c825d1f450cc616187fb0661084e22182128aab1c5c19788c88a7700ec13482bf2915142e163952889ef4edc36d88c1106d0e9e0f89258871f0aec86c4333811e48a2179cfa104be3fa20f2ce1718ea219a0d5cdff0601069e0ca851682c71d5c3b681b126d504a65898aab257a2b7208cc36d2af21ae49c392fa822f083443c40f39c8a38ca02ec1290c510166214805d02ce00ec02c83f10482109c7b489e31eca3d8c40d833108363d8407987872b0a08a479c8f07054e0ac47a786c90c0e13d4195957703ca538a079c4bf066501760b380590482109c238833105860174079878d10fa10a47b286c31b2a1892079c2c300764f6202ec42708523da202cc16700ba11c419882c30a8202dc11d8241084e045c135888d0f0e1e3c3c6878922d21db443e917701e626b40d881ab2c96385480996c50ab651dc4cb86250afa058c2f885ef0d8217742a684e500b21f1c1798232822f0b0c01a90e321be476c28581b10f1e0f543b690cb0232057c211405d82ce00d405b823b0482045c20d838f132606c40d381ab2c9614f4135838301ee385480990d10ab656142cc80970f0e0a3439988470bbe177402c805d0bf617dc2a6438f883608ec120838f08460e9c26fc53d04d612521d3d0cf21a64044863853d04d6561424383d526910e3e05b84e304d623d208bc167084e436c07b823b202a0904871803521be106c0d890d5097e13dc3b3882f10a6045c26f84af096225ba199d18912fe0e9c2428487086255147af433182ce0ccc21483308667438401d842721ce14f4ac2878f0eae0ccc86b841f1ed606c4a3780b320a90cce21390e70a7a10a47b5833103621252198cf6b2f1e09ac2d290e6864b1ec4272416782ce3c741988fb9064a319a198c1671e3a3efc2138fc307b2106c7de432584d626147e1416782ce10ac19283f504761802192c4291f72059c1e6842b1f8651643f787911d6a26c47e0832528c2527c4bc8f9b04d20a9c05396111f6e090c4e1833107ee524c39788ba82cf10ac0b38fc10852) (q (ReplayFast.packedGroup 6 0x249cab6866d2a0d290652089bb152a085447a8bed0e3e05448e091f9021e04c40478ba900ba0d541b684c319462f7a520c9bb152a2726107919c9377467c4dd49c38cca190c397869293772f9425884af17d62f244dac6650e5e57124d6d19f17c926ae25184a517d6239c54a448d891a0aeca64499f988628ba4cbcb0f27ee2a5a4c5d27d0d2d14e64f489ed13b2278476489da89db062c29c40b1831613b2043c18102fa021c0584985914a4d9c13b497983da07d4ab9922e92eb0b246fe45db825a176a130c26104da254a4b8c45308520fda4afc5590ab640ca4a3d3a925d910062008304923b22fcbc38238920310ec21748d78a463b342d548d39f02533c7be48c184d259ba0acc159292922de0a694a28a6714cc9ef48838cc6500a2f8c63b0be102ae055825091031b2487b485f83da410a0ccc1f703310cd60fb83348e1f011c3874731a72e14b2306c60d0e6121262e19140851729a438b426384c60a2a417c7112d2d20a61c794c4902f582cb1f48138b1a4512401c2a7223906660f68198866b07b419a47ff843a4a223fec99f15f91fae4b582f90aa91f664bc8a488f935a849ea88f48f872304b8e407b871e01ea124c249277207844d5883c8f8302fc96187bda56a4d42384c6ad157d19fe1ab820709b616f4a8286f7247118d631d97a08c4305ac0b3461791e63c1c0b485828b0320a413582671de514fe15b81008a6b059c15f90b483f30ae415b81f8897f3d0c5174121818e272410781c102424142190c0410dfe354c190843e852f5b04ab2829688c31d84950445d8ba21d6c3b1920310ee09e42f4822d116d100693c866b1bbd0ee63858dc106060b1c4a3406795322f342598bee800b0f94033400387660ee4a2f847707720ecc218945f083600c423980371d5e3a947548ea70be6001400184bf08c245c420043b98772117422594e288bb0ecc09183b99202005c22e83b300564de429a83b902ee05d429f977f1c721a542c0806908760fb473285b10b1e235a2c0c53f1c7200ac48083b30a6a005c9bc83b90c12112229fc02b12020ecc29a83b908ba105e00b853e8773005c9bc813b2d16024401483eb07ea1a54ae3858d089211d431784172e7e0ee442f4535848214d400b845d07661a5429fc4770c1210ba29ac02b12020ecc6e1813a890f00fc01b8f7a88bb0ecc22e844b0246538a173c72705ce1c5a22ec02b08b9101e0ba840688bb005c9bc841d0896117422482412c9a16ba22ec0170e221c1c2eb85d9261e090434843e7a10e58f21d9d13f04820ecc01d8037268a44fc00280030cea48dc34a8f2b08e214dc7938f29084e106c7968f25097e5bbc40187ff102e45dc22e9283090a3c8c0349092876700ec01b9345227e000433a83cd07ce0fcc79186951e56156429b858110a61fc41d9848708e23c9a297c0171106114a25ec55926c509c690187d304e10ef61c783bc88b733cc00b93c30082272440a44059dca09a44848ed908b610a4202445b999e3b441588d5302cd10163698eda86fb199c93d421f8c5e48443a841c98036004440941a1823a169479c411d83925c8401ccf0703920474213916f04ba413c01c978f1a5211d420e8597209a412c0ed87fd29b900e6783811d084e45bc0e4825d209e150c01c97250fca46241be852f043e165c29185a32096025ca6e8405209a12f4aa7848507b619fc0d0421fae4a1f9c8bb87eb10fa097405e902d07b619fc29a85c7206e25bc36c86df043e4b7c7f94403802e349a1bec41d2096025cb9287eb10fa1f94408918906fa4134a6e84bf105a17cc2cb845b206e1ef4243821f0db21b7c8bc83e920910df620e904b2312185c2cb8523080a100c1be84bd086217d4aa7853f206d185e2a287bd0d7a1b6436f87d9116a572481b437d8a8a107482591890a860df42028403108e12f421885530c2e19d42ca83e9047a41242698ff28c2f150c30b862105661af481b93012a9614fe163850b0352563c03988d283435c4c26a81a08a6b17b48e99300823b3c1c21381671e0e07248b7854329221fbc3c8811d10925e3a08ec16704ba413c0d893b70a9634a4370859f0c6a40dc07a82b1023a220429a83cd09c214ba0e4cf071e7e109c3848f65017a10747b080a10b3a120c3e087e50fd621f48c4840503925df425e821f01fe3d8c308954b04b63d6c163850b054606a4338832f06ee54520e4cf4f00f63d747b5853f2896365412081c88f8324747ae47098a9610747b084271eca4edc7ae825b0a8600fc7ad86e12bba47143f291892efa3d8c23a816728da3d3c31ac2c921ee594c3a89596893f4f1cadc43c19e8200a49bc83c1093e1122234c0cd2d3110f68cd929a87f75a9c12d82671e9107563cf81d507e2114a0eac3f103aa10a420d842704821c220eac427083611341fd8821008a024421481d5086210f4139894f042a3d0c1bd8d190f6110f68808f6f224243e21fdc42704e60e7c9089407087a11a42f6844d0852175c22087070e221f0423b847325562c1424b83fb21fe18d46a443fb88e611dc1fd86350f610fee88190f507f61f0c87e47c18e0e1c44213855f03ae090411d80590d2e1c243d891011ede56b480d90f9007609ac2ad89708f63427449c857b16cd1c268828f7121f60f6487f45098a7a1422304c085016110fe93680a7038227f4682440d9bfe) (ReplayFast.packedGroup 6 0x9fe3108bb0829b27bc0a6827f068e1c44a169624868f053413f83470f8a1aac3a8434784fe053400b8b1b1c82017213fc241029a08f413f873d0f361624914812d002e151c02e82cd0cae0db213fc13108790536447847704fe08f40a6427f911e0064096926d016623da0a6c88f0b260904199858b0032151c0a688550f36005c6da812d079a057c098919f0c9a0db48f3827f17a61b7482b94331d9d09fe1b6975707ce23d41a392be829b18cc4478593042a496439585012316090442a879b23f611d40c0814d0b1600641e6801702be151c433867311ae12dc908963104fe1aec4a590010552403a4a5d66328b25a3c3f282a92312401c7f890052efa400a35dc6bb28662ec4b3182a91daa097c76146bb94ea14f435d82a91da640ec12f894a8d7714f45d89677129509fe0af82ad0d7652ec53a827f2dd929d688b90911186444235dd4bb0d7526861658d60911f0fd40bf48898d6e0cf23ddc86d22d51ee65358a7b14ea5d3c4eb4689961a2ab44f6974f15e90b1653d8ad9161a2a9c4d08a9282df4f143dd87210d1222243dc82c52ba605bc44747bb97c22efc3dd8bb2911f1c84258868927ba2ebc281888e97bf0c3c6034bd7a73a157a5dec5cf17792f5606a8bd18b9e47dc9714bcf88ea0b3a5e1c5d1177b1c842f44bb180323b945d88ba988363b845d48ede880b10147a24bb197623a7413594191db52ec676d8019080a319a5d4c429084e3a741ec8ee48457475c11546a58d4a22925cac3f90cb12dce71c86932efe0b9c93a46418b1e19024b1d47902f1092e124824a8ebf1ab43af48ab81ba3c7c85045ef915617bc37e896296df24dc19f47b18f620fec5e94b6980d25cf25b2c355296d2d86885952f1d2d0f962a483e529dd2d5e0a8929896974c741b6498ba8fe48a46e74885a4224942318c2152d3505660fb81588bab4e5468845198e5e262a270c72f0e250b8e7f790e6803310ac2ea801906ce138400c851907ea175416686e10896164c7f584e70a8e55941f4919f079a0a9c2d98575110a0474171863102e605b4a5d8eb8910b139c33888f52216551c9cf892717a644acbc481731696568a2eac4e10032162c00b83e907ea164c8cf85472c121924b2388851fd65594a09847502721fd4a0f9547023a3d1c2ea8e9a910b138400c85b30a8e467c3248feb2aca0fd422581d70b2615d4442867111ea551c88581af24ee4e7c49381732b462f4c5a5d4e5151922162ba811d05c618c40b98e9a8c6348f431880bf110a29fc53d8a7d1c56249c53c42e39b2e0b8c4f58631a9a227b44f3867f13ad0b8e1718a7d1622092458442e385c629ec5868aef2216187a171cde5123229e449382e28a330e64270c01916ae1384b6094ed0c621462270c4e104e500665a584e116962d5c00c843c96af417c370801984e600625a5c5931a4a020c6f94b49823a23cc2c183a907ba575259ec1d9234a563c9464b1d9c4e37fc7664b13883e112257fd72d0abd2bb6338824989b60922574d32910d9184e330861295cb12c4673416582ca03aa137c0bf04dd1ad644c8efa8d631ac435a951a95870624350854c938f09ac7a6485da9c64ebcb4588ae8cd712b45b7459d990a2b0c2528c8687e702444108452866b02ccb08882084272174120913d066a0f5489690e70846057c5728f8f2276084c4b687fb138e06c4602421390ba090489e833507aa44b421183f3080e084c2ce805c842701a423982128b3b0fcc42e8241227a0cd411d83d5225a101cb99842302ee40d42ad940921ce106c899838102be005c0348ae51f1e2b8c02288b91cca41cca42859d0f0e1e3442387cd0bda50044e7812a866b2b947c7803710ba090489e804507e6439ca04823b206a3ed4b2c910904ba0a9c3fd838f20e603fc19582a3066a02ac14e866b11724a5c0484ae5885221724c4c2b902da530a42ec241227a448c1ed803f03060e543f39177047640d4a4b90e68c034ac430043f3811e0fcc120913c87e70fcc891803f0306439c1e68dd10ab608ec81a43f3a1ce0f3421183f3281244b489e8ae32506214c42e87f10f22271c4b6823b206a21844c44ae38a7a5a4a55fccd9192d0a7e934829e94d30a9c9794a4184e657fa506c11d2379070e0e1805e9377090c4d6c56529d91bee2b194ec8ce31bec54a867117ae12944d649ab86c25c1a424d6bd01060f4a37dd19f17ca19c45eb88491356128c5f5872f042a1bea426c6b9270d21265f2867117ae12845e4467193762a54338884d025a23d4adf8473024604c423b923323460a845d487050a022f9442483bc909b26ec54a81512381212633889bb152a005c26b8bdf073e0ebcadc4671935a26ec54a89c911ea2afc4dd8a95148229a45ef8671246611544248483021e21342e286eb068659943b888252b860d845de484d93762a540a88671093a290427c8017141a005c28d85c30e562732424c9bb152a054424e83a324662afcadf8a41002e191423a8849109a1f1c57186ab0f292b8e520864513762a5427c8017141b53cc7828452909b498cb5648498c765d6c3248645141a083400b884d0b9248445ca8bd101a610e2338ca41002e1c1438587110ce219943368849258e2ec45f5966b269a1b8c5d488810616494c5de827d20f529a64dd8a95002e29a255fc9bb152a290400b89c911ea135c5ef8a69ab72)))) (q (q (ReplayFast.packedGroup 6 0x114c00192ef0342160488481730a82530a01ec79f001a164c16b8afd04823d0c39786930e5200f4214842704fe0e84977403d95662adc55d40398a1630f4a5f402981aa24649658bd0801b467c0148039073a006400b814d048200f400685470aea056422983cd07de162c0aa829506ea0ddc6b593970e62235c0a9929b12160a9c166836702de52ec906873904be3bfa0b7ca7f2a1205bc26d82c515dd0a560aa815908a60fbc1e680290032090411e8fd102a61b747679057248a3fea0aac02900720e7401e800d02aa56f4152929b052a2f3c4de429582b200f400b8039001a114cade8867124e4a6c15383ef079a00a41ce8019029a09042ba82cd06ce3f4414a8b49083e242c1798a7916ce12c4a5d8a3f241a2ec2179d15d05e605b40b7429597a659c43bf81732b46235425b416f8a7212dc58484c1154d056601c8017007a00342a3815902de11d44de849b193105be01e814d08964fca0acc44b029a00f49f9803d0a8e16542b18039087a466c014839d001a4fbca8185f706ee0b3a014c03d001a05340b7879f0052112c9f989bd08e211d401e85470052112c2ca87c5002e05bc02b92110f3e09040068e2903f62c4c4bf804d125100a60b7879f08a6056412285750a8e053401e823d0482006401c805725360fbc00b886700524f4435b833d134225ec05b83cd054e0e7414a8347176245748358166868f0e8453c83472c790a565e993e72ce21dfc0b9834682b30e742a3803d007205bc02b80192536005c43386b7067a268411e800d04820fbc01492e9083e212c19f8b1d2d0d00a635b833d052a268400b804d085e4f446d38413016600a40ac833e867b009c19e82cf016607b40fa81952ae62d1202bc5230c06015a0b7c039007a151c1bb835d087a1934225939680af181ca564039803200f400683ff007249640f7934d093900e601e800d00320ffc92984852d725dbc35e839d002e053412085470c2a15d41a188811c820da41e683ef08964f6c7e8859702aa249c01c8671278a55845d88057021e11d4a7e8497239a193c0b780e1140a27fa02bc1671af200ec96c4039873a0534120803d0aea00e44e0853f188900e600c814d048200f4006823d00722ec4489972d00ae059c98d87470e9e1fc43f791d90fc6403a29fc9df01a614fc392811708ba05ccaaf91608a7f267c5ef84c194f635f456c43ffad721cacbb7839d0032005c01e814d0a8e4fcc5518099143e551c9ed82b50b16192435588d70b52494c21785b1016e368cb9692e90b4e06141ff8b610afe4c240a1859c87ff287c04c8aa314fe442c6be856d0b3a052456a439d8032005c2a384c1073a0ffc2c590690f2a005c260839d0e560ffc2a3844b272e0f3401e823d2b1e0064120800d11020d841808fd1163a107ca2f81531e0e0ea4479943112d113061f783fe873b151c01e823d002e13041ce83fe89832684a1c89bf09370b34a5e43ff8a8e00f411e8017001a05343e2943911021e7cb13439d8a8e00f411e8019002e09042c5839d287226fc44d94bd06ba0ffc20f946903550ffe00b943905fe4eb4ac7804d07fe41721cec58b0a8e00f411e958f002e181c4408d610522219c17a839d0026006c1ffc4131b16369a1cec017047a09441ce927b20ba00a438283ff28e50e762c58547007a08f4ac78019002e09041ce841f163a369ca73830487833fec8cc43a1a87e2afa1a3c7b90d12442c1ab8671068e568a13fc1d729f1087e356938682a7467c01e814d2a8d00f6321919f0b12005c346868b1d6e16ac01e8593043a13041208019029a054c8de821f1b865cb4443421f8f2614020a9c475093607bc1bd8793168900f610e84c10482006413f8db302a611c401e4219834a0db201ec17302da3ac401e8eb882a7164c11e80170a8e1a3434585891d6e195c10f8e3502a60904260801904fe16ac31d814d04320dec1b6942925d24a9c30b847b274e0e841e091bc843307bc10c83750422126c55f853f176a2adc1a4465781820864229450191e605cc783421d8b121a2c346821d22a63ada260c0170a0213e42c485930d1605342a3861508a61cf42608b1113d22aa454a824914fa370c1af834315b6091c6968b030d624c52260c5930a0213e422985470d16162400b873d0d1a05342ba865713da276c2e884c110ee21049dc89d70d7608041bd835f13b21d6695e89e08d7715d40a689db0ba2130443b88410a8e1a2c2c480170e7a27b4a1189e50d62087a32bc501041a164c27c84530a8e1a2c2c480170e7a1a340a685750cae2a6454185d1237a554c75b89272ec9195e2a3868b0b12005c39e82410b260064346814d0aea1aec32b8343155a370c33f8a6a8d77151c3458589002e1cf4120859300321a340a686150aea195c556867f0d7629ac54f835f1b851cf692a87588d77505c350886f10d626ca32bc20d0e4a13e42e8811701a6554c260845d10da458490180b7017e48741228247110e195c5688a7109420f749538ad507520e8423892068caf23341b092cf14f114062c9868d029a195c1a1919f1612279c2298aa715261aec56c88cd06c229ec2808b0c8d770ce495e8d7d16022c3498b8a7a8caf1e7c6e1814d14f62c2434589e70a0250b45864501954e4bf454941178ba2034c08b4349869256ea25bd52f068e27a453e8b1104962b6a1a3cb592aa5) (q (ReplayFast.packedGroup 6 0x53fc774842d057611dc77a442da9fe3ba447882231de600dc2168e9e8d1f529476745ada1ce0acc83f42ef938e0bba212c20f23024b5c61188c508b50f4e6768ae515d50ec6927932a84971cbc35141438762467c6718425129e2b9c0a196b701060f4cab7414382860ec42128a471f3a253c5738bc90496467caa48b5f18b60d4408a8aff1edd10965e483b10496467c0a1954916be33ac1ab842500ba291c62d8ae71f3a2d94b968f6e884b0ec4212805d15cd10968cf8ce3084a55d2234d6010a3d0ec60a18a471f3a19c48cf8ce3049633740a18b5f076208542348ceb0a3e32ac8a58c1888d3092c66e814316be0d0c8cf8ce319ae47f441e820728450ec68cf8ce315ce12c467483b1084b270cac043b187622054125814316be467c573954918b61e4c08a8ebd02e6059a1d8c3b115ce291c1258143233e55247ce8f6502e63aa21d8c077148e0d0c0a18b5f233e338c1258cdd17923064a0a80d30eea457c072414382865dbc6754143802e2f241088143025a46040be4143a33e2b9c0a18c5b2db655d20a1cae7233e338c2588ce90e5e050c4668caa8287467c6718ae70496337426a8353096233a434f8211031e050c1d8931318310ec626a869f0e3e1f4c44a86cd0c2a3a620a1c24b19ba063c18d836f054e467c671820b191e4e940a1830904fa1f6c0f5846920f5092e8cf8453076233ac5238ce3132a1a3c9678b5f049632aa1d8c72b0d5a4b1c21281f71b56291c00b8453076257842048ae7242254ac224846316d248a2212d19708c616b41b08709234a4b045238dab1f3a316c21285f1102d1096370842500f516b63848c5b1b562d7c39586ad10861b9c6749259129e07b45739197022a0c3c23a816687632f246718b5f04063e741d8824920ca33ac3ae87090d5a47f462d84b106a2045467481b7108606241b08caa8763034c60c4289801a090a0e3c26904ce3dfa0e0c67f287906ee1d8896882af1bc42d68f4b270904ce1ec8eec800f001c859402f90fa54ea003c02f21de001c459855e805f109c88280070abe07547788169005e0ae4b3d842921fe1e3c7b888c102c5001e00381330376109c63390ee800f10ac0ab80071de200c4882853d20b6089c3c6887d21fe319c8778477220e34c415d948c82af07040ab842b2209055e0ea90ef02ae0f343a241c183aa43bc2a18f7103765e143c787ed0381055eb318157297507062a194911ee1055e0ab905a837704cc2d283fa82673dc40879105033e04cc20d942121dd04ceb58878b10c61e3c3ab8787231214f401b90fb07b2025c2cc952528f654748e485c12dde08140c585cf0376502c8b5400786423bc401884290b4a49b421f90ef220a071c0e0804f1222001c80e895b2cc614f48598157045204cc3c3908922d21ecc144831b28d104ce4608321014e011c4fe926d038e070409941579182029c1538913008e42cc15482bb2112441c4fe879b02ae49b43bb976f251601ac1be94bc9227157c15c90b2887f011c21f490b802e01048ca8b6e91af3d640804363826e0b5c169836312e922d67839546911f3d5413590a2903f0854775480b86561d523f1cf0717891f868a783d512d11ee688f909128ce3f6a2c7c58f05ad1e561d483db229d1e061d4914f0cd203ca3a2c745103d1dfe00b8d8925ce559a3a2c12d0e8a4f0a2a7c54f11011cfe0cb87e1271207bc988473d8ab2156c811473181fe1faa36ec51d046e54a235dd4ff0446353c01b8f7c8d6f52ec830468d93aa4a12345ce9d04ba3b12336ca2d1baa19c232bca31145613545144521992a1482080c101056e0afc0b345af802e14b22a0c21505ab0b54273866d05ab1504bb18453083616bc23b80170d2a152423982d5290e1a2c84b45afaec6106c2148453002e05f40bf80df008a195c91f821d0b5d1a2600b8021003a59fa2a0c54101fe012cbb1847708e61a5471c94870d1214bc345c56513151a262a0866d88ee5e822a0cc3d0a82195e3fc817e8a834d5432193a286630cc40b341418a822b8a09fc13f02821cfa325c18903d518deb3991f48c5753141ee8ee68bef004407e45ab9bb6524a2d4c6332601169e49880b48b1f0b4cac38e891b0d15862c48694895329cc2f78a791272136c26c84a919f914fe2e785d1184913dea8494110c55130608e9546893358d424b91a3093219b40fa88be896f1cb4333800d28550a2e00d8021051512d62a48594893711dc34a443d98de2b021ffc5630ac23574b6043158d0605cc18a43c7812a4d948bf43a1a586202c950439d847a0c0219ec3eb29c201a49d7806d067a11341e3839d09061924b60439d889a0f1c28d83c5131e4f2a19ec3eb067a192431b864b27e601a49d7806d002e08ec120839d0b4a114c23d8e810922118c29688d923320ddcb238ac51e8d0e761f593f329c201a49d7806d08f610bc23189870a364a8a1a3cf390d0e067a19ec3eb16410bce2b78d5c858b43241208edc852b09ac13fcd7905720aa47d9416f802e12d427b866e82b30b5c169835d28e9055600b80110036007404292572b21054e3938b72807b1c5c2b484d0800700f40068003090505362058448807b163c397837b03da003400182730e525dfc71c86930e2611e442888b50cc2103c3c0400384820034397837b03de1e7c7a18675047a164c470803d28ba19844018429084e) (ReplayFast.packedGroup 6 0xc3c26e835f13f236dc2558a591946294226eca1b14764a74b3a42539456298c1a98a5f0b7a0ba426e929514c209d42d490e30af62914273808f08ee094a2d4ca2b14c60d4c52f85bd05d21374a5e8a6104ea0c2c10a8a35029e464450d92bd14760d7c2d4857b148a172604788548b53453c15c95731fd91376a5e8a6114c628ac30a85750a8e17846b0830f0616279c4608a3485d3297c0068a6305d228ec95e8a1a85d348dc17442759be6152cb5f95dd14be0ba43a88a3b2b2e09d2181ca5f1456298c1a983031be6152c2d496bf2bba55947a1872f117645d45e089e7146a24ac51d43039456298c1a980070b7a42d43438a611e86279c18495971469055e059815685d328ac30a863b14c61374380862f0b9207d40ca832d06060ba44b94707a6e211ea26ec66709b918be31d8a63068618543808a1b0c5e296434f89b30c7f227443988ac8c5f18fc31786e70e0e134444191f08e031cbc38b44dd84ea28ec1b08a6306be0d741a1861514360ba426e889d10e622b452f44dda7fa297a174c1190e0109d613a863b14c509d650d8247146a0dc41a186150d42297c38e89b30ba2225443584dd24061f4c13a82e92b612c1639783ce95ff0aa4acd48a3a766228a577c54107ed05362d786e7029913a61b980d309d1072e0e59566802f16cc1af821106d60d0c27193a715de497c42e94e103a24d7485082512af23c1c1bb823b001a0bfc8a78aff0c7e50a42298017049e1a5a57fc9c1188a277c2de908b19220ce42bd8cc695df16cc1af824107320f3421783eb04ae25a4783914f075215643a941f983f20afc15c90b083f33f5c0fc8166868b2a9c580834515b109ce5d3920f1709005e00b827283b7005c0ed4425802e109239fc0170e7d22ae00b88aa88cf005c2334963802e258a28cc0170a31138600b84e095cf005ca3c4885802e2212318c0170c61054e00b81528d63005c3584087802e021a300c0170c01103600b840c8243005c09042e7802e0b9a304c0170c1126c600b89b095cb005ca9b48c9802e232214bc017052d222e00b888a8e27005c38941ab802e06aa0f2c01703c91fd600b87f4875f005c1d74837802e20da571c0172ab510ce00b84329123005c4484ad1802e4742433c01710cd2b1e00b91788dd3005c3744ab7802e4dd249bc017126d2ace00b900a921f005c4874a95802e4dea53ac017193129ce00b8b14948f005c93049ef802e5dd24eac0172649273600b89cc914f005c45349d1802e27424e3c0172e6126fe00b96029027005c4094995802e36224c7c0172871262e00b96d29313005c9bc4987802e56da4c1c0171c4525d600b957e92df005ca83495b802e36d24abc0172b19255600b89828bd7005c2f5494b802e36ea494c0171f3d23c600b8dec91bf005c4ab48c1802e367a449c01712a921e600b8b049087005c46f482d802e4c3a40bc01722911f2e00b92fe882b005c20a47c7802e4bda3e1c01724fd1eb600b92408eef005c91f4775802e4892373c01724211b6e00b88928d47005c8f9464b802e479231cc0172711176600b87ac8b0b005c8ad452d802e41721c8c0171ead08ae12f822b0721111e82294b2885b0a9c08a879302cd0f6e1af914711990f3e006869687970dbc32543c588ee01621dacac7079e0f6c7ee42738bae17649c6424f802e49f4b26814c842f0f1410b845283b7152c9df92110f8d013e0d0847503aa001c02783cd1a7a0f6c6ac840705525ccc0ed404f854e010c0ea842d0a96013c85790a9201a51643f287e7276e1fc4408917710c225bc855867500d237cc85886db0c72093c83a86071ba635bc76b424f84e651544168485215a0f2c22387c2809f152c02181d50d0e0aa4027803f049e19a47ff424f808609cc3cd86071ba603fcac794590fce45dc926855317b20ed42968069033a093a027c54b0a6e09cc875901721064c343cd86071ba6214c16c91690b0a5d54874804f126e5a0c9db8836885b0754878901f007e19a485a41a18476010c00381d5034210b41e68d3d07b635642038069202e1a1cb9980910b4a10ac3cd815f17421aec3e59082885b543429b8687236e405c986965910a600048b4975505b20b6c0edc79b210506868db90f081ef04cc07b855f000e075429b803b0342076c85486871311076e00383db047652ec15381010b4a2cf20d0d0f11f2a42d207bc55f0266075400381db01ee068429b8878834342d42af813303aa42a40038d5928b21fbc3c8803b10ea10ac0d0822683b743ac7ca90ae826704cc21681db0d4616020edc42d102e001c3bb878f0fda076c74f442d91821dd42148ee9102e001c29b803f11e20e543f787910dce0a9c216972c8eeb23c437382a7108610ac7798775102e001c460812d1db25dbc3f98687028616f467648c188523ba446086e6922716f40a148f1902e10a4b144843879a10a477494bb108623060fc8ed890870f342148ee928b21fbc3c8803f0856205c003853704e6011c1138ecf014e46548c783f6906b0f6cb3147758eea10a46338ee88eeb3b642158ecf1b8649b43ba4817902e04ce0998ee8902f003477a88351db11ece4bd94688eef14dca3097851d3d1dd62af82b90dcf1b4c2148ee8826710a4213841b1d3e3bcc0998eee8d1f1a1c941442d9db205fc92b842d0d1e10ac351c5a51d351a3e3478580885b))) (q (ReplayFast.packedGroup 6 0x4edc1ba8daf0476040c225842b2b121834083810d029a03dc800903b211e00dc12e88ca81ef076c8879023006e03da0edc1db0bfe230c8149027204a1cf464d41dba22a00dc57f414d9eee3cdc7a988c31ef10436086811f11623d5208fc7d70ab2363a086cc7b0fca1f9c8c49177021a1f5ca4b945b12be3fe4817977d2061043663d87ef0f2222c48d8903e820f047408f9663201e3ed48604103803e0fac02f40f78552596202fc01f084e0074692800d2b2e009e01c83f6803f467c00e8d251a521b846d7800d0032009400f845326025b04215814d03ee22ac5a5401f8b7e090a00ed19f001a152c00c801f004a007439585c324b207bc7008027272e19bc01cd4930485009e2a5919f003a170c92c81ef003e003455986d500ba16bc41b96e527e500762138027001a007401c870b0c0648dc0ed40278e5e37ca00ec0190a96467cab28027003e0174012800d1caa0dec0f68039086210ac20e84d101ee3b1c2208de70e2e514c332801d00be369a07bccaf127243e482c8f6f1cd643b201cd19f08a6007e006854b00324edc213801f07ee112cabd833b0b56090a00fd19f00ee4edc006854b0c2a00642d980392aca3fac6f9833b0b463d0c39788fd1b860dec10081ed09a2040c08080f7087a31ac1a4801f0c6d040e8cf800d079a00e42a595651be63d0c6e18feb0b464edc397837b03da134447e842b07d619d400c833b08ea08ec08183fb060e156c3eb96a12b95040e5e988f507ce4fb495f4039a33e4edc006854b00321cac2e1894f24b22acc0f78039020227142f59595129500e600c8469233e4c7c2a585c324b207bc700823b011a0034559894f2ede4edc1e6972d08ea46ac319896f156e20dc2a98039098256741fd87532d4100e600384470ea6572a00cc01900720a84b17829d120e4c02045c02529da090a01cc0190116007411c94b50a3a00e4b6040ed884e4922045c0ff0206022c076801903b20a2423e40ed804a5914a71408b8032022c1cc9652811703fc00c81d91cf1006600c808b01da086c0f380150042040c08580ff020e0df40868e788437172411e82f92b2e02f4b288e0d06ee11920f3c0bd01160a8c00c80ed0b92079c470965108ca0dd400c808b054603b4ab2838b0b92086c0f388e12ca21194abb813b03fe112cb0a421b8032022c07682a303ce2384b2895e483cf5594b6081f505f636f41bb8e0c81db17142e185af046e4a040f7810311b5022e00c85c92602181c308976f01bd00e630e8906803300e400c872d01da4ccc2e188f1011607bc10d830481db00e400c872d2ca2022a06fc479294e11f2045c427083a11348df941c803312dc4d681a90032109c20e941c807310ac01c80250a960034303808b2b2e3582045c61d048500e601c8e9900721584523930103b2022a01cc5a500725dbc98080df0716377a06fd76f260208443f4408baa5211f201cc0390c22109c23c40398072017406f96eb01165d2206fc02500720174b6094ed0486372404582a32a7e1ec43a8408b9c5e4fca01cc0251c7a090c1ba83770c1e08dc17c88d9017a16ba012c039004a538412780df011603b49eb837706da538cb6082412602152c6928e112bba565cb2682a112b607dc92840ed849e037c012885d102a00e46928d2927d242841ba8b05084e19940824039804a093c06f885d082900961278025025a248c212402588a6093c06f808b26025b04120836d004a34941bb92cf1192109c05e8479222638342488884804b0dd434a92372b2e152c6d78e930072009457340df8116093c2298427083a02f41ba83771c1a037c076973b2a9903b620e8453011602f4aee8821049e0d9c2d2842708565b041209301275e392419e84dd23322b1408e80ed1b720ed412e88b320c103b6045824f06ce5b041208e49017a114c9808427067a1374562919906ba01dc2d9814303ce1c02045c883049e0dd42c28883010a022c12786d90dbe1b842e285c3117610744ca8427080e2c8c362845302a6008423c89ef0dce03b408e894281db171422985c31106093c36c918b0dbe2b1c37083750a3e08ec4ab88bb27421074213976f08f224c40a980ed2c362c8c362815f0efa0e3c316477dabfa36e401b838f29861df4369862e9177093c37085c50d8a220c045808506ea30f44918929085610742d34883849e0da442e86e1082b109c241424f849e170c2e2845304822acc395805d24b208ec0f793f3130e3a04af586e8849f5b0498082411106114c21580bd0b4a075c12781f703e207ec61e8443082a0f0c7a3837b0e5e1ec2127c0bd2bba220c213845324a20174127833d2c09093eaee824f0e5e3832441c043083a02f4aee805d07e51d467e285e1145d079e2e8875107fa1c9452581e714711d462e88ce719521c740f34701983a305c5c58a1728d62caa317c81b04ba366a316cfc7173d179ead58d948bc35b143438683227116a626a92cc83c345440f08916829b49440a6854b2b41137644281f7082912aeb2e925084df16cc6878b79186a297c1378cbe860718b436a88370cdd0ba6257944e84a70ba449686951416392452f825306050ba62158a611416169452f87210b66286c2e885e710da480c174822d256609d2174c11d14c2090c04789e7061a28d4ac78a5484eb112c526425384ea298c51585bd05d2094c53094bd13ce) (q (ReplayFast.packedGroup 6 0x76e07f88e482c700d40b141a1916e22420c2c34b04e1055638683b8829b53dc7734139a63e3f42086c51b0fe903b60fb8ad081cb24c44bf40bd8a8212d2041d19f004901d6103820514150096012844b00ea020c012810d0a96559400c81391c9258241cc83cd030a0a9c21580bd273e46d4b9c833d059603b4a5d87c8817b00640129609017a020c09c814c817b01d40128139048601dcac783cd0732020c0868feb124e0554215854b2aca185400c8e49030a02f4ad18253147e590c7a3834306ba09bc0728b7d198635f461c40e5830a16cc368889f113a1d8c43980e5115a2cc205ec0750272020c086854b2aca00647248feb124e18540c285b32a5e02f40d0867117a618da05ec1852a5e01d409c8083021a00647248feb124e16cc0ed853f017a4aea0edcd2109622c420d0c1852a5e10ac04180190b6606845ba91f51e8e0d7465c41a1830a54bc2d980bd0c6d043600c81391c9200941cc808300ea0684241954d08ca0b1c8da810d029b0e64b6096d4821b10ac2d2810d003200941cc8e4900ea55b41e6824307d60532086c025073201d4ab683cd030a020c00c82a70bc20eec369810d17a505360c2808300320a9c5b38487297605320d0c025073201d4ab683cd02ab06140418019054e10ac2d2811d17a610ac2d2811d240104e601283e900ea020c012800d2f425aac00c82412bea0e64ab68575030a16cc09c867117a65e2411f8de52b4504e600c800d004a020c03a97a102aa1514ab283990482120c09c835d0856504c4df849d0c9e043c1a196ab2bea55b40c2811d034228fc4638683020e2dea0d0c1850106484ca9780bd118e13fc341883b034258744d741a196fe12245c184fb16a902f60c2808314f2022e2588b66804b114c2d280832d82006403a80251386022a012c0bd047a020caee842b2d8201d40128c8b292612aa012c0191c9201d404180bd0b8e249c012818506ee0de43d88b24830b00641b38944810700641b4925903e2020c571918b0e56171403a8185148257642329251077e114a03ac0750031066e588834d15b505be0e08a80828b0d9cb2f40ed8266001c2238def0abd01d60b7814500ea066cb6081a10732444c0068289250e03b20d0c19b028a582415385b303b604dc0f3800d0a96190c16682cb2aca0a5c215954703420fec02f86872a4d079e0b7819b00ea0e6488941db83360e64241819b00ea0e640ed80211b4d076e0a2819b1fd601d40b796c10482392411d839925a21d0433988d906ee0e94167419b804a57d40cd816f001a01d42139112833739249f9416f828a4c020a6d1192b3644320a2c145029a112c0a683a7033600640b795d9004a494497089ba83370e9c2e285c306062a548d795d90aca161c928414d829a0064b048452829b170c2e28019028a05340c2846508a506163248018829b18f43128a948257135c2e9407580ea04ac00c814d02ab5824bd08464829b01d4095814d07325b04980800d276e205c9c3819b25a249c20a6c0190c921ab49b4960908c904ae00c83692602107403a801906ee04ac2c98867001a08f42a288d9114e3b340fa91ad2bc904ae03a8377017a5b049808019084e1074b5f88a71c1a4e1c0cd8e4925a219cc1218235249101d60958545029a0ffc3e393871c7a0d0c11e800d0aea00942d98019148e559471c930128261bc497384d1099657d40f681f503ee11543978e99112605644e7864f19e6260c2398075074617bc0aa81430e0226642f2871d0ba221c4436881909f6123c65341558bde1344506818525ce1bc400c82a70b661b4c8de8b6b2bd2055416d903b04ba3d4a0aad10b0b3a2bdc3508ac9146a1484601414d8256000c2a287c50106171a095c12b00321c2498096c1029a01749f9414d8e5e0dec0f688170d2904ae095814586d20062095c12b0b46168426881f70b3e009412192e124a104ae05e85c68163051405841079a3e346c2ea8a6081ef0ddc2aa405f8b4a047200ec7210bc5006607b805f003a006421383f508561694083838f298a3b9c08e81de820f03dc02f83f5003a5e848cf841d0b4a10ac11e83e9089616cc517814d023a1a140838a2b18f231842e780d526fa2d0494889c52d56267a083c01d01ee467c21585a500be0fd41f4823d083a5e840a68a2f023a1a0c463801902561a1433e844b084e15d425884fd020e27144ee8abd156a5aacab68bd50b9e03545578ab906e20b7421a414da78a041e2738155293a1a8a07bd19f00be151401280f72bae26b437d925103f6495cb3040f7803a5dfc71c82e7260200742b0977f1c720b9c02f85450b5e168c39780030e52109cac4911280bf007400c81072286017c00c80f70b4a006400e810700be023c246879300f6109cafe83cd2c724b444578093034a0534a62811d08ad053600e8019071e041e213805f079a467c00e8695145e041ca5d808f278a10ac2d2862f0239043612e881a820f017c00c80f7884e112c1fb868d0485017e083805f003a1a548cf802506ea0ddc12180f71371041e02f801d0d2a467c02e89b880bf007434a80192286123402f824306ea467c1bb85bf01ee589c08196c10ad60bca081c2390bee22fa07bd22910aa372cb7a891c80bf467c012401f871e18aa00ec05f0032007c21383cd003a1b8469283771c22199400686751a52168c2cb854b2bba) (ReplayFast.packedGroup 6 0x97c1e382a7047609043c98f332982094c1f5904906423d7a1e2c0770076020c1e694590fca1fc41e2823b08ea405486d8861079f0fac86543c78e863fec79c80a7138d0f161e6808300ee00eca2c87e722ee08ec12090151f4e438a1dfc93706810eeeb6f92c487732dfc05f8a64874f059c341896c872330fc53383fd1a3d0e2e78382b90b050e0e4f3853913da13544f2405184f222940284381950216f453e437f93da16f44f4435b922605f21accabd14da2aec558938b15710ceeba18a2a85673294184899683730acc83c40118022006c04287ac82fb04bc8cf8ce6825f04bc0be8aeb0dfa199439783cf0e5105f65258143037201dc0be9163016e138c52581b900ee050c0be916316c602fc5e6417d825e13e4012812112720cec10a812f037213e4090893900820d643a2817c86b30e4435893868243048427141b9837204bc27c9319245205fc49c845308124bac26884752efd0cee2a08307085d06e6525820d0286485c41f915f107a47f498c817f16c6043c0dc8bcc860f1024229412f825e307209fc30704f104be52580d319da13e40a187bf07a6054410a91c103022ff40978077010a4864300893880a71c94a0d883f10e6457c41d87d3240621140c584d7041a0dcc2e880d309d209e490e916107fa5124aaa80530ab6025405d8531027e093218ec66505ff0324063846685e31c143ba428d87323172141c26b0d8622a4286862284c7034c1048506846319c4261955d0ba22e42077c52d05fd02b607780ad224908be3b6874d036b4ce403f41b187c200ea0d6c3e10b0103be1f083d51e0503ae20f86f0818b0ae44ce40ad87ae3c3204dd0c121c607f47b3409787ee3b1c0a140619e0e4d143c0405f97ae05b47fd403b807609041a4403b80b20d24860887500be020c861803b012e42ec0308f5d01360d643a28321011e411c117833a813721d40b395850f0e462404d8211217e1ecc4bd853b208e42a4a55837706ce10c469c40a18f3e551a04dc78b10c61e1c8c488f5278642fc04980ea80c3025c1a480590106430c85d85990076017c43a90c104765e1426f828d0f3a403c3c382050ab645a48c4951d1c3646ec03093070461025e01d80590692020c861805f10ea430420f8f5d006e025c823859b015a08ecbc2900f0f0e1e2c2ad918504c6018492590a921720c6c1bb8375266a0fac21d93612c3101861bf803704765e14807878700c2134c8c29169013608cc2f6924b01de0b64a91409780b2107c7ae803b2a6242a485f81b505e100ee02c83490076107c7ae90770106430c02f90c1012e1e1c3c7878b10c60d643ab841f1eba02840b380b3208e06c485f40a18166411c2cd80a107063512050d0bd08ea431445490be812f020cb5890c28077016483b834900be21d485d80971eba06b482380a1044e00ec0b38225054e0abc44b90a88143028402c83490106430c02f88750f0e1e2c8c480c510c623d485f80eba9ae5bba062c05921820d2404190c300be19c42ee85df06b216641c088751c0a4614423922d063a17f42fc8283215212e43ad836701ce280204bc0590692020c86190bb0b320e0483b805f10ea43047028037012e5ac43c3878f0f1646243ab88632a3a5c3c06295252392170406a869f040a03ac2ef85dd1c361d6c25c85590bf2211a1acc55b0476403a19dd0a9218642fc36390bb070214ec8c9896124b6059c434831b0bda374c3c88a691a9d0bc602c83490106430c363805f10ea5e143c687df06b60d6415f9303055e0c6c0b38dd320ed017e178842b00bd0bc679a950f035b0c843d986fe80b3106c1a48059035a10a412083c504760cec7b38f331ed63d847b2855b05e211cc7b1433b8692109c0d68241078a14f4b58826b0f0e1e248c49177071643742f090d10a124a0c26f879d067654721c5d6b10f16218c3c6887d04d60f64a6390d70d8621920d6c349084e06b486a80590c120e2a1d2c2c302cd06b61a4842700b210a47b4803707e2437c23b8213080e09048718537008a08ec34a9409202a156c1c5812d02ee02141d283d5074e26a4bc284950f3a41fc3c38789035a27f48c49177120615f48298e1b29550e9e3ff811c874b00dcbbd933c8717090421390e3047640542ad805907e211dca0484291ed200dc21190cb07aa528499e82a710ba3ce21a4c34917523b6a1b2c3491db60d942148e9c86cb0d9476f83d91dc10d961a4841b1db506c60d8803506c90d261c5834908563b921c5c3491dca16941a48ee50d1600cc44c4349871a16cc2028c671db50cf6a8e8ef88677081470d43358bae16c20c3c5890cc61a5a04ec09d030e116209fc50309d6544c09f8798830f034c0c3430780aa09320c3c189030e2612143c5d101a61c9410691c70872136c176424d8b360254016807f0a521d1c3a59185108e098c143824c86070e8c70d42fb8f7a471a179c4db254220f443591fd10761f4c422871f06de5d7ca138189037a1a848dc80b90d9a17d439d84e909d603441e342e7804a0c8a14bc63b0e4e1b8c3e18e588503496490e81ed26a509c605f872503c109be3b084fe84bb053c4a3425387a20a020d0cc3d0341005600a8688849f010c9c1421b80360cd2090c0c9024105563818154815b02b4400410d8a260432109c2131e2d07de164801880670a9c00c400b8066002a0f3cbe30919))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc214841f127e099426a8bf684cb16f4392820d2a0a3794897891722c6446c2e580cf2d12397a103c45302f2021c0128409040e031c10880ec840f065c22b81d682f30b74106802502f22d1c2de82071676187c32c80b707f21afa103c179168e081c9678b37257a2c9a103c179168e0b74392820d167e508c9a78b2682f30b7405f946b02f231dc26b920f17fd05e60bc82dd28d6102410386f118a5081e16e946b1afa2ffa0bcc2dd28d6259405f8725010e009463285cf0f8203543da935112320bec63f83f9122e16ec2db87f70eb61d942ba83a309ae20241468c77114623dc1fb86f100824f0c37f8c530efe024c1b7834b0d364db481c85f909c9021e16e8343010e06940bc867f040e28c41b685d309ae31dc96786f118ca0fe43e0420784ca081c1b08087034a0b7401285f1145e12b42258fc684cb0d8416e81790e4a021c1a182650ba6135c6258d7d17ed09961a18a2114520624353941b10761f4c9898a12840f0d840bc808706860b7410383fb04ca28921fdc72507f602fc2e980d526a2135c3ad8c4b030a2fda1fdca211452284ca0d80d9030a20ea103c36105ba021c1bb8025040e02dc05f8a25144211645178a13095a5ad451183f911ed081e1b0817905ba021c1038377068600941fd8a251442062422c8a2f14260364b348185048e1eac3b8886d0faa12c40db8bbd28ce396a1fdc2dd010e05e401285f1145e1ab41bb86e3001a0d840d284ad1f8e09943e0891905f60fe434383a32a56078caf34265989235f45fa4179810e0b745fd8a2d01a60694336820704923144640875b06c20614627408782f20b745a1976f19020d0c1af8c4f0e3e0fec043837517f6111c63984d527c248543ed40eda62a1c340cb92eb08124c4423580ec82f309940bc89f32ede28c20bcc26507f6021c1ba8343004a05e4bb7835f18a62ffc19c930918ee02dc0cb840908ae07420bcc179068609945a38361088105e61328b470d5a0d84043837706ea0b7401293590812087c4e981f5099611c48c393712786112c0bc8b39095e29b2132c3fb010e0d0c16e86bd0b7a4fe41328b3f259e0db2132c2dd068609941fd85bd27f2021c1ba8439025a138c05b893f17ee10244ba80c708d6258a21cc35f05ba0d0c1fd85bd27f2021c1ba8439257a2fdc223d3150812065c0ab870d099a11ac98892a701db03b436d844888732ac4257844b188d09964f9835f04c90fee16e820d145a27ccbb7835f146209961fd8a12810f0ddc1a182dd010e28b451289f30e4a173cbb7835f14622884904836f0d4221b443784b910d626cc30a864f0cee1a4c517408784ca10e459d82dd088e2d0c1bb8025010e11645a3836d0b7a2e5437844598c76274a043c37505ba28bc2568b39145e0b7401286f9096229b447b8151010d111e5a1820d0e4a035405b93511232187c17d8c7f0aea2d1c1d18b39043e4f0cb0b83f688735dbc1af8439088e319462492bd17e9111e21c8447016e035416e8725032e5dbc1bb8375004a4b5c0e8845707f219645e885750b7a0b74560843d096223f45174457899a11cc217444788720d7cbb782dd041a187c629930917fd10e61af82dd189e318c21c80b726a21d6c901966917f510e616e835f032e479c9f4837706ea009496b81d1157a377c25781430732204c73796df023a192c62289112101099616e820d068610e4223976f05d6313c6318c7319021a840c780d50e3e508c26a93f91076245c13293d285d70b741758c650b52317a175c5cf07ae21dc175920918ed0f5e16e8725041a00944208763101a13fc9a891bb238e4b0c05b83d707f223dcb1642eb81aa173c16e8725041a1f6c43b9209281a17a44b28c530b7616dc1b7818f0d4e4bd48f184cf04ca17e42ab82fb09de143c33d848b05d6197a223c2dd041a10e41a18b4308832cfc59b8339164d10e61a1835f06c22d0c59f8b81168d105633a84f116ae26e219dc12f05bf12bc56042dd97f20b7c16e8c7d174e31e451585d101a622b495e937f10da31345a092031caa065490e870326a50b961a6942485bf2e9c63c82dd18fa16f438e8a2b05be31341af8b41067608149978bf885bf2e9c63c82dd18fa4af45fc42dd97f228acbb78b41040a2e9c19d8c7918a24c243ad8c4d11f20a0690186af05010276350818906de027417282df03d657b204ec6a106de139420a87dd05ba509a04ac8a500aa0254016809c849f093c42e8dc2886b078c1a44415840a2b0a202c20507950ffe74c800d2b2d0fee51092bd14010fd647f88ce858b3ec416243e7a8be24344b4914f097a0ea21e9cf691f1e3dfc75682bb0a550f4693c92ed0d9249d21e7c3dd21810f164d1847c82cb0824267854d0ec605921cbc5d11dc50c861f8848283c70f3403b803b28b21f948b4832102ce0e3404181e3072e0a9c13f82c3042608ec80a965305b259241e7439780ee0e5c01d41e3879a020c1e281e300ee00ec1c682410135078e1e2807700760f34a2c87ef0f220c840b381e307a20904a5d8007199e4eea1e8c3c5079a01dc01d82412d3e598a1e2c32102ce0f3403b803b29760ac4b31825f284251643f7879103c6020c1f5823b078a0f44129904920f2333c85543d1878a5a3c8068ccf1ff90f1e24682a70ffa54ca1e2cf3304a63d7a190c07700760f140478083079a0224a1096632976) (q (ReplayFast.packedGroup 6 0x29f2007cb09004a026405f818b09ae003c57880d5279245cc0eb8b10801f2c240128431013202fc26b818b041a23b41248b1103ae494c66b917323d64abc56d8771019e034401887db0d4e478c97a88250ef252ac262880701f2003a060c099233e2c2410680250ce20304103820f0732112c47b96df15e20fe406a824d14fa02fc12480e916221d6c3ae875f03ae494c3e9880923fa00d456d8257086e062408e86f7064e0aac0db424d832e48ac6d582110a2e192c9c98035276224448408e4c841f467c58486710182081c58784ad0285081e5848025013217c43978b11049229f40cb93e904220744409830708ad03068cf8b09004a19c404c82070be21cbc588824914fa4fa40638211102603b406042078852107c8cf8a1f08c62524af1870683af0d441a5803515b606fe32491ce837b1a1c3418f8b001a3e3a0c8d4490f524e3a09ac099257a22b456c886d26521e9a089d19f152502664ec80f513ae02644f2818b13d2467c01289e70e4a506c33f883b13da1f4c92989e10d4e0d2c98989da8133467c08989ed004a17c435680990e56046e9af92c7075d044e4ec80f513ae279c33f89e881eb03d4397976f13b227b44f489db119a1d6207ac6cf013203d401a86cf13ce27ac108976f13da186c012811113ca13544ec837f2276003489b868721bd04460cb93110c7103d61b3879f27c6084409b8517070a065c1c14035a33e00d203ec07d022226ba04ad237001a5dfa043d2a1107a21ac8fe883b0fa6083439286a1037a5d7c0df91b9284e0d3c8bd9235017603d48bf82850f461e843b6887d023612c4313407da54220f48fe820d05e6044c0df403580fa04d49e2807d05ba28040438191041a247c392809505ce00d41a192bf04de2e1201ac2e700fa2eb40eb809511ea19d409a8a8505ba28040438191254220f48fe883b0fa6083448f820f174a081c5ce9427037e03d40de803505e5081e03e8135150a0b746518206841f16d42dc92a1107a21ac8fe883b104a2024b328cd70d3e56d42638035022202e491a8de90be621ec8c48811108e1ccca8c845f0756471a04ac07d140206440d28095170904d603e820f04962e8c4738b9b02920b74500808703224a8441f88731076480c422820d123e1c945c282730ba20ff490e81352891083e03e8a2f03ae057c16e8a01010e0644950883f10e620ec3e99203123e2e1413985d107fa48744528bc32d9a156c02a85790499075e16e807d1402021c0c892a1107e21cc39294491709074e2da81790e4a1e143c1874f100a074c9e48917019e54620e9d2a1107e457c41d8809041a02eca698e2b238e536c8dd419180fa074c0c8976f101d06460c881d703a601f424f82ac8323075c0e981a500fa06447a196e1101e55e421241d783a6069416e807d150a075c0c8880f0e7e081e2528ba283af01f49e241d380fa0b7447a8b1709ae2e9410f81d3042a16120e9c0250e5601f422c93c4812b021c2e882dd041a4a8490783fd1076555495d8531010e174490188a500aa48742cd87d3005a01f40c8872f05ba1c9447a891f175a4a9404a8e5509f60d0c194419190920dac47a41798aee1734aae413589d2166c04a40878ce201f616e807d145a021c09a8abd129e32042ed85fa826b04d41fd8a2e826b01f451682dd010e21243978c811caa17ea03ec135010e01f442489c502f201dc09a808700fa212401289b90dd618cc3228399269a0034996872b0dd105e609a808700fa212451782dd004a26e46a684b10dd60e644ee934d041a4d7c0bc96530322127424b81f503de11d422a81d324ba0d620c8c9dd07460edc70d8ab482f32774b54939f06062ad209ac087129e01f603e820705ba021c09a87f7067612b425f41358896081c5188179010e31940c880b7041e075c4a08197026a18e421e4191840e28c40bc808705ba00949a8875b101206449618ac1087a0fe425888f7063a28ba107c207146201f40bc80b704da48ac175407d810e01f410782df0322083c1038ac105be01f416e8725096210f4517873f051a21dc225940d18c90a3651883d708963192107c087109228bc16e84b1004a253c92989dd15364b744a9407d841e021c16e8025051a2124375934d075a28bc16e84f1137248cc0a8846308ea315c26b8b3900fa10521d6c849095a28ba146c2df040e05f416e808705190b7e103817914610a362ed82de841f081c16e8725010e083c10692a1269e0a344248bfe851b0a3416e820f041a1c94950934f145e12b45f9428d85ba083c950820d0e4a4d3cbbc85cf08962fd2107c207010e0b740128a31109228bc2568a2309624fc44ee81510dd64d3491988fb08ea0eb2103c28d05ba19fc35e820713e6288c25789dd041e04b4250974b144d0a3616e867f0d7a112c1468a2513e610e42e7815f0416541432b93b509621cfc517428d8d7a021c0bc8191051910e616e867f0d7a021c51289f313ba173c107812d2412074c4378195032e21ac510865713490ba63eb90f0851b081c0bc844b010e0b7414692cd05d20fec6e18a2e87f712c416e42e985ba08340438ab528a2187c05b8966851b0b7410680871b8628bc2588ab51536098430f4207840e16f40bc82dd010e0a340eb812d07f60ba413392cc85d30ba416e43fb85ba00947c382e985d258b2146c20708a610c42de82dd004a) (ReplayFast.packedGroup 6 0x11e422a81450116056c90984c32c4632f452e8d171afa30ca0adc15b001e30d452f8d0f197e063c2bf415b82b630e45318d7d1985056e4928cb7257a30ba045cf3d0116056a0a2c1310c7226540ae870b1d4608f411b959311bd022e23c808b0289056e0b7800e828b214488995f308965012045c493280a0f3404586b704be1bca07cc137020e04c41b48047233e33fc0878057016e0dd4ab9813d11ea01d407c8b9314164f742b64107820e044e0018e48820f04dc041919f00ae10a40239195054e041c3699056820f04c40238cff021e02dc33896b701f22e4c5498be714162fa45dd95f727ba0dcc95b85d101a61c6c35094b30cfa059207cc8f501f228448ff8a0281f319c439288f503c22f4c075c6392a8d03a615a924880af01241af836106ba368cab3803500ae1cbc07495df111603ac07c834107fe58bc49a40f98e5e061c37f81e705120874acb93fa81d71cbc1ae803503ea24dc19687b700822b34144848c81d3015c397804906ba0d7c47382151b4626c44458cff232a032c1a08e932c5e548202bc04906ba0d8402b879319e6085405280a3126622e40749295117e0a22074c04906ba015c3c98cf3014a028c45c821522fa0d7c8cf8da3008e49b4ab380e91bee0efc70f870d08de4bc499180e481d31e4c10a8cf3014a028c45c89332ace142c0ec92f1070d03465bf8d2114ca30ec2768d1480af015c033c4290905015e024835f2ace368c1ae8057065a2204b17854700ce090c17b82f906ea03dc46e844503fd019e024835f2786019c058c3751189019e024835f06ba015c19793c3270e368cb17854f02b6369a02bc04906be015c10a974b1b4610a40758da680af01241b0835d297a00d41af956700ce46d441c80b102ce03e4068805711e9034601a8d2504fe0d940b380d10b7a467c27b40d182d6003a058c04906c20d74a5e88391bee46d401a8d2504fe18541af8343016e041c06885bd001e0c3c5bf8a6518763454684820306e6034c26c80b081a30d7401a836106be0d0c05b867111ea034438e80e9061e27dc5f0410780920d841ae94bd107200d4692827f06be044c08380d1061e2fba083cdf7006a02dc8cf81068227003c1878d20820f044c1878b671706041c61f920f14cd044e076838081f308ec02083010e160efa033c04906ba00d4692827f06c24a541af956700ce08e40068243102a078c62285bd05660c3c1858ace81db29e407c406780920d7401a835f11ea55840b38057822a0342024c049032a2334381833f10721c141ed8dc301da015c05382f5252e0a6401a94bd087e3f4c1e34057809206544668703067e20e4291851307b6370c0768057134254a4214836280af25ec024cda32ace01249b8926d008e029476b833f0e06222c1bd82152bbe0a9c17a8057048210a40f2879f004a0f04a9f80b7022619c447a80d117a6019c38e819a822700940e840578092368c9369371014a0cfc381837b042a577c359870d0e1631d4ab3879f004a564c2d78057275e08ec1f5857280af01246d1926d26e2029419f870306f60854aef82f50e1a028c3cf824329262c4c4b840499b46069c00680490e5e0dec0f6898100ae565cb174057925e01260d3800d00ae1e7c01280b701da012438186b912fa0dec10a81a902260bd40a2824300ee538421a81b703a32c64bab41b78ce22f4c11f91632b4505163cf81a700ae03b402487030e1a1ae44be837b042a044c0f8820104760512089c1a7006a19341cf81128353069c024870306f608540f8820112fa1ae438680ed001a1e7cb0b93c3048605140898034828b08b4076879f05ea524c5898145016e19c4068823f0352034ca5c827883532e5c5c682e1170d069e57e82d7006903e604c83510ba62c349ca8b0080931e7cab380ed001a242c024883901f2090ca5e87050c522632024d56712164f4407680b7067e07b40fa893712f20decab980490e321c1408980352c0e051447a80d117a6066e11f97890d6a568c0b481e0828b00945eb97571ff631c47674113804a07e45e98a7916ce0c3c7fd40f9aace20e4121851b297a581c11c40eda33e009492940e9941228446db8a0e81a302dc54181130132034c33885d109f208348b080250eb6457c9299203107e2a6413b94232772091454887a711e9030627c8099041a0844007976f01a202dc06380c108620bec48c861f08a60e8c2ba80cf12e20d7c5d592d081a313e4012976f0422003c04c922b01d22ab406885bd032e074422b83f90812196455040e9a45613e40128099041a003c3928211269e4cfc95080e909aa4af456b819703a2115c1fc840925862b4a074c00f013248ac27c976f041a08440678adf04c20ce458393e912ce04441bb84f7102617ba060c4f92ede02641068211001e02dc063841f0852030457a80cf089606541af897b130217bc28b81dd0351030627c8025001e02642de8265127e03040768aa0819f033c04c40d18132083454f8aad154a0d345c040cf955a4c2456f40c1813224fc26a8aa4801f19c48cf80c11606003c53e8099161208340678b110e3e1a7c26a9423107620f43e9886b01a203a436686151b862c3c1d88145006903a658883530336069c01a40d18d3e0d0c1af83670d9a2b6c01a86150c36063c1728f31161e09ec5658667073a23fa067c671233e0304581800f2ede))) (q (ReplayFast.packedGroup 6 0x49431d861501d201dc0a181290e02114c0be8143011622b48b38958825305f40a1835713ea2d74595820d2755049607487f9018d04061c78f0681d71fec1d290e681d3031c00d8243010615d40068433000605f40a183430e02174407580e9011503ae0be835b028624e449e8cdb16b651ac52140e9860e1bc2063c0c72ede031c041925322b1031e0a18a4919ca08340be835b0fb2031c05980772756306a063ca49028615d46f284d519be306c0ab92bd0f4e32b2059c01b0485022e0a192bd195219fc5a7402b987e2e0c6638d7d14cd006e8cf802b003600940458f070d0e08f48a7402b8476022c00d80250056160c78380b3054e23cc30b913f06321f3c3b6874d036a08f400d8025011644a2059c0350056006c012808b071501ae288851b0ace15ac2b7851912ed00ae00d8025011603a401a8f0700d600ac021804b11e614041d4823d07ba150c8a78125072a1a1ca4987ef05b21f4418b406b804a022c0598b450166022c00d80c701d201ac0128f07006a0bbc1c78683047603fc2808631027601be0608b0a80d70ddc04a876b07fe08e411d806b00de18c40e140e981d20b6404580c70036009416682ef1e0e0b1c15380b3047a08ec8a788f30d020c4c3e787cd0fda216472f8533075225a402585bf07361032074c08b018e006c01282cd05de3c1c153823d0476453c47994930d0225a4ad785590831031e00d80250116221a00dc025011602cc06380e91b8e006c08080eb019207cca5f8dc906f21daa080c51d0a4652ba075c035168a200a00dc0c700360324168808b016600945a2401b854e03a4012808b047a031c0cf8f390476006c3cd91090d0216040b983190f9a1e34a4f401b818e069c00d8643018e1c141bd821501d2371c05994930e221124045948f039e08ec01285811e7208f4122834702e62aac5858af3013248f4ba7401b811603a40638199054e08ec11e801b06f222fc2a98025033e16040d683470831006e0f98acd00362542074c23d2b2e0094045823d018e08ec2c08f39048a03a41a381731616003c04c8aab0e4a034c22e895304d64582074c23b10a9031e11d823d191a217c1ba837705fa1dac48888bf065646d4415959710aa46d407496268147097c7e7809784be0aa415c8f988117015c04584290146025c1649636812f025c21480a3001a08ec1fb8571250e209a04bc42b012e015ca3440978146003405980971fca031c3208518818f025c051800d2b2e031a04bc08b047610a4051800d0166025c01a8057233e031c11a8dd9046e0f2447789712c6e011c13f835b0dae0cd44b740c781160ddc02b8047006a08ec21480a3001a51c4a49827f11de0d6cbb786d72ace2b3204bc08b0476028c166817f059210a40068377233e0da41b385bf2ace23bc04b817d06b6460c380962701160d0c0518615159a1a6c31f86ca8117015ca3480a3008e0324303823b001a10a43cf80252d22015c82b8ffb17ae3b3c063816907261fbc3e8808b054e1dbc0d28da318da0a92045c0572ae2022c6d140c9859e040401a40c79d9e415c1ef905b000e096c83840a38146011c0d340a58192031c96240a3814a213c222804701f2028c075810b08f9028e02380a50146585c24140a5808e03e41ba837700ae02940ff82f70e2a5862052c1c5008e03e41ba939900ae02940d1823d06ee07d40e58e092c2e08ec91780b3026a1c3426591a50c220da421585510dce467c215804701f2015c8d282a728d208ec11e8453079a051409486d31dfe447c6f78fda828b2424a8787692aa104a6369825f0e72206c094800e826b011c07c80572c3208dc17c87170f8e10ac2a840f985a6123401a40b3883a107c07c80b308360ea478388b30b0503e611d80f9006a1074059841f047a453c783841b0752503ca2f8125122a12142808687097504961d4914f11e6397c3f7874f28be25a41f3830f29b503e620e80b3083e08f48a78f07110e106c15382cd05de1a0411d914f0752503ca2f869881d70ddc1b380350fd61232068c72f2b420fd2035c06b0471032e15c82a91f5d02a62e893090dea4772045c211008e015c01a8bab11ad011e04580472e5a0494023808b2e5a5dbc3c98dc30f3e020c01a805728d202a47fd80cb1d9e05cc04c800f01822c3455381350689032e108870f018e1762054d4690f2600d406595610152078c1e040cb9bb2551a054c03504b2558423b8289252a5b5c1e04047825a0854ab98151029e05d4045956700ae011c1b68f4301a1011e09682152ae6054402380cb01061cac10f80a9001a10a47318850815304b402380cb043e0854ab9894f0e5605440a7817519fe090c0548dcb0a3a1b5c214911281a300d41b6805d04b20e640069295249102a69fd82428117041c1668047026e032c0548083232a022c397887f0c825dfc2d88712811704dc8cf8047020e0b1c0988369010633fc045881503c603440758131008e032c054919500ee02dc11d8241036e564c0d540d1820e04c40458815079a078c03b81371b46467c02380cb01520b34163842906d2028c041919519fe0a9c1ba823b048255ccac9813d03562fc431c80f916ce03441c885bd0da6027a07cd4092976097c40d408b826e368c8cf8047019602a408382cd085204c41b483430106465467f9567054e043c02b80b701f20dd41bb9573027a) (q (ReplayFast.packedGroup 6 0x39407ecc3b28d62e5a072c0e528d612c455440e589622a0a06ecaed28d62e5ca35820d09b60d541d884ad17161a74ad285b90962246c0e983a108962e3205ed6db006902be106820b013102ae8cf8b92800b0fbc002407186ba207a002c241000a05fc8cf80bd233200148cf800d034200d420d802501f2069c2a48e3901ba0cac05580af00e20f1206ece392efe16c427040bda33e114c20d8005048205fc2a480210cea0f9425a908d0ac607ecb3040af88362412031c1730c410016002854908e6012c8cf8063004219d43e295d714ea0ad4091852e80c715248cf8241000a11cc20d845300c61f14aeb908d14ea039406e8a7280c71504b9f91bc800b11dc2a4847307ca001405786750042159402580bd021e15d421389d101b25dfc1a1861308060434226867101fa04dc03188f517a62f1c392823081fb03f449040af87ca070c1f284771c7201c439793f480c7109c20d8549079a0034229806301f203640258473024e2754297856507ca5dfc30984030b6206ec057892083770d741284063879a114c153841b0a9208f4006806307ca12d484695d701ca158c0fd80dd060a1274425898308f9018e1e68453006a109c20d8549047a00342c4977f1c720714072844903f603744cd81bb1306018a0e2c3cd08a6109c006977f0b1200d420d854900e206ec03181c3858e000a0ddc4731e5e0cd4ae440718b2608f412096ab11c201c4991418d95120d3c54c409bad22026cb31818d217106de20093a0835b02cc01a83370fe65b9cb2096e8835304cc1f0800683470f3402e40f181e2069a0d0c7fb0661067e2088456819b0094066416186e2197426740f1ad860322070c0e109d60584078865080fb062438e84db0ee601f20cdc08305de160c15e8f068333020c07c80470201065604c8d7d001d063e2e883730e3a1a84192938e82eb0814101809882df11b47c24169810609ac77f415d810654e48a7415385de1a0c783414581060d1a09ac3cf069104860418fb304d63c6a045c0831e4209ac7ed4065810642441358f5280c7003423e402180c6008402380130e5e022c04180650752048409a87292d8e0f741f688f2826b022c010804700c6019409080830752004c3978691281e453cb2691548243020c006879480cb018c01080470242004c397808b0036019400682cd006a202c04a8697048604d43328b68826b020c8648db9055209ac44783d52129019600986950482008409080131d321cbc34986610a16018c1ba919f0116114c97c801f06ba00d2031c02102420dd4009872f233e0b5423b849b0a925174270847302a61c2c38886610cce1994086850b00c635ac1af835d006a12a41de40638106106c2d8402182420dd4009872f0042018c07c832b015657ec74c961880c7018c07a402180c6008400d82890852020c78386170b060bbc15e83190f9a1e34411406382420dd4009802105aa022c04182412b06108c40a806500c6359c3f040218042057401a8145026a003409080130e5e022c40581650d2d00860ae8145026a04841ba816900420684a714169801a004c39781692c9a1a5a0b4c0130c760034090808b01061f840e48057014a0db20b2d64d0589057600986430269051607a813580260514090835d06ea04d40458083003603e40b2815d2b1e238433382930482520c0fd8169264e24320b4c013233e114c58985d7080505760ae814482cb004c0a2801b03ea23840aec1590901051601a848d028a1844240414582420dd40098035091a006c0a28e99297d05160fd88e103b211fa09ac12100261cbc8cf80832b42315447f855101f221e4229840b0b62163c40541218106048409a8887028a004a0adc083038d0516120919f0e5e0dec22986972b4e07c4b26972a826b048412080130082107c8cf8f432b4e0fca090c013000602ca07ac01b051103661689143006903364808452818f0754037c0831eda09ac87840138116006c8cf80c700de004c5308a1d13f619fc5338121019a0364527813524b20da41b08605006a28f412384af0132182c51b969904fa40f426b80f48243048409ac215095e0262090c67f14ce1c9492c8361147a061441d84af2836026407ac0e914b5004e037808b233e031c07a85d101a604840c98725041a12bc9a784a109fe593c5b382150022161400986010cd619fc68641218116467c03780f5018e04849238b7b040a35f46288cc10eb60d8414041218116467c03780f5018e020c2579253024250146be8adc8243020c1068725269e494c4a782150686048419c8d7d01d22dda090cb552836161410f8cba81eb031c61b8b350cfe12bc61f8aab129e08541a185d309ae30c4074c21f0b0901be045919f018e5dbc090806f186e12bc555406f811603a4037807904124eac2578d1e81d3298425780f4818f346c61d80c7095e048400740c794ca034c04183b916fe4194124875b1a4206149298cc48117467c06380e9011504a61c785ac824b0ae42af40e98e5e2334b6d80351b860844bb7835b0106006c0748125051203ac0e68129020257ec7a5825105162342094cdc301065b6c01a976f06b6006c39788cd01d2049414480eb039a08449d080ff101646948d48d3905b2563c333929701e60a6c21881ba824b00d442e94e301d655c413f40e9806a020c473812d01d651c413f408b818e) (ReplayFast.packedGroup 6 0x19545bd40bdac1259b2055ca631a0e32846618be901a605249c787af2dc210145be408781a61744950955507fa20ec298857724061f4c09f921c80fb48749b98c828023020c00d811d05de03cc479814b0751002e8cf80ab010e01f400583610cea02f45cc8111002102f60058087017a0444125803902462e3a05ec0bd015601f41af8343010e2a0c5358aa90cb6026201cc59311ce023c01c8aee817b01f4055835f0016021c07e89b5094a30a45968a1928d62e3a055c0870156037447480bd010e02ac35e807d01ba039401a872f1b860dec01181ed021a044c55480ed1505044e01a807d01ba03f45b2881303b62222086cb3311ea2cbc26a8dfb13e103f606e8675004212bc5c540e99026163447b851b0a4649bc63a40e5810e02ac08980dc817b021c0558f4301b902ae03e8087001619d44d58f43173200465568021136a0432005c08700160042043c07d143630d45c9808706be0d845988c39040a02fc9ca861f185e4b3c6104087817a01f402b8b93143600940558b31017e3dcc1a88357006a049c0df8086817b2e4c03e8c35004a16f40939253010d02ae03e80572681004661b801101f9021e07e8c3880fb02f403e80e501d22a0c055919f0496239c5c78b87172619c45cc89ff010e23d4b70812389422e2a043c77309b6021a055c0e501d202ac07ec00b01f903a68cf802517260c8c09140e580fa0394bb780e92316253c088881f0256053e01a801b24f2053c12e84010d9205e66d1819a825703948cf80bd00fa03a40888123186e5dbc4a7881f231600d435e808318060c2c13e811d1b460a7481b838920fd048e00580108223006c33a811081d3467c0418aa7064603a2072c07d233e048c072812d2dc222f4010805d0cea002c1b3923a81cb03945534123a33e01f4091809915522a9c556946b14d5048e8cf801b024600843a480fd186d048e0918215233e19d4005923b2c1204c460b974b094e309a091c215003649e40a792ed0e0a0dec1b682c72381046e177914f0d02008203ec12300fa046c8cf8c388247046c8cf8b9300fa046c093919f186e048c03e811b024e467c61b812b02f20da401a830f03c603d20bcc12b001a02f408d919f2ede2cc41a5807d024e30dc012872b000e5b3c8cf8025253a1a1c7fd412b817a046c8cf976f16620d2c03e8127186e0094395812b0dca34c435586a910cd04ae08d919f14365dbc59880bf00fa049c61b815f06d200d41878115154610b40b38dd9274201ea093c675233e30e431d8b932f42008208dc15f01d213e4012807d02360c8c0af80e90cea00845cc40e9801603a407e411b89f2009414b89b500fa04362528c2c80fb057c05e836f0d7a1a848cf8025021a1c7403e85bd069a046c06e820b0cea1cbc01083cd0b2626d4bd09597246e569c34b86150c9e26cc44a88131c9212e42e785cd0732049c1b682e9000d049e1088d6b1d064fa49fc8c1e823702f403e834d233e043438e86a106de046c33a872f0042164cbd086970c2a193c4d988950972173c2258c208237467c50d820900fa043461b811b166202fc30f8c210896048e2598c1682371af48cf8c37017a01f41a6810d0b7a006c012815f02360d9c85a8aa3061a563c601411b986e046cb1d407d817a467c03e8b9301ba1cbcb6d8035095e2e2c2c989b51026565c5c793e9170e238c5c8407d80fa23d208dcdd9247501f605e919f021a2e4c1a7891b00fa27fa086cc350ce2037433a8021136a129461440bd817a303c8cf800b181502f608680bd182104463a48020821b467c012872708b20434bb78b28821b21241a1919f181628540938b88817b28548cf8c0b017a2ca41248b88817b467c05e8a15181a302c10686750e5e04340888b29171200842de93f92f42061c60493e91059044660581110d7a0a9c10c4111981a28546e18f4316522e2454f84db022a09c2086c34306aa370c59440fd81ba30fa008cc3b01d203f48cf8025021a08544a78b3506862e5c2e9802109ae0ccc27380111862011c0cf86a281d3002c074976f166903a65558c3b0e4a03a401a8115094a30ac3958b9706a2130c61886ad023503a68cf81108017037400580e909622ab2074c00b01ba12b4251817d26de30b2005c00b024600d2005c4b1001603a40728a6a81d35dbc07484a3165903a69b784ad1655002e39180fd001608544a78525103e0d0c074812b1722130c251810f2e962e3a095c12b094612b4614936f028504ae4a78343003613e401285d309ae0f44600830b095a047460a804709cd049e606812b181103a610a80e880170694153872b01fa083427c802515522a0c00d835124a6174c54f84d703122a94356815713a65d3410f92c7001a049c4e08a9d023a09f49e1961720fa41dc768800b1ff9049e4c7840f0355048e27c8111804a5aea06ec0dd01fb287425684a30962285c50c936f0131037606e80fd021a2e5c0108111006a0d9cb6c870509f22a8c17f9646822303f461d8b9701ba043410884f91bf613546188111154504365cb96e1004103f606e80fd2dc2272460940fd81ba12c4072c0c11505037606e8b35095a2cac25884a314d64dbc59640dd81ba00d4072824901fa136c338891b254205e441d883d0fa621ac0868b8906ba58240d18b8a821b136c38f86a1069e47fc8dc8af7284e1b3430c926a81cb)))) (q (q (ReplayFast.packedGroup 6 0x16444e640239e96221a000c00f001a02fc015802513c6008c92983690002095c47b4001806a006c006824303c60f348a780f3261a156c4299169002a04541848583046611dc0008669075100ae01186d70d920d0c31d800d001e006c0d28da32ace090c03b80410f961bfc0f1877f077e0da400a8035022a0c3c4754023834a008c006801b004a00ac121802d8dfe011c02f402b802a003a011c00f0046057c00a40298016009e05f820501a631440c2875a8047003400d8243001e08141f58077004a221c122863b0016264c50f8f39273e1924622400f817e009410281a50042002c33a802318a21d6c90180270052253c0158887048a4874aba800e8057253c00d81a52ace10841444029801a006c1ba86d7048600a40238da32ace205489a80410f96054461e877f08520412014c3750042114c302815c804f02fc01181a5004a473c39586eb06d200d4014807b1016009a014d1cf28d2009e39586eb0dc60da435480350332377c0bc82a28047008438d800b01a602fc1028c51004e00a43ad8763030a21dc01196cd08a64b3c68e8357017e069484e950b1a1d00a6005814306b64cba013c0bf040a002c628915f107e008425693b9025d008e06980a9197d00561cc8023011e08540c0813d09ce011c00e894f0072149440f918b10aa005414e919f004a5dbc01488f500ea00d439583cd0016517c015800d004d00ae33885d106e6274c414814d03060e4c3f7874f010201fc0698055114a1ebc1e58bb903d500a601a808f10aa139c02380f527420402011c01d233e0094005800f004600a4016802b14f500b604c802527c636ac01a9253068900ae012800b032a494c56c4029801e0264395800b015e1c949a792a124a618d401484a32d760e640608139005635f46a08ad513a6118c493926512dd00ae929801b013229dc538958f261229bc05b8f068053003c04c800b15ba4c2413581908047026400786bd15260bb439288d5004a0f34bb788f500a62a44225821f07322a34143802925860e8c2ba83f9085e4f0c4b8401da33e00941e6800b003a0264007802300fa2a4c54c88d5152e02bc01588f5042200b426a8a9107324e4cae8819702ae4c4428b87a7006a0a8c5448147150e226c05283ba805b1744bbc8087241d00ae26d802b069e00b203ec00f0132002c03e80af0e4a4d3c95080ab09ee03045408a79017e328c06740ab8132003c0058725015e4d3c950946b0182070453f8ca314f101f600d800f0ba202640698b0d16161c742de807d2b1e2b2432a818f15b2015c91580b880fb003c58685bd0ba20264069802515f2194c0c78ad900ae01f4055922b14f502ae05f933080fb2c342de871d01320d7c05c40238016007400785d10132034c8cf872f136a164c011807d0d2e193c0558b0d0e3a16f40c78ad9119a02e69be8a7a8157164cacb800f0132002c0578725269e4a8472480c1023229e203ec3430e5e19d40078099079a2a3c5498a9911aa02bc01588f506be2a24350807d09aa2a449f4881280fb1c942e8977907fa4a84aa985b91076210490181610d4900ae39280d306e6136c9dc802d07fa00ac48b40238e5e003c005809901a6467c1e6837306f63954100802311ea2a4c54c88d50e4a136c2309217005a0ff448b818d005720ec0c480bb017203844d740238e5e0dec0f68e550016003c04c8025004629ec1c08a81127e070405b80e880471cbc34b864f06f607bc00d88e1040239540078099004a002c05f8023161a16f41ab818f1ee6015c56c4023813202fc005920f28d629e40678e490045007601c801d2dc24dbc8cf802b16f22dfc2518b6c805700749b7802b00fa34842518d0a80fb19c4273810f2dc20d5c03e83b92c4501f6338936f0492128c529402b811e007433884e701ea011c8cf802514be346c05f80aa803b023c8cf80250056015c03e80bd003a2df45318d1f17d202fc07a80ab8bce0014aab8152803b02f402b800b0ba2023c05585bd01ea037400e8a612486064a00ec5bd0016174401294090aea001400e815307a621b412280bf24064d0c13a40dd8ba200944fc8b7b281215d400e8ae902a502ae05e80ab11e902f6096897a8157015c10a8a0b040a2f9c01284e70b0a58241cc810f006a5b7c450407d8056015c18d936f233e0f34005807d01565b8447a84db005a283c2518a06805b1744069977907fa483c95085b5005a20ec901827904ee0154925954300fd02ae047936f042a215404780f52dc216f401280ab2c1200d405e84a30c3628cc18590e6817b19fc4fd40ab811e03d4b7085bd0e4a174401283cd01a60834bbc895327565b2412294330732161408e91232dbe1cda03ec72500ae4dbc10a8025017a5b8403e820d269e4a840558b67109a1612055d6e109462dc4a0d88f70b0a1044680407d94ae128c533402b80164dbc8cf807d015600ac05ecbdb09462fba015c00b26de02f4b7080dd094600aa06ecb711afa295a05eccc7094632d2055c00b233e01f49b780ab017a2edc2518bbe817b02ac9b796e10cfe2d542518b508157002c95e80ab2dc223d2055c72509b60d3c0c484e7021e26ba03ec08f10aa023c9b78025015601f451d8bbb198216f427396e1008e03d45a99409017e00141e9407d815602f403e8baf193e587c0c7407d80fa547cb04803480fb091c0c796e100fa) (q (ReplayFast.packedGroup 6 0x2c00a830f061200e41c7919f00560884032888f02e2005c4ef8c4500022d349d5976f1949005e02180ef235619a400b90088057004c01a8077086a00acab0403980b60d7ca224023804201dc21a8013006a1fec00682b90552020c1e6823b011a0054187802300ae37d4013827f00523ea47c88097007e232a013d1a508f5008e0108077086a004c01a8015061e0ddc11d87fb001a0ae41548083079a008c1c5880b02410076010808f002600842c986950072225c021892d0cea00d403b84350552020c11d80890e5e467c4da83752b2e076c07d800b003a07ec184802700760d7c00b88d10b3a091c820403b8276112cad44027802600d41548021079a598c01340398042164c34a8013006a01dc21a82b90552020c1e6823b011a00e402b95971bea51c413f8fa9012e598a01cc0210b2619d4009803500ee10d415c82a901060f34011838b02420cac3978754804f423c7a98fb52001008eb318f211fb23ed47cb4021804210a401087450476004c00c803500ee0904011802d0192069c0b3803b0a6a181c15f8007201a094c855806d00d25d1c10b84430ece58bca588da28047090401087450026006401a881508b6029c01380230d82028c13f402380421d140118815008230f4a9e8215233e45f449d4027802600d403b87fb02ce00ec16190e505c620d2011c0210e8a009a010c013006a01dc011840704760084002805908ee0e3c34a80ff00aa18248cf8ae702ee06dc481819d0b4d00860118013008a015402e80450046004c02a80390482004c00c805f0042179c135940880bf004c011804500aa02141bb80430476101c03081b713fa202c196805f0c1202d2030c013006a319c414405f93fa467c49840558086101c01a94e1012221740348527273e57ac4aa84751005011601180430476101c009809511c2093c0968241125a1a547a1879b06da02143ff83be8047004c00c803500ee008c11d805905520ae43fd802d008a153c13f80cb1e360f6420d8fac808b0ecc2a086750042004c01a807700b21fec15c82a9008a0014a7194e108460df4b1780291f223eac1ea88ca8047004c00c803500aa00b479c802280ab015401382410026006401a805f187a248c10a83770d8245f413f806107160a5440f8c8d0a4a33841ad8fb12d5d018602f8c3d124608548be8027233e24ea02fc0130032009c120803529c208ec02a837700be0e2c01194e3002600d43f982b92ac20ed4ac797032a821554a26405f86ee202c12a825110be5d04a5e40558026006401a80770ff603ac0b3803b058650847b540278cea008402a8241004e1cbc33a8021002600d436086970046059415482b92b81015633a802104821cbc8cf92ef0d2d014e009803500ee00ec15b82a9210500e60098019082d008e03b8022804f004c01a8077004d00b615b812480533f349dd402798ce1fec01d4013802604c40138451004e0e6400981370026090411d8027011201dc21a82a7079a52ec724800b008e020c4c196bb01265b7c2258029005a071c063402d80ee004c120823b004e020c21a800b01123924b5d8983008e5b7c3388bd30056568c1fe823e8057563caa34029808e0a9c16382cd013e234c13584f30ce2551c5028bd32432563cad14027a33e004c9d780690e8a538c120804300ee0094013805908ee114c297821b0e222b9408d89b6804f004c2298025275e01a43a28407054e1b4c10d83a90785004e00983f1002602341e682a7297609040418077086a08ec1f5801500521cf40b686871fb6009ca50826904be022c2af8de1288100a60b68fd88027467c00940278e7a2bea009c0130852004c0228241004e39248e0805d06ba207c20d8776804f0114a708423004e11c4321895527e5009eac194e10476011401282d706ce0d741ba82510f4a0e7c23e83c50212243a009c0250026057c013805700520084a34848304820a9c03b86d30076415c16487b904be1a1c8314029802608542418643134d009e0098025054e009c01486d30752071c03880c68053004c0138215134d009e12080252d220a9c9a282290f1a1f34009815f00ee19d418c86d30075004ea7194e1002601049e1881500ae5b6417880f08027009ca70823b048200a40158145002500ae0139198805300941ae825100c24662013c6430482538c16b80f906ba0342011cc670075000600d802304860004007c00d008e019a000c0230002003c00d8025003a1decaab85008047008c225800e804701dc00783cd017e006c0128205004e00a41f58023275616f430f816f1e75008e05f8029001e0fc4013807701ce1d6c40480230002009467d80d525a900a6013802300ee000402b802b0052330a015c2052756002a013c077017e039c3ad88090046003c67b802700ae00a465f4027804a0fc400592c9268d008e03b8001001e02fc00d80e70492457c41f80232426506c047800b003a13dc0f1958f004e322465186ec8047003c047800f000200942c995970cea06944da800b003a008c6d193c3005a57e4058402380ee02fc073875b240609241e683f107d6008c2528d0a804701dc05f801b243a045c122811f07510006000800f017e00940d2872b239e00ac01c86e5034e011c0114039804a473c1908369006a1cac023804300f6202c9d0814f1ce900ae0078001004a1cac00d82430b16) (ReplayFast.packedGroup 6 0x4c7954015a2720f648984013800a3f9c20d8012800f00d40018015000e00d400a80290032011c00083750046007c0068289233e03d40134023806a005401480050055005601a8003002a03248a1803308ee00b200ac0010aea090c00d803506ea005400c8023008e007c8cf802780d600ec48e8102802b006c01a80030002008c23b80150299008e000802702fe0f840318022800f450c00680068053000c246800d005100ce0008133056e0d22016c0010aea090c00d802d055e0aa49e6402d806200042ba8243003651843c387f10f1e1d3429b878922ee51943c687cd000600b415b868702e64214a4982d9062d00b600d800303be41da00fc003000201ec094801f03fa20a2013c027000600041a482b91d65001e00382b7055e41f2015c47700060e3c6c04015803651843c491770f1e1d343c387f1006214dc001838f28ca00540dc90cc804f0aa41588166802b0f8c2df4003800610a40138015000611dc01a8005000200ac01686c1006601640b38063057e06a4011402b804e181c00a8003000a00042a7837506ee55dc12195970ddd009e00a8003000a0004013879f034e090c239801b0d2a008406f954704224534af584c8804f005401a8003000a00041ba83770486183c0d08855046a0bdc02580ff027627f4421922b01b634e2012c00104263abc78883d91e15005600a84290005005600a96470006001400a8e49000257d4121801b11ea009416581af24ee05cc54b879f0732380a012c003002a069c23980051c920004afa824300360094a49879f137a551a012c003000a0004121801b002a069c2398e492bea468c050401d81a6035c06140158106000c00280010486006c16482c7054e0504112878d0f9a1a5400e805902ce05ac1ba8015233e46ca00ec00102fe001434a8243003619c41a182a706ea0d741b3836911ea002c0ba85d1003a0b640ac8025002a0c345078bbf17de034c38e809c804b00140008243003612645e2401d86220c4c0b683a6802f17440284003802e000c00e80011caa370c108976f0e06009c0968047004a0a246e9879b297a0bdc9e7885a804b1e7c01280350072010464e9198804f069c01981a7001a00aa00bc003026e000c00e8001034e003401982890f3e39546e18705002e524c1fb89b6802f00741488235014a0004026960c8007005c07f801d004e1e6c01e823d000600d4150829d003200fc01c851d0a461454270859500920f3488497811e71000e01e8017004e1e6c00e8001054e041c041945f030608a43c787ed009e000c010c15f002a0172001c79f000615d4005827b0042473c02182450089013e00091090b0250d40ad806e808b1e7c00185750ce208fc2e8921d240621b48b586788087221ca9f867111ea08fc5e985d12aaa2ebc5f38a9317ba062c13140218f3e000c2ba800b04f60a7c28e85230a2a466c010929d002a221c33888f5047e19e41cb8baf17ce4f74131403d804e000412194930036005c3cd801d0f3e1a5476383f700ba47ba013c017003a009c006823d007a00d400c803f008e010688482bb1e7100fe01a8039007e00640c18001044e1e3c02082b70582558cb7440418fda1d34099943507ba408495c90b6807b009cb55823d001a005c00e8001054e5d9c08380030f3e020c42a803d0082551ca93826704d206f479c4041a4b22534b19403d8002517c0c182290f1e1fb4099954700de50d48844027802e007400082430036009c3cf803b90aa565c23a91a32a8d009e000824305ee006c00b801d004e000412180830aa2006c42a80470f3e1a5411a898b2332260c20988f6804f00d4013966300734c0c7c690f280431cac66a4017803a069c00680330056008415380010512524c0bf8ec707ee2a2cb4a80168067000407a402b800200d4016834902ce0afc854800707be52ca010c28f054e00740d3800d00020a2400d879f267600ac3248020805758a455f8023802a2a2a010c8f500020634afb8017095e5a5200ec01d047a00340118021058e00d401980ff00020ddc40580470056142c0ec896b0a46466caf9882f002a057c2809561089e22d2015c0010042011c16380350066563c42a802b002a14048cf954680570084163803500661f8c15d82ef1789007601082c70002090c00e83f7006a00cc1bb8731008e15a4217401d8002090c0118021058e00d401980ff0056374c3cd84f505ee11d41ba885506be55cc00e402b80420b1c00082430dba00acb098375117d00ae01082c7004e00d401980010486006c01180ff05ee0be40aa837506ee2154023880b003a3f2c30891a52aee236c0d6919f2f1200f49158ac4804f00d40008b1f05760d241f08134804700841638023004e07640068478804f003474c402380421a54acb879a8043120c164802100ae009a010c37706ea00040268483001a05fc16486072aee07dc144880b0c1e565c17b82f9110207fc010810b2b5255ac00e402181ee2624b10401d80360004b1a84991d8e1fcc3f14017a41a0d240b68eb880270f647f14001802600d40108077086a00040168047004201dc21a8013006a000401682b7048208ec0ea82a905760f3400e804f002e191c02d401d83aa020c1e680771eea084c0fe90f2802f014c0fe8f50800300841f88021011e004c0118897003a00d40108077086a0aa4041823b0482))) (q (ReplayFast.packedGroup 5 0xc06c8343000e0a9ca5d80312cf61e343e6878f0eae002c023835d004609ac00e801f005219c494e85d10b2e09dc96c92030f75005600082430026000c00a80730ae2209c2df40158012011c00580010486006c0088013000e0fdc00a82cd013600840b98a8a802b0004121801b0022004c1fb8031000e0a9cb3d878f0e9a19c41168017240621b400480472976000c06c869506d22f2c0be802b178500460098009005a005411e800d000603641e680070002002c1ba804706ee0d740198011004d00ce97c8eca802b004c00a402d8016004c0008ec7079a00240038003047a003406c804706ea0ddc1ae802d2d8e009e00180d90686009c1ee801e805b4be44e5401f8062001c153967b0f1a1f340008243003e15d4014402b885e4a3c1fc817b1321007e00190671fee40ec00f9046805300c400382a72cf61e3c3ab801d06e61e2c431878722d2461429e951728de470c115895d0d4206242e8916b0e3a038c436850524061f4c13c9425063e15749de40278062001c153967b0f1a1f343c787ed0a7a4714011c0031f023cdc7ae8f53003f1a0c0b99400802b0f340018001004e090a009c00700063c5421483990012001c16680050026007c34a80010486006c5e585e100620a9cb3d878d10fa000c2f383d908360054a9d9098803f001c0018f150012004c1cc8005000e0b3434a80010486006c5e580050bc210a420d85e707b21a1ca6a4013800200141218009000e000c72484771e2a007c1e6801b045a000c00085bf00260da478480ad0d86284200fc007000a3924000824300360e3401882a70a7a06c4338857b141e01e4a6140138ce2002c2e880d306d22294b6592030f762fba004c007054e000c07c80130012008c00f94bb001a447a011c001001a20ca00fc031000e0a9c000800301f20a2400d82230f1e1d340098063001215d4419807f0fda1db472f93391fb5002600980630062001c1538001000603e4144801b04461e3c3b680050012438c85187351fd9002600980630002000c07c8289003606cc0bf8031000e0a9c111878f0e9a10a41f0807f003e00247c28fdf224e03148654013800e0a9c00980630062000400180f90512006c111878f0eda1d340da800301f20004144823d079a00040098063000603e41448023004e006c0028429005200c400382a704461e3c001881d02c6427a014c003103a3d52013c5bf1d8d008e00980630002000c07c828907c200c400382a70036088c117878e803f006c00f40138046004c000800301f20a2400d823d03be3f62009c0050852004a011c53d02ce00c400382a700c6006200fc3e31515006634394c28027) (q (ReplayFast.packedGroup 4 0x1a32006c007054e0f34a5d80090002000c76983f7047a00340098f011df600bc3cb40058016000c0008005048616fc0084005801e0012008c00100120d2400382a72d2202cc763822529761e2477e8ef722ee1a3a005c429000b020c0008011000a517c0048349000600340058ed31d423c040b486831351002e00a83cd001500568cf801500220014066401580220034002823d0002517c00382a7030608a43c391690da6004e00080090692000c7608ed310ae3bda008c0830002090c00d8009000e0a9c0018013002a1aec3c3878f23121fb400883cd0d1a0004218843b28b23bfc19e8ea0802b004c1f1801180260004008824280270004121801b000e0a9c009945f0d763b1c3c787ed28b2000476380090692001c1538ef7111a3bf2009c3990002001c00482430036004c20d8349054e000c23b8e490282009411286830f162f2c4318831015a0a0c01b89a91da9004e000817f0486006c003919f073239248cc400981060022008c0030b7d002e0f4800680130024008823d001a002c0018007054e00c40c182290f1a1f3436990c3212240ac89182db062900460058031000e0a9c0009691106652ec861911f02e60062004c00908ee0e6400286950016502400180010486006c5e585bf15c1002e0088013001200542ba823d001a) (ReplayFast.packedGroup 0 0x20c0008009000e0a9c0058005079a52ec77f800d07d2000c00082430896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39013 : (runProg 6 (evenMask 217) (s39013,get4 s39013 0) p39013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h44 h82 h84 h86 h88 h92 h96 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7322,(R u1 Z3 1)⟩,⟨Z758,(R (R Z4785 u72 72) u86 86),Z758,Z758⟩,⟨(R Z1893 u38 38),(R Z5438 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6448,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3849,(R Z7577 u92 92),(R Z166 u20 20)⟩,⟨Z1239,Z4920,Z1239,Z1239⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5585 u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4152,(R Z7728 u110 110),(R u65 Z441 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5047,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5856,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3247 63),Z6847,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4500,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),Z6092,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,Z7000,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,Z7352,(R u65 Z28 65)⟩,⟨(R u18 Z881 18),(R Z4814 u72 72),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u102 Z1956 102),(R Z5484 u87 87),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2986 u42 42),(R Z6491 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R Z7629 u110 110),(R u1 Z213 1)⟩,⟨Z1285,(R Z4958 u87 87),Z1285,Z1285⟩,⟨(R u44 Z2247 44),Z5649,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3128 63),Z6721,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z486,(R Z4262 u86 86),Z7767,Z486⟩,⟨Z1465,(R (R Z5085 u86 86) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z5872 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z6891,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4638 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5332 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3522,(R Z7078 u110 110),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z7421,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4862 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2009 104),Z5515,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3006,Z6548,Z3006,Z3006⟩⟩,⟨⟨(R Z269 u38 38),(R Z4018 u72 72),(R Z7649 u92 92),(R Z269 u38 38)⟩,⟨(R u18 Z1306 18),Z4978,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2303,Z5703,Z2303,Z2303⟩,⟨Z3188,Z6769,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R Z4322 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1499 u95 95),Z5111,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5992,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3326,Z6935,Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z4710 u120 120),Z702,Z702⟩,⟨Z1809,(R Z5362 u86 86),Z1809,Z1809⟩,⟨(R Z2778 u38 38),Z6256,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,(R Z7115 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7449 u110 110),(R u1 Z104 1)⟩,⟨Z1084,(R Z4899 u72 72),Z1084,Z1084⟩,⟨(R Z2108 u42 42),Z5562,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,Z4076,(R (R Z7684 u92 92) u110 110),Z354⟩,⟨Z1349,Z5015,Z1349,Z1349⟩,⟨(R Z2372 u38 38),Z5782,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3221,(R (R Z6825 u92 92) u110 110),Z3221,Z3221⟩⟩,⟨⟨Z567,(R Z4410 u120 120),Z567,Z567⟩,⟨(R u96 Z1530 96),Z5155,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2621 113),Z6040,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z6974 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R Z4739 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1838 44),(R Z5410 u86 86),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2880 u40 40),Z6328,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3613,(R Z7148 u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3680,Z7330,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z4794 u72 72) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5449 u87 87),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),(R Z6456 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3859,Z7585,(R u84 Z177 84)⟩,⟨(R Z1257 u17 17),(R Z4940 u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u44 Z2192 44),Z5597,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3093,(R Z6696 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z7732,(R u65 Z450 65)⟩,⟨Z1397,(R Z5051 u120 120),Z1397,Z1397⟩,⟨(R u49 Z2514 49),(R Z5860 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z6855,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5315 u86 86) u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),Z6108,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,(R Z7033 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7359,(R u65 Z34 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4821 u72 72),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5496 u87 87) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2990 u42 42),Z6500,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7633 u92 92),(R u65 Z227 65)⟩,⟨(R u18 Z1290 18),(R (R Z4963 u87 87) u120 120),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2251 44),Z5668,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3151 127),(R Z6727 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z496,(R Z4282 u86 86),Z7794,Z496⟩,⟨Z1471,(R Z5090 u87 87),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z5942,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z6897 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z680,Z4680,Z680,Z680⟩,⟨Z1783,(R (R Z5337 u86 86) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6155 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R Z7425 u92 92),(R u65 Z68 65)⟩,⟨Z1038,(R Z4866 u72 72),Z1038,Z1038⟩,⟨Z2029,Z5524,Z2029,Z2029⟩,⟨(R u106 Z3010 106),Z6560,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4038 u72 72) u120 120),(R Z7657 u92 92),(R u102 Z291 102)⟩,⟨Z1321,Z4987,Z1321,Z1321⟩,⟨Z2339,Z5762,Z2339,Z2339⟩,⟨Z3198,Z6783,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),(R Z4350 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z5117,Z1507,Z1507⟩,⟨(R u113 Z2570 113),Z6000,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z6943,Z3352,Z3352⟩⟩,⟨⟨Z709,Z4718,Z709,Z709⟩,⟨Z1815,(R (R Z5379 u86 86) u120 120),Z1815,Z1815⟩,⟨Z2806,Z6272,Z2806,Z2806⟩,⟨Z3581,Z7119,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,Z7458,(R u65 Z118 65)⟩,⟨(R u18 Z1094 18),(R Z4905 u86 86),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u106 Z2115 106),Z5573,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),(R Z6615 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4108,Z7688,(R (R Z377 u24 24) u40 40)⟩,⟨Z1356,Z5019,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5786 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u110 110),Z6829,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨(R u96 Z1539 96),Z5178,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2632 113),(R Z6055 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R Z6980 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4748 u72 72) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),(R Z5414 u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6344,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3635,(R Z7168 u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7335 u92 92),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4798 u72 72) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1906 102),(R Z5453 u87 87),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),(R Z6464 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3866,Z7595,(R Z189 u72 72)⟩,⟨Z1264,(R Z4947 u86 86),Z1264,Z1264⟩,⟨Z2229,Z5616,Z2229,Z2229⟩,⟨(R Z3119 u92 92),Z6704,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z460,Z4182,Z7739,Z460⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5055 u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u113 Z2525 113),Z5864,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z6880 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4576,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5322 u86 86) u87 87),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2689 84),(R Z6121 u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3496,Z7055,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3745,Z7364,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4825 u72 72),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1977,(R Z5501 u87 87),Z1977,Z1977⟩,⟨Z2995,(R Z6519 u110 110),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z238 65),(R Z3974 u72 72),(R (R Z7639 u92 92) u110 110),(R u65 Z238 65)⟩,⟨(R u18 Z1296 18),Z4967,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2261 44),Z5683,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3162 127),Z6733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4298 u86 86),Z7816,(R u106 Z501 106)⟩,⟨Z1481,(R Z5098 u87 87),Z1481,Z1481⟩,⟨(R u49 Z2542 49),Z5960,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6917,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z689,Z4690,Z689,Z689⟩,⟨Z1788,(R (R Z5349 u86 86) u120 120),Z1788,Z1788⟩,⟨Z2750,Z6163,Z2750,Z2750⟩,⟨Z3543,Z7104,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R Z7431 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4890 u72 72),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5530,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3019 63),Z6568,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4050,(R (R Z7663 u92 92) u110 110),(R u15 Z305 15)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4992,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2345 u110 110),Z5774,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3202,(R Z6806 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z545 79),(R Z4362 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1517,Z5132,Z1517,Z1517⟩,⟨(R Z2593 u82 82),Z6019,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,Z6960,Z3372,Z3372⟩⟩,⟨⟨(R Z719 u110 110),(R Z4726 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1821,(R (R Z5394 u86 86) u120 120),Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z6292,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3587,Z7126,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,Z7486,(R u65 Z129 65)⟩,⟨Z1141,Z4909,Z1141,Z1141⟩,⟨(R u106 Z2170 106),Z5577,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3063 127),Z6623,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4118,Z7695,(R u1 Z408 1)⟩,⟨Z1363,(R Z5033 u120 120),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),Z6836,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z584 44),Z4456,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5182,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6067,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z6989,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4753 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1857 104),(R Z5418 u87 87),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2917 49),Z6411,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3642,Z7294,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7344,(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4807 u72 72) u87 87),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1923,(R (R Z5470 u87 87) u120 120),Z1923,Z1923⟩,⟨Z2976,(R Z6483 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z206 1),Z3875,Z7609,(R u1 Z206 1)⟩,⟨Z1273,(R Z4951 u86 86),Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z5643,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6713,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4254 u86 86) u87 87),(R Z7763 u110 110),(R Z482 u42 42)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5078 u86 86),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2529 113),Z5868,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z6886,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4584,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5326 u86 86) u87 87),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2706 49),Z6131,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7412,(R u1 Z42 1)⟩,⟨(R Z969 u87 87),(R Z4839 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2002 u40 40),(R Z5505 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,Z6536,Z3002,Z3002⟩⟩,⟨⟨Z249,(R Z3994 u72 72),(R Z7643 u92 92),Z249⟩,⟨(R u18 Z1302 18),Z4974,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z5699 u120 120),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3166 127),Z6738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4308 u86 86),(R Z7850 u110 110),(R u106 Z505 106)⟩,⟨(R Z1494 u95 95),Z5105,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2546 49),Z5980,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z6923,Z3320,Z3320⟩⟩,⟨⟨Z693,(R Z4698 u120 120),Z693,Z693⟩,⟨Z1797,(R Z5358 u86 86),Z1797,Z1797⟩,⟨Z2764,Z6244,Z2764,Z2764⟩,⟨Z3564,(R Z7108 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R Z7440 u110 110),(R u1 Z100 1)⟩,⟨(R Z1075 u87 87),(R Z4894 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2099,Z5547,Z2099,Z2099⟩,⟨(R u63 Z3031 63),Z6580,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4062 u87 87),(R (R Z7674 u92 92) u110 110),(R u15 Z320 15)⟩,⟨Z1341,Z4998,Z1341,Z1341⟩,⟨Z2358,Z5778,Z2358,Z2358⟩,⟨Z3212,(R Z6818 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z556 79),Z4400,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1524 u32 32),Z5151,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u49 Z2597 49),Z6028,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z6970,Z3380,Z3380⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4735 u72 72) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1828,(R Z5406 u86 86),Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z6312,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3594,Z7134,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3832,(R Z7569 u92 92),Z159⟩,⟨(R Z1154 u24 24),Z4916,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5581 u120 120),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3075,(R Z6660 u110 110),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),Z4134,(R Z7708 u110 110),(R u1 Z426 1)⟩,⟨Z1382,Z5043,Z1382,Z1382⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨(R u63 Z3239 63),Z6840,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4474,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5187 u120 120),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2658,Z6080,Z2658,Z2658⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),(R Z4764 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5427 u87 87),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R Z6435 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3649,Z7298,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7324,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R (R Z4787 u72 72) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R Z5439 u87 87),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6452 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3854,Z7578,(R Z167 u20 20)⟩,⟨Z1242,(R (R Z4937 u86 86) u87 87),Z1242,Z1242⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5586,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u44 Z3087 44),Z6672,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R Z7729 u110 110),(R u65 Z446 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5048 u120 120),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2509 49),(R Z5857 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6852 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4502 u120 120),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u20 20),Z6095,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7353,(R u65 Z29 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z4816 u72 72),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u102 Z1957 102),(R Z5486 u87 87),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2987,(R Z6492 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z221 65),Z3880,Z7630,(R u65 Z221 65)⟩,⟨Z1286,(R Z4960 u87 87),Z1286,Z1286⟩,⟨(R u44 Z2248 44),(R Z5650 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3136 63),Z6722,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4266 u86 86),Z7768,(R u106 Z489 106)⟩,⟨Z1468,(R Z5086 u86 86),Z1468,Z1468⟩,⟨(R u113 Z2534 113),Z5890,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z6892,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,Z4646,Z669,Z669⟩,⟨Z1765,(R Z5334 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6140,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,Z7080,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7422,(R u65 Z63 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4863 u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2010 104),Z5517,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3007 106),(R Z6555 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4026 u72 72),(R Z7650 u92 92),(R Z270 u38 38)⟩,⟨(R u18 Z1308 18),Z4979,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2304,Z5704,Z2304,Z2304⟩,⟨Z3194,Z6780,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4330 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R Z5112 u120 120),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5995,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3327,Z6936,Z3327,Z3327⟩⟩,⟨⟨Z703,(R Z4712 u120 120),Z703,Z703⟩,⟨Z1812,(R Z5374 u86 86),Z1812,Z1812⟩,⟨(R u102 Z2787 102),Z6260,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3577,(R Z7116 u92 92),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7450,(R u65 Z115 65)⟩,⟨Z1085,(R Z4900 u72 72),Z1085,Z1085⟩,⟨(R u106 Z2110 106),(R Z5563 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,Z4098,(R Z7685 u92 92),Z364⟩,⟨Z1350,Z5016,Z1350,Z1350⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5783 u120 120),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3224 u110 110),(R Z6826 u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u44 Z569 44),Z4418,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1532,Z5156,Z1532,Z1532⟩,⟨(R u113 Z2622 113),Z6043,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z6976 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),(R Z4745 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1845 104),(R Z5411 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2881 u24 24),(R Z6335 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3620,Z7149,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7331,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R Z4795 u72 72) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R Z5450 u87 87),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),(R Z6459 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3860,Z7586,(R u84 Z181 84)⟩,⟨(R Z1259 u17 17),(R Z4942 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2197 44),Z5611,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3099,(R Z6699 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),Z4174,Z7733,(R u65 Z452 65)⟩,⟨Z1398,Z5052,Z1398,Z1398⟩,⟨(R u49 Z2515 49),(R Z5861 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z6862,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4566,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5317 u86 86) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2683 84),Z6112,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3491,Z7034,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7360,Z35⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4822 u72 72),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5497 u87 87),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2991 u42 42),Z6504,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7634 u92 92),(R u65 Z232 65)⟩,⟨Z1291,(R Z4964 u87 87),Z1291,Z1291⟩,⟨(R u44 Z2252 44),(R Z5669 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3152 127),Z6728,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z497,(R Z4290 u86 86),Z7795,Z497⟩,⟨Z1478,(R Z5092 u87 87),Z1478,Z1478⟩,⟨(R u113 Z2538 113),Z5955,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6898,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z682,(R Z4682 u120 120),Z682,Z682⟩,⟨Z1785,(R Z5338 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2743 113),(R Z6156 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,Z7098,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R Z7426 u92 92),(R u65 Z70 65)⟩,⟨(R Z1046 u17 17),(R Z4867 u72 72),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5527,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u106 Z3011 106),Z6563,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4042 u72 72),(R Z7658 u92 92),(R (R Z294 u72 72) u86 86)⟩,⟨Z1324,(R Z4988 u120 120),Z1324,Z1324⟩,⟨(R Z2342 u110 110),Z5763,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3199,Z6784,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z539 79),(R Z4354 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1508,Z5123,Z1508,Z1508⟩,⟨(R u113 Z2572 113),Z6007,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,Z6944,Z3353,Z3353⟩⟩,⟨⟨Z711,Z4720,Z711,Z711⟩,⟨Z1817,(R Z5380 u86 86),Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R Z6280 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3582,Z7120,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7459,(R u65 Z126 65)⟩,⟨(R u18 Z1095 18),(R Z4906 u87 87),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u106 Z2116 106),(R Z5574 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),(R Z6616 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4110 u120 120),Z7691,(R (R Z378 u24 24) u40 40)⟩,⟨Z1357,Z5020,Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5787 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u110 110),Z6830,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u44 Z580 44),Z4430,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u96 Z1542 96),Z5179,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2633 113),(R Z6056 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z6981 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R Z4749 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),(R (R Z5415 u86 86) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6347,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3637,(R Z7169 u110 110),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R (R Z7339 u92 92) u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R Z4799 u72 72) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1907 102),(R Z5467 u87 87),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2961,(R Z6472 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z194,Z3868,Z7596,Z194⟩,⟨Z1265,(R Z4948 u86 86),Z1265,Z1265⟩,⟨Z2230,Z5628,Z2230,Z2230⟩,⟨(R (R Z3120 u92 92) u108 108),Z6708,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z470,Z4184,Z7740,Z470⟩,⟨(R (R Z1416 u20 20) u32 32),Z5056,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u113 Z2526 113),Z5865,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z6881,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4578 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u38 38),(R (R Z5323 u86 86) u87 87),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u84 Z2693 84),(R Z6123 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3498,(R Z7056 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7366 u110 110),(R u1 Z39 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4832 u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1989,(R Z5502 u87 87),Z1989,Z1989⟩,⟨(R u106 Z2997 106),(R Z6520 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3978 u72 72),(R Z7640 u92 92),(R u65 Z239 65)⟩,⟨(R u18 Z1297 18),Z4969,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2262 44),Z5694,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3163 127),Z6735,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,(R Z4300 u86 86),Z7817,Z502⟩,⟨Z1482,(R (R Z5099 u87 87) u120 120),Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z5968,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z6920 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨Z1789,(R Z5350 u86 86),Z1789,Z1789⟩,⟨Z2753,Z6164,Z2753,Z2753⟩,⟨Z3553,Z7105,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7432 u92 92),(R u1 Z90 1)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z4891 u72 72) u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5531,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3024 63),Z6571,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4058 u86 86),(R Z7664 u92 92),(R u15 Z308 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4994,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2347,Z5775,Z2347,Z2347⟩,⟨Z3203,Z6808,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R Z4366 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1518,Z5134,Z1518,Z1518⟩,⟨Z2594,Z6020,Z2594,Z2594⟩,⟨Z3375,Z6961,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u110 110),(R Z4728 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1822,(R Z5396 u86 86),Z1822,Z1822⟩,⟨(R u63 Z2824 63),Z6300,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3589,Z7127,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7488,(R u65 Z130 65)⟩,⟨Z1142,Z4911,Z1142,Z1142⟩,⟨(R u106 Z2171 106),(R Z5578 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3068,Z6627,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),Z4120,Z7696,(R u1 Z411 1)⟩,⟨Z1364,Z5034,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5826,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6837,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4458 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5183,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6068,Z2645,Z2645⟩,⟨Z3452,Z6990,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R Z4754 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1860,(R Z5421 u87 87),Z1860,Z1860⟩,⟨(R u49 Z2920 49),Z6412,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3644,(R Z7295 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R Z7349 u110 110),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4809 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5471 u87 87),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2978,(R Z6484 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z207 1),Z3876,Z7611,(R u1 Z207 1)⟩,⟨Z1280,(R Z4952 u87 87),Z1280,Z1280⟩,⟨(R Z2238 u108 108),Z5645,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z6716,Z3124,Z3124⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4255 u86 86) u87 87),(R Z7764 u110 110),(R Z483 u42 42)⟩,⟨Z1447,(R Z5082 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z5869 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6888,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4586,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1750 102),(R Z5327 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2707 49),Z6132,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R Z7070 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3758,Z7413,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4845 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2004 104),(R (R Z5506 u87 87) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3003 106),Z6539,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z258,(R Z3998 u72 72),(R Z7644 u92 92),Z258⟩,⟨(R u18 Z1303 18),Z4975,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5700,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3175,Z6739,Z3175,Z3175⟩⟩,⟨⟨Z506,(R Z4310 u86 86),(R Z7851 u110 110),Z506⟩,⟨(R Z1495 u95 95),Z5107,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2547 49),(R Z5983 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,Z6930,Z3323,Z3323⟩⟩,⟨⟨Z694,Z4702,Z694,Z694⟩,⟨Z1799,(R Z5359 u86 86),Z1799,Z1799⟩,⟨Z2766,(R Z6248 u92 92),Z2766,Z2766⟩,⟨Z3566,(R Z7109 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,Z7441,(R u1 Z101 1)⟩,⟨(R u18 Z1081 18),(R Z4896 u72 72),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z2104 u42 42),(R Z5548 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6588 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4064 u87 87),(R Z7676 u92 92),(R u79 Z341 79)⟩,⟨Z1343,(R Z4999 u120 120),Z1343,Z1343⟩,⟨Z2364,Z5779,Z2364,Z2364⟩,⟨Z3214,(R Z6819 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),Z4404,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1526 u32 32),Z5152,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2598 49),Z6031,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z6971 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4736 u72 72) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1832 44),(R Z5407 u86 86),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6316,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3595,Z7135,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3842,(R (R Z7574 u92 92) u110 110),(R Z162 u20 20)⟩,⟨Z1235,Z4917,Z1235,Z1235⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5582,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u44 Z3079 44),Z6663,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,Z7709,(R u65 Z434 65)⟩,⟨Z1383,(R Z5044 u120 120),Z1383,Z1383⟩,⟨(R u44 Z2466 44),Z5834,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3241 63),(R Z6844 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4482,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z5188,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨Z2664,(R Z6087 u110 110),Z2664,Z2664⟩,⟨Z3460,(R Z6997 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,(R (R Z5428 u87 87) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2929 49),(R Z6436 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3651,Z7305,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7326,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R (R Z4791 u72 72) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R (R Z5440 u87 87) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6453 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3855,Z7579,(R u84 Z175 84)⟩,⟨Z1248,(R Z4938 u86 86),Z1248,Z1248⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨(R u44 Z3090 44),(R Z6692 u110 110),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,Z7730,(R u65 Z447 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5049,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2510 49),Z5858,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z6853,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5313 u86 86) u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u20 20),Z6099,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,Z7007,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7354,(R u65 Z31 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z4818 u72 72),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u102 Z1960 102),(R Z5487 u87 87),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2988 u42 42),Z6495,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,Z7631,(R u65 Z225 65)⟩,⟨Z1287,(R Z4961 u87 87),Z1287,Z1287⟩,⟨(R u44 Z2249 44),Z5652,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3137 63),Z6723,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4274 u86 86),(R Z7791 u110 110),(R u106 Z492 106)⟩,⟨Z1469,(R Z5087 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2535 113),Z5914,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6893,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨Z1774,(R Z5335 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2733 113),Z6147,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R Z7095 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7423 u92 92),(R u65 Z65 65)⟩,⟨Z1023,(R Z4864 u72 72),Z1023,Z1023⟩,⟨(R u104 Z2013 104),(R Z5518 u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z3008 106),(R Z6556 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4030 u72 72),(R Z7651 u92 92),(R Z272 u38 38)⟩,⟨Z1311,Z4981,Z1311,Z1311⟩,⟨Z2318,(R Z5705 u120 120),Z2318,Z2318⟩,⟨Z3196,(R Z6781 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),(R Z4346 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1505,Z5113,Z1505,Z1505⟩,⟨(R u113 Z2568 113),Z5996,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4714,Z705,Z705⟩,⟨Z1813,(R Z5376 u86 86),Z1813,Z1813⟩,⟨(R u102 Z2796 102),Z6263,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3578,(R Z7117 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,Z7451,(R u65 Z116 65)⟩,⟨Z1086,(R (R Z4901 u72 72) u120 120),Z1086,Z1086⟩,⟨(R u106 Z2112 106),Z5565,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4100,(R Z7686 u92 92),(R Z374 u24 24)⟩,⟨Z1351,Z5017,Z1351,Z1351⟩,⟨(R (R Z2374 u38 38) u42 42),Z5784,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3225,(R Z6827 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z573,Z4419,Z573,Z573⟩,⟨Z1536,Z5168,Z1536,Z1536⟩,⟨(R u113 Z2623 113),Z6051,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R (R Z6978 u92 92) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z737 15),(R Z4746 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1847,(R (R Z5412 u86 86) u120 120),Z1847,Z1847⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6336 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3632,Z7151,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7332 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1901 102),(R (R Z5451 u87 87) u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z6460 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3861,Z7587,(R u84 Z183 84)⟩,⟨(R Z1260 u17 17),(R Z4944 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2198 44),Z5613,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3108,(R Z6700 u110 110),Z3108,Z3108⟩⟩,⟨⟨Z455,Z4176,(R Z7737 u110 110),Z455⟩,⟨Z1404,Z5053,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z5862,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z6878 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4568,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,(R (R Z5319 u86 86) u87 87),Z1712,Z1712⟩,⟨Z2687,Z6119,Z2687,Z2687⟩,⟨Z3493,Z7035,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7361,(R u1 Z36 1)⟩,⟨Z917,(R (R Z4823 u72 72) u120 120),Z917,Z917⟩,⟨(R u102 Z1969 102),(R Z5498 u87 87),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2992,Z6511,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7635 u92 92),(R u65 Z233 65)⟩,⟨Z1292,(R Z4965 u87 87),Z1292,Z1292⟩,⟨(R u44 Z2259 44),Z5670,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3153 127),Z6729,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4292 u86 86),Z7796,(R u106 Z498 106)⟩,⟨Z1479,(R Z5096 u87 87),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z5956,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z6899,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z686,Z4686,Z686,Z686⟩,⟨Z1786,(R Z5339 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2744 113),Z6159,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z7099,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3771,(R Z7428 u92 92),(R Z87 u82 82)⟩,⟨(R Z1048 u17 17),(R Z4879 u72 72),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5528,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3013,Z6564,Z3013,Z3013⟩⟩,⟨⟨Z300,(R Z4044 u72 72),(R Z7659 u92 92),Z300⟩,⟨Z1333,Z4989,Z1333,Z1333⟩,⟨(R Z2343 u110 110),Z5764,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3200,Z6790,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z543 79),(R Z4356 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1509,Z5125,Z1509,Z1509⟩,⟨(R u113 Z2573 113),Z6008,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z6945,Z3357,Z3357⟩⟩,⟨⟨Z714,(R Z4722 u120 120),Z714,Z714⟩,⟨Z1818,(R Z5381 u86 86),Z1818,Z1818⟩,⟨(R u63 Z2811 63),Z6283,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R Z7124 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7484 u110 110),(R u65 Z127 65)⟩,⟨Z1096,Z4907,Z1096,Z1096⟩,⟨(R u106 Z2119 106),Z5575,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4111 u120 120),(R Z7693 u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1361,Z5030,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5788,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u110 110),Z6831,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u44 Z581 44),Z4446,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1551 u86 86),(R Z5180 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2634 113),Z6063,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z6982,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R Z4750 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,(R (R Z5416 u86 86) u120 120),Z1854,Z1854⟩,⟨Z2912,(R Z6404 u92 92),Z2912,Z2912⟩,⟨Z3639,Z7170,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7341 u92 92),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4801 u72 72) u87 87),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1911,(R Z5468 u87 87),Z1911,Z1911⟩,⟨Z2965,(R (R Z6477 u92 92) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z3873,Z7603,(R u1 Z200 1)⟩,⟨Z1267,(R (R Z4949 u86 86) u120 120),Z1267,Z1267⟩,⟨Z2235,Z5639,Z2235,Z2235⟩,⟨(R (R Z3121 u92 92) u108 108),Z6711,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z471,Z4186,Z7756,Z471⟩,⟨(R Z1418 u20 20),(R (R Z5073 u86 86) u87 87),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2527 113),(R Z5866 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z6882,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4579 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u42 42),(R (R (R Z5324 u86 86) u87 87) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2694 u120 120),(R Z6124 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3501,Z7057,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,Z7397,(R u1 Z40 1)⟩,⟨(R u84 Z951 84),(R Z4834 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1990,(R (R Z5503 u87 87) u120 120),Z1990,Z1990⟩,⟨Z2998,Z6524,Z2998,Z2998⟩⟩,⟨⟨Z244,(R (R Z3986 u72 72) u86 86),(R Z7641 u92 92),Z244⟩,⟨Z1298,Z4971,Z1298,Z1298⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5697,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3164 127),(R Z6736 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4302 u86 86) u120 120),Z7842,(R u106 Z503 106)⟩,⟨Z1490,(R Z5100 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z5971,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨Z691,Z4694,Z691,Z691⟩,⟨Z1791,(R Z5353 u86 86),Z1791,Z1791⟩,⟨Z2755,Z6168,Z2755,Z2755⟩,⟨Z3559,Z7106,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7433 u92 92),(R u1 Z91 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4892 u72 72),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4059 u86 86),(R Z7665 u92 92),(R u15 Z309 15)⟩,⟨(R Z1339 u82 82),Z4996,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2351,(R Z5776 u120 120),Z2351,Z2351⟩,⟨Z3208,Z6816,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),Z4370,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,Z5136,Z1519,Z1519⟩,⟨(R u49 Z2595 49),Z6023,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,Z6968,Z3376,Z3376⟩⟩,⟨⟨(R Z721 u110 110),Z4730,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u44 Z1826 44),(R Z5404 u86 86),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u63 Z2826 63),(R Z6304 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3591,Z7128,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7567 u92 92),Z139⟩,⟨(R Z1151 u24 24),Z4913,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2172 106),Z5579,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z4126 u86 86),(R Z7701 u110 110),(R u1 Z414 1)⟩,⟨Z1366,Z5035,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z6838,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z593,Z4466,Z593,Z593⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5184 u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2647,Z6071,Z2647,Z2647⟩,⟨Z3455,Z6991,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1863 104),(R Z5423 u87 87),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3645,Z7296,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,Z7350,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4811 u72 72) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5472 u87 87),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2980,(R Z6487 u92 92),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z211 1),Z3877,Z7622,(R u1 Z211 1)⟩,⟨Z1282,(R Z4953 u87 87),Z1282,Z1282⟩,⟨(R Z2240 u108 108),Z5646,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6719 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4258 u86 86),(R Z7765 u110 110),(R Z484 u42 42)⟩,⟨Z1452,(R Z5083 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z5870 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z6889 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4588,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1753 106),(R Z5328 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2719 49),Z6135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z7071,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7419 u110 110),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4847 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2006 104),(R (R Z5507 u87 87) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3004,Z6540,Z3004,Z3004⟩⟩,⟨⟨Z259,(R Z4002 u72 72),(R Z7646 u92 92),Z259⟩,⟨Z1304,(R Z4976 u120 120),Z1304,Z1304⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3177,(R Z6744 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4314 u87 87),Z7852,Z512⟩,⟨(R Z1496 u95 95),Z5109,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5984 u92 92),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3324,Z6933,Z3324,Z3324⟩⟩,⟨⟨Z695,Z4704,Z695,Z695⟩,⟨Z1800,(R (R Z5360 u86 86) u120 120),Z1800,Z1800⟩,⟨Z2768,Z6252,Z2768,Z2768⟩,⟨Z3572,(R Z7110 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,Z7442,(R u1 Z102 1)⟩,⟨(R u18 Z1082 18),(R Z4897 u72 72),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2105 u42 42),Z5550,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),Z6591,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4070,(R (R Z7682 u92 92) u110 110),(R u79 Z344 79)⟩,⟨Z1344,Z5000,Z1344,Z1344⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5780 u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3216,(R Z6820 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z562,Z4406,Z562,Z562⟩,⟨(R u96 Z1527 96),Z5153,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2609 49),Z6032,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R Z6972 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z730 15),(R Z4737 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1833 44),(R Z5408 u86 86),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2860,Z6319,Z2860,Z2860⟩,⟨Z3596,Z7142,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,(R Z7575 u92 92),(R Z164 u20 20)⟩,⟨Z1236,(R Z4918 u120 120),Z1236,Z1236⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5583,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u44 Z3081 44),Z6664,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R Z7719 u110 110),(R u65 Z437 65)⟩,⟨Z1387,Z5045,Z1387,Z1387⟩,⟨(R u44 Z2467 44),Z5853,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3242 63),Z6845,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4492,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5189,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6088 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,Z6998,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z753 79),(R Z4767 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R Z5429 u87 87),Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6440,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3661,(R Z7320 u92 92),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z7328 u110 110),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R (R Z4793 u72 72) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5441 u87 87),Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z6455 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z176,Z3858,(R Z7584 u110 110),Z176⟩,⟨Z1254,(R Z4939 u86 86),Z1254,Z1254⟩,⟨(R u44 Z2191 44),Z5594,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3091 44),(R Z6695 u110 110),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4170,Z7731,(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),Z5050,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2511 49),Z5859,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6854,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4510,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5314 u86 86) u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,Z6100,Z2681,Z2681⟩,⟨Z3488,(R Z7032 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7358 u110 110),(R u65 Z32 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z4820 u72 72),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5495 u87 87),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2989 u42 42),Z6496,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,Z7632,(R u65 Z226 65)⟩,⟨Z1288,(R Z4962 u87 87),Z1288,Z1288⟩,⟨(R u44 Z2250 44),Z5666,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3140 63),Z6725,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4276 u86 86),(R Z7792 u110 110),(R u106 Z495 106)⟩,⟨Z1470,(R Z5088 u87 87),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z5938 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z6895,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z676,Z4678,Z676,Z676⟩,⟨Z1782,(R Z5336 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2738 113),Z6148,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,Z7096,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7424 u92 92),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z4865 u72 72) u120 120),Z1025,Z1025⟩,⟨Z2015,Z5522,Z2015,Z2015⟩,⟨Z3009,Z6559,Z3009,Z3009⟩⟩,⟨⟨(R u102 Z282 102),(R Z4034 u72 72),(R Z7652 u92 92),(R u102 Z282 102)⟩,⟨Z1320,Z4985,Z1320,Z1320⟩,⟨Z2319,Z5707,Z2319,Z2319⟩,⟨Z3197,Z6782,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z524 15),(R Z4348 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,Z5114,Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z5999,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z6942 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z708,Z4716,Z708,Z708⟩,⟨Z1814,(R Z5378 u86 86),Z1814,Z1814⟩,⟨(R (R Z2801 u86 86) u120 120),Z6264,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3579,Z7118,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,Z7452,(R u65 Z117 65)⟩,⟨(R u18 Z1093 18),(R Z4903 u72 72),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u106 Z2113 106),Z5572,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),Z6607,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4104,(R Z7687 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1355,(R Z5018 u120 120),Z1355,Z1355⟩,⟨Z2401,Z5785,Z2401,Z2401⟩,⟨(R Z3226 u110 110),(R Z6828 u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u44 Z574 44),Z4420,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u96 Z1538 96),Z5170,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2624 113),Z6052,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z6979 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z738 15),(R Z4747 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1848,(R Z5413 u86 86),Z1848,Z1848⟩,⟨(R (R Z2883 u24 24) u40 40),Z6340,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3633,(R Z7167 u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3688,(R Z7333 u92 92),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z785 79),(R (R Z4797 u72 72) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1905 102),(R Z5452 u87 87),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R Z6463 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3864,Z7594,(R u84 Z187 84)⟩,⟨Z1262,(R Z4946 u86 86),Z1262,Z1262⟩,⟨Z2215,(R Z5614 u120 120),Z2215,Z2215⟩,⟨(R Z3118 u108 108),Z6703,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z459,(R Z4178 u120 120),Z7738,Z459⟩,⟨Z1410,(R Z5054 u120 120),Z1410,Z1410⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5863 u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3255 127),(R Z6879 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4574,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5321 u86 86) u87 87),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u84 Z2688 84),Z6120,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,Z7036,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,Z7362,(R u1 Z37 1)⟩,⟨Z935,(R Z4824 u72 72),Z935,Z935⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5499 u87 87),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u106 Z2994 106),Z6512,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3911 u86 86),(R Z7637 u92 92),(R u65 Z237 65)⟩,⟨(R u18 Z1293 18),Z4966,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2260 44),Z5671,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3154 127),Z6730,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4294 u86 86),(R Z7813 u110 110),(R u106 Z500 106)⟩,⟨Z1480,(R Z5097 u87 87),Z1480,Z1480⟩,⟨Z2541,Z5959,Z2541,Z2541⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6900,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨Z1787,(R Z5348 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2745 113),Z6160,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z7103 u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7430 u92 92) u110 110),Z88⟩,⟨Z1069,(R Z4881 u72 72),Z1069,Z1069⟩,⟨(R u104 Z2061 104),(R Z5529 u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),(R Z4046 u72 72),(R Z7661 u92 92),(R u15 Z302 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4990,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2344 u110 110),Z5766,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3201,Z6791,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4358 u87 87) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1510,Z5128,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6016 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R Z6959 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z718,(R Z4724 u120 120),Z718,Z718⟩,⟨(R u44 Z1820 44),(R Z5393 u86 86),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u63 Z2814 63),Z6288,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3586,Z7125,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R Z7485 u110 110),(R u65 Z128 65)⟩,⟨(R Z1100 u24 24),Z4908,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2135,Z5576,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4116,Z7694,Z406⟩,⟨Z1362,Z5032,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6835 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4448,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5181,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6064,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,(R Z6988 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4752 u72 72) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1856 104),(R Z5417 u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2914 49),Z6408,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3641,Z7172,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7343,(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R (R Z4803 u72 72) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1913,(R Z5469 u87 87),Z1913,Z1913⟩,⟨Z2972,(R (R Z6480 u92 92) u110 110),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z201 1),Z3874,Z7604,(R u1 Z201 1)⟩,⟨Z1268,(R Z4950 u86 86),Z1268,Z1268⟩,⟨(R Z2236 u108 108),Z5641,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6712,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z481 u42 42),Z4188,Z7757,(R Z481 u42 42)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5074 u86 86),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u113 Z2528 113),(R Z5867 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6883,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4582,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5325 u86 86) u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,Z6128,Z2700,Z2700⟩,⟨Z3503,Z7058,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3749,(R Z7411 u92 92),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 Z952 84),(R Z4836 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2001 u40 40),(R Z5504 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3001 106),Z6535,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z247,(R (R Z3990 u72 72) u87 87),(R Z7642 u92 92),Z247⟩,⟨(R u18 Z1299 18),Z4973,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5698,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3165 127),Z6737,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4306 u86 86),(R Z7849 u110 110),(R u106 Z504 106)⟩,⟨Z1491,Z5103,Z1491,Z1491⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5979,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨Z1796,(R Z5357 u86 86),Z1796,Z1796⟩,⟨Z2757,Z6236,Z2757,Z2757⟩,⟨Z3563,(R Z7107 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,Z7434,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z4893 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2096,Z5546,Z2096,Z2096⟩,⟨(R u63 Z3030 63),Z6579,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4060 u86 86),(R Z7666 u92 92),(R u15 Z314 15)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4997,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2352,Z5777,Z2352,Z2352⟩,⟨Z3210,Z6817,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4374,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,Z5149,Z1520,Z1520⟩,⟨(R u49 Z2596 49),Z6027,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z6969,Z3378,Z3378⟩⟩,⟨⟨(R Z722 u110 110),(R Z4733 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u44 Z1827 44),(R (R Z5405 u86 86) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z2846 127),Z6311,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3593,(R Z7133 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7568 u92 92),Z141⟩,⟨(R Z1153 u24 24),Z4915,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2182 106),Z5580,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u44 Z3074 44),(R Z6659 u110 110),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4130 u87 87),Z7702,(R u1 Z415 1)⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5832 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6839,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5185,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2652,Z6079,Z2652,Z2652⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R Z4763 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1868 u108 108),(R Z5426 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2926 49),Z6428,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3647,Z7297,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,Z7351,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4813 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5483 u87 87),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2983,(R Z6488 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z212 1),Z3878,(R Z7627 u110 110),(R u1 Z212 1)⟩,⟨Z1283,(R Z4954 u87 87),Z1283,Z1283⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6720,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4259 u86 86),Z7766,(R Z485 u42 42)⟩,⟨Z1464,(R Z5084 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z5871,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z6890,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4634,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5330 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2727 113),Z6136,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,Z7072,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3761,Z7420,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z1006 84),(R Z4848 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2007 104),(R Z5508 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3005 106),Z6547,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z261,(R Z4010 u72 72),(R (R Z7648 u92 92) u110 110),Z261⟩,⟨(R u18 Z1305 18),Z4977,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2300,(R Z5702 u120 120),Z2300,Z2300⟩,⟨Z3185,Z6746,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z513 15),(R Z4318 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1497 u95 95),Z5110,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2549 49),Z5991,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6934 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z697,Z4708,Z697,Z697⟩,⟨Z1808,(R Z5361 u86 86),Z1808,Z1808⟩,⟨(R Z2776 u38 38),Z6255,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3574,(R (R Z7114 u92 92) u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,Z7444,(R u1 Z103 1)⟩,⟨(R u18 Z1083 18),(R (R Z4898 u72 72) u120 120),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z2107 u42 42),Z5561,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3042,Z6592,Z3042,Z3042⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4074,(R (R Z7683 u92 92) u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1345,Z5001,Z1345,Z1345⟩,⟨(R (R Z2370 u38 38) u42 42),Z5781,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3218,(R Z6821 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z565,Z4408,Z565,Z565⟩,⟨(R u96 Z1529 96),(R Z5154 u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2610 49),Z6039,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z6973 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z731 15),(R Z4738 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R (R Z5409 u86 86) u120 120),Z1834,Z1834⟩,⟨Z2870,Z6320,Z2870,Z2870⟩,⟨Z3602,Z7143,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3848,(R Z7576 u92 92),(R Z165 u20 20)⟩,⟨Z1238,Z4919,Z1238,Z1238⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5584 u120 120),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u44 Z3085 44),Z6667,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4150,(R Z7727 u110 110),(R u65 Z440 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5046,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2478 u40 40),Z5855,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3244 63),Z6846,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4498,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),Z6091,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3463,Z6999,Z3463,Z3463⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4784 u72 72) u86 86) u87 87),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1892 u38 38),(R Z5430 u87 87),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6444,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3663,Z7321,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39013 ok39013)
