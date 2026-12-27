import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s19019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135009369000722456) (lf 90117) (lf 90117)) (node (lf 96218744414351) (lf 765688908842614796) (lf 96218744414351) (lf 96218744414351)) (node (lf 991317) (lf 1098955282677432332) (lf 991317) (lf 991317)) (lf 1958111)) (node (node (lf 13624500363) (lf 9298167905236374257692) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023577) (lf 1004411579695415334) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 7231925411090868355114) (lf 1990885) (lf 1990885)) (lf 3506491)) (node (node (lf 14429642887) (lf 1135026961187029036) (lf 14429642887) (lf 14429642887)) (node (lf 118211393151111) (lf 1099000917242314812) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429734148749317144620) (lf 9003074085033454960744) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506559)) (node (node (lf 15100813469) (lf 8265105228598277226574) (lf 15100813469) (lf 15100813469)) (node (lf 118211795902611) (lf 7305541231908302716936) (lf 118211795902611) (lf 118211795902611)) (lf 8121131113) (lf 837748703044780048))) (node (node (node (lf 872488965) (lf 1008923970718318616) (lf 872488965) (lf 872488965)) (node (lf 7583686673) (lf 945832893937762316) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956933029675162) (lf 8707908114877520871436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371)) (node (node (lf 9731956875) (lf 819747498674798632) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 945860936517435434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 8560181056392919564330) (lf 16443580645) (lf 16443580645)) (lf 3244363)) (node (node (lf 14698111123) (lf 8265096203806836424750) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 1098986074036666436) (lf 1663051) (lf 1663051)) (lf 8657969261) (lf 1117009268907638868)) (node (node (lf 96218610196615) (lf 9298167936022699835476) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995625029) (lf 8560054936911655288840) (lf 51132995625029) (lf 51132995625029)) (lf 16980599019) (lf 1116971880479064080))) (node (node (node (lf 2617319431) (lf 783712100156801052) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 1004396185324437524) (lf 16308953267) (lf 16308953267)) (node (lf 12839492374438441861148) (lf 1098959680723943444) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3391763)) (node (node (lf 720655664502898824) (lf 1134999473396514856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139100906021021) (lf 107764957872184) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 1044942872669356088) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 103914654638221) (lf 1116992771199991862) (lf 103914654638221) (lf 103914654638221)) (node (lf 1810629) (lf 990902975072010314) (lf 1810629) (lf 1810629)) (lf 112434676557187077582389332) (lf 6198808649475800924176)) (node (node (lf 7046766601) (lf 1004379691844468744) (lf 7046766601) (lf 7046766601)) (node (lf 121510330785989) (lf 8707745983091911983112) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672658288700) (lf 963862685005709336))) (node (node (node (lf 756683911430455428) (lf 9150422815860589019164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 134153036513428) (lf 1004423673115541524) (lf 134153036513428) (lf 134153036513428)) (node (lf 778327) (lf 9002920916466635718676) (lf 778327) (lf 778327)) (lf 3211559)) (node (node (lf 46731190542357) (lf 954868679756480556) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115624304800) (lf 882808887433527356) (lf 106115624304800) (lf 106115624304800)) (node (lf 136355080093864) (lf 8707809062073997606972) (lf 136355080093864) (lf 136355080093864)) (lf 3457393)) (node (node (lf 1269911) (lf 954868681635692608) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 1062970465587028060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980549845) (lf 963849490866208784)) (node (node (lf 128654538793098) (lf 945830694914506760) (lf 128654538793098) (lf 128654538793098)) (node (lf 999917328870719638) (lf 765688906225369100) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056863) (lf 954858784151683096)))) (node (node (node (node (lf 155659) (lf 1008911876090232856) (lf 155659) (lf 155659)) (node (lf 1071961176664260774) (lf 122604942196748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794649) (lf 8707709956493916209164) (lf 794649) (lf 794649)) (lf 8658067569)) (node (node (lf 9887580933094851559428) (lf 837761893560320040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 1062954526560845862) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 882798990016839722) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 1677893641) (lf 136347495825452) (lf 1677893641) (lf 1677893641)) (node (lf 1035945575395639430) (lf 909834883244310596) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980484331) (lf 117660831105048)) (node (node (lf 319523) (lf 8265123242996786741326) (lf 319523) (lf 319523)) (node (lf 120410953375891) (lf 6936642379230459625480) (lf 120410953375891) (lf 120410953375891)) (lf 136905775554793) (lf 9150449830861283524624))) (node (node (node (lf 4630618117) (lf 1008926169741606936) (lf 4630618117) (lf 4630618117)) (node (lf 4362444817) (lf 1044940126306500620) (lf 4362444817) (lf 4362444817)) (node (lf 53332555817045) (lf 9002758786880050085908) (lf 53332555817045) (lf 53332555817045)) (lf 3285391)) (node (node (lf 11745222795) (lf 8043645199630836695080) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 1044940128319766570) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941733) (lf 9003056036550084984874) (lf 1941733) (lf 1941733)) (lf 3227987)) (node (node (lf 1286173) (lf 9150593962542034059310) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 1004413780866187334) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7852679219) (lf 1117015865977405536)) (node (node (lf 100617059360903) (lf 9150593984532266614870) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734814781461) (lf 8560090965708674318344) (lf 46734814781461) (lf 46734814781461)) (lf 16846315707) (lf 837755296490422296))) (node (node (node (lf 10134560903) (lf 954848888547016732) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 860290892853379092) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853205) (lf 7748479269057321205780) (lf 14832853205) (lf 14832853205)) (lf 3277077)) (node (node (lf 82814444134824463330082835) (lf 954858784151683116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1135012671898730652) (lf 120959097602104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 1044956066809086008) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 8117414157133615939732) (lf 8265096210403906191418) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1810573) (lf 1062960569982378058) (lf 1810573) (lf 1810573)) (lf 13724936103172250566740) (lf 702640714223419408)) (node (node (lf 15637749897) (lf 1004393985495842824) (lf 15637749897) (lf 15637749897)) (node (lf 117112149942421) (lf 9003056017858387312648) (lf 117112149942421) (lf 117112149942421)) (lf 139105067180221) (lf 95660598984728))) (node (node (node (lf 92368641532036) (lf 864776897878818844) (lf 92368641532036) (lf 92368641532036)) (node (lf 855784546461073558) (lf 1062972117538930708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827031) (lf 9003001981259928535060) (lf 1827031) (lf 1827031)) (lf 3260715)) (node (node (lf 10182981046451145187332) (lf 1116998268757737516) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 565315) (lf 945860937725395004) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 9003056046445689634876) (lf 7315742763) (lf 7315742763)) (lf 3309941)) (node (node (lf 1237135) (lf 8265123235300205346880) (lf 1237135) (lf 1237135)) (node (lf 15034073232) (lf 1062977062656868447) (lf 15034073232) (lf 15034073232)) (lf 7986798647) (lf 1134986279256424464)) (node (node (lf 3020251149) (lf 1044940126038065160) (lf 3020251149) (lf 3020251149)) (node (lf 712789) (lf 8707628891700623392780) (lf 712789) (lf 712789)) (lf 2105595) (lf 837769590141796376)))) (node (node (node (node (lf 1204357) (lf 1008919572671741976) (lf 1204357) (lf 1204357)) (node (lf 4362461229) (lf 882782499154460684) (lf 4362461229) (lf 4362461229)) (node (lf 1794139) (lf 8707745985290935238668) (lf 1794139) (lf 1794139)) (lf 8657969249)) (node (node (lf 9887652997286160605188) (lf 92366493286440) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 94905178124558541550600218) (lf 1099000915765919782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 7231970447087142141994) (lf 1876069) (lf 1876069)) (lf 3260741)) (node (node (lf 3959660571) (lf 819750797209681966) (lf 3959660571) (lf 3959660571)) (node (lf 4765294601) (lf 990899676537126980) (lf 4765294601) (lf 4765294601)) (lf 7584211047) (lf 95660598984739)) (node (node (lf 1876137) (lf 8043744303011894837332) (lf 1876137) (lf 1876137)) (node (lf 8929188018558074372242) (lf 8707529810309797806088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140754200477940) (lf 8043708236831480463376))) (node (node (node (lf 1122437) (lf 1117015860944044056) (lf 1122437) (lf 1122437)) (node (lf 7583834153) (lf 1062926485121916940) (lf 7583834153) (lf 7583834153)) (node (lf 51133398294557) (lf 7231889370199221420052) (lf 51133398294557) (lf 51133398294557)) (lf 3211529)) (node (node (lf 1140973581) (lf 9298023796645367906344) (lf 1140973581) (lf 1140973581)) (node (lf 35738221912093) (lf 105015306289202) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 8707908135768241799218) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 51131384569869) (lf 7084387493895012302902) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698504331) (lf 1044957722384859206) (lf 14698504331) (lf 14698504331)) (lf 16443662547) (lf 79167790186512)) (node (node (lf 1035927981128999046) (lf 9298167939321234718810) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6241820693) (lf 1044909887320424456) (lf 6241820693) (lf 6241820693)) (lf 9298289549712696230074) (lf 1008892084880637976))) (node (node (node (lf 13355835527) (lf 1134992876326191132) (lf 13355835527) (lf 13355835527)) (node (lf 16443220147) (lf 1004410478975811604) (lf 16443220147) (lf 16443220147)) (node (lf 15101305045) (lf 7305793440084505690132) (lf 15101305045) (lf 15101305045)) (lf 3391773)) (node (node (lf 12013723795) (lf 1135002771930857516) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 127550328922168) (lf 516143) (lf 516143)) (node (lf 8121032745) (lf 7305793462074738245692) (lf 8121032745) (lf 8121032745)) (lf 3342691)) (node (node (lf 778273) (lf 1135009369001164858) (lf 778273) (lf 778273)) (node (lf 15906414733) (lf 990907373118521426) (lf 15906414733) (lf 15906414733)) (lf 16980549875) (lf 7084306408210998558736)) (node (node (lf 90068884478223274941366282) (lf 846751503112175624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470204565) (lf 6936642381429482881036) (lf 134704470204565) (lf 134704470204565)) (lf 139104664527037) (lf 116553870049304))) (node (node (node (lf 5033517067) (lf 954848890426392604) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 860280998456541222) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 765703199876530214) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162419)) (node (node (lf 954848892909928580) (lf 981901273039798316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1614019) (lf 990895278490615868) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 8707809066472044118084) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 8191210140627507527822) (lf 9298167925027583557696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618214931) (lf 1099008064269221996) (lf 50033618214931) (lf 50033618214931)) (lf 16712130743) (lf 8264925050528321617936)) (node (node (lf 59926403964941) (lf 1098953083654496264) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120967255) (lf 8560090967907697573900) (lf 8120967255) (lf 8120967255)) (lf 2105535) (lf 100063074762776)))) (node (node (node (node (lf 1204363) (lf 1008922871206674456) (lf 1204363) (lf 1204363)) (node (lf 3154452497) (lf 1004411577950584844) (lf 3154452497) (lf 3154452497)) (node (lf 104576584825608357357961242) (lf 9002902897670079692812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018081)) (node (node (lf 10537279629) (lf 8264925063722461151272) (lf 10537279629) (lf 10537279629)) (node (lf 138001260109995) (lf 882810541734133802) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 7305793452179133595690) (lf 7852630117) (lf 7852630117)) (lf 3211591)) (node (node (lf 10537361547) (lf 9297996778346138517550) (lf 10537361547) (lf 10537361547)) (node (lf 860229) (lf 1044957722250641476) (lf 860229) (lf 860229)) (lf 16040714415) (lf 13087146028)) (node (node (lf 56628540137479) (lf 9150566961834990714964) (lf 56628540137479) (lf 56628540137479)) (node (lf 6241820755) (lf 765686707202113544) (lf 6241820755) (lf 6241820755)) (lf 8389615707) (lf 9298113855443775946768))) (node (node (node (lf 1220741) (lf 1135043453861691416) (lf 1220741) (lf 1220741)) (node (lf 11289920813158002606098) (lf 1099000914021089292) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 846758097833099284) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 88520417976457) (lf 9150548923247225389096) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953559227) (lf 990889780932476978) (lf 12953559227) (lf 12953559227)) (node (lf 16040927463) (lf 1044938474622779448) (lf 16040927463) (lf 16040927463)) (lf 3277149)) (node (node (lf 121506572230805) (lf 9298023804341949300790) (lf 121506572230805) (lf 121506572230805)) (node (lf 1941707) (lf 1098987168514957382) (lf 1941707) (lf 1941707)) (lf 16309182643) (lf 954842291477086224)) (node (node (lf 7046766631) (lf 9298276029010826690656) (lf 7046766631) (lf 7046766631)) (node (lf 64327672045637) (lf 8117414143935113560072) (lf 64327672045637) (lf 64327672045637)) (lf 68727329366077) (lf 92361929850904))) (node (node (node (lf 1677860873) (lf 7084369465202851627036) (lf 1677860873) (lf 1677860873)) (node (lf 1548437) (lf 1004413777510744084) (lf 1548437) (lf 1548437)) (node (lf 16980353181) (lf 8707745989688981749780) (lf 16980353181) (lf 16980353181)) (lf 3408159)) (node (node (lf 14161436819) (lf 864793387331960876) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 134153237332024) (lf 1564847) (lf 1564847)) (node (lf 136355080093924) (lf 8707755018878469062716) (lf 136355080093924) (lf 136355080093924)) (lf 3260781)) (node (node (lf 1319063) (lf 8265069192104676802624) (lf 1319063) (lf 1319063)) (node (lf 43435743043599) (lf 1062972121699680338) (lf 43435743043599) (lf 43435743043599)) (lf 136905641205973) (lf 9297915697060171284496)) (node (node (lf 129204361715851) (lf 1004411577682149384) (lf 129204361715851) (lf 129204361715851)) (node (lf 9003002017000365523092) (lf 8707529812508821061644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445872513900345000124) (lf 136347495268376))) (node (node (node (lf 13624254603) (lf 981870488190664732) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136297) (lf 860290894061338662) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1062940778772758566) (lf 942183) (lf 942183)) (lf 3211577)) (node (node (lf 3691175955) (lf 1135023662652096556) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 1062954528037240892) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 9003056050843736145988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 4362346521) (lf 8043735292514105196622) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 6272523563778688778248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781943) (lf 7084369458605781860368)) (node (node (lf 59927477723149) (lf 860278797688422412) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885273) (lf 891789696731381772) (lf 8120885273) (lf 8120885273)) (lf 2056383) (lf 981886979388424216))))) (node (node (node (node (node (lf 155653) (lf 954868679756480536) (lf 155653) (lf 155653)) (node (lf 131403384971431) (lf 801717705861644300) (lf 131403384971431) (lf 131403384971431)) (node (lf 696345) (lf 7231970430594467725324) (lf 696345) (lf 696345)) (lf 1958079)) (node (node (lf 1155085) (lf 1134992876326748188) (lf 1155085) (lf 1155085)) (node (lf 66524279021593) (lf 1004423674323501094) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 7305712387385840779306) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 14429905047) (lf 123152819290156) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575865442498) (lf 891820491177246788) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13429788193594314407980) (lf 107212047745040)) (node (node (lf 12953329809) (lf 963883577471844430) (lf 12953329809) (lf 12953329809)) (node (lf 120410819158163) (lf 8559919828922833928200) (lf 120410819158163) (lf 120410819158163)) (lf 66528306077753) (lf 7822284257551779889168))) (node (node (node (lf 1409359877) (lf 117655261069336) (lf 1409359877) (lf 1409359877)) (node (lf 4362444841) (lf 1004418175020449804) (lf 4362444841) (lf 4362444841)) (node (lf 9224371956933029609626) (lf 9003056020057410568204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3187075)) (node (node (lf 9731956871) (lf 9150404808059149271080) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 990896932791222314) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 8707755008982864412714) (lf 15638241477) (lf 15638241477)) (lf 3260747)) (node (node (lf 12550627467) (lf 9150539919346505515054) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 1098986069003329604) (lf 58829979639883) (lf 58829979639883)) (lf 13577380161132323242088) (lf 1008923977362178134)) (node (node (lf 127005338443943) (lf 8265123247394833252438) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045651) (lf 8707628889501600137224) (lf 64327672045651) (lf 64327672045651)) (lf 16980599003) (lf 1134986279256981520))) (node (node (node (lf 4764803079) (lf 819740897712635932) (lf 4764803079) (lf 4764803079)) (node (lf 12550824083) (lf 1004400583371014164) (lf 12550824083) (lf 12550824083)) (node (lf 123709890978005) (lf 7231970434992514236436) (lf 123709890978005) (lf 123709890978005)) (lf 3178773)) (node (node (lf 3422724115) (lf 819750793317302316) (lf 3422724115) (lf 3422724115)) (node (lf 12953559197) (lf 107758515421240) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 1062957271447273528) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 121508719730829) (lf 8265006138411358617658) (lf 121508719730829) (lf 121508719730829)) (node (lf 1941701) (lf 1004423676739420234) (lf 1941701) (lf 1941701)) (lf 13724936103172250681428) (lf 702640709660016656)) (node (node (lf 11342766217) (lf 666607518017028104) (lf 11342766217) (lf 11342766217)) (node (lf 134705007206611) (lf 9002893888271801679880) (lf 134705007206611) (lf 134705007206611)) (lf 114852675792889672121417788) (lf 1008898681950502936))) (node (node (node (lf 79174032212100) (lf 9297996768450533867548) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339772796967) (lf 1044916484390510612) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 8117513229723985657876) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 10182981046451145187346) (lf 963875879145439276) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 140750441922748) (lf 1004410481660166204) (lf 140750441922748) (lf 140750441922748)) (node (lf 136355080077480) (lf 8560280145480326545468) (lf 136355080077480) (lf 136355080077480)) (lf 3482023)) (node (node (lf 1269903) (lf 9150539929242110165056) (lf 1269903) (lf 1269903)) (node (lf 1843407) (lf 1062972122370768988) (lf 1843407) (lf 1843407)) (lf 9298276040563618513108) (lf 1008885487811002384)) (node (node (lf 128655344099466) (lf 1004418174752014344) (lf 128655344099466) (lf 128655344099466)) (node (lf 1108007568553951382) (lf 6936741460621285212172) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1007711) (lf 1008901980485435416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105560632983576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 860290892316508172) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967193) (lf 9002857861673805905932) (lf 8120967193) (lf 8120967193)) (lf 8658067553)) (node (node (lf 9887652990688889487364) (lf 864783491727196200) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 1062940778773078054) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 891806189405798442) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 3825410069) (lf 138546787516460) (lf 3825410069) (lf 3825410069)) (node (lf 8486466157489704943750) (lf 1004413780731969604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484325) (lf 123158389325848)) (node (node (lf 352291) (lf 981897975981359182) (lf 352291) (lf 352291)) (node (lf 133605361344659) (lf 7231790284410349322248) (lf 133605361344659) (lf 133605361344659)) (lf 141303956283625) (lf 9298023783451228373008))) (node (node (node (lf 4630683653) (lf 1117012562409111576) (lf 4630683653) (lf 4630683653)) (node (lf 7583834157) (lf 1044912086343999500) (lf 7583834157) (lf 7583834157)) (node (lf 68725987057755) (lf 6567806583544469602324) (lf 68725987057755) (lf 68725987057755)) (lf 3293443)) (node (node (lf 11745222791) (lf 8265006128515753967656) (lf 11745222791) (lf 11745222791)) (node (lf 33539064438813) (lf 1062954526829281322) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547845) (lf 1044932977064607794) (lf 16443547845) (lf 16443547845)) (lf 3277139)) (node (node (lf 33537050976269) (lf 1116988373153480750) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519691862294538) (lf 1004418178912763974) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7718199347) (lf 136347495825443)) (node (node (lf 819750800968704134) (lf 9298167937122211463254) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327135158293) (lf 846751500763332616) (lf 64327135158293) (lf 64327135158293)) (lf 16846250203) (lf 864776894657298456))) (node (node (node (lf 11208302727) (lf 1008892084880769052) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 846758100181942292) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 8117414150532183326740) (lf 16980353243) (lf 16980353243)) (lf 3293461)) (node (node (lf 10134659219) (lf 1008901980485435436) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 120952655151160) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 1062977062656868408) (lf 1908841) (lf 1908841)) (lf 3228003)) (node (node (lf 8117414157133615939724) (lf 9298140900131284402234) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1941645) (lf 1062972121162809418) (lf 1941645) (lf 1941645)) (lf 139104933028083) (lf 9297861653864642740240)) (node (node (lf 127554691580040) (lf 860280996443275272) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206597) (lf 9003074032256896827400) (lf 134705007206597) (lf 134705007206597)) (lf 141304224719085) (lf 100059182366744))) (node (node (node (lf 1138699) (lf 9150449837458353291292) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161190) (lf 1098959680724000788) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827023) (lf 8707908119275567382548) (lf 1827023) (lf 1827023)) (lf 3309867)) (node (node (lf 10537312403) (lf 1135012667535654956) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 945859282216828988) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 9003074060844199149628) (lf 7181262891) (lf 7181262891)) (lf 3252619)) (node (node (lf 1826967) (lf 9298140903429819285568) (lf 1826967) (lf 1826967)) (node (lf 50033618231379) (lf 1062977070374420584) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803) (lf 6715398548333900709904)) (node (node (lf 7315234859) (lf 1044957718224109576) (lf 7315234859) (lf 7315234859)) (node (lf 8120885333) (lf 9002776796880513089548) (lf 8120885333) (lf 8120885333)) (lf 2105591) (lf 864791188308672536)))) (node (node (node (node (lf 1597573) (lf 1117005965339246616) (lf 1597573) (lf 1597573)) (node (lf 3154485265) (lf 1004410478438940684) (lf 3154485265) (lf 3154485265)) (node (lf 51133398278219) (lf 9002893890470824935436) (lf 51133398278219) (lf 51133398278219)) (lf 17249050873)) (node (node (lf 9731940491) (lf 1116985074618040360) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648939) (lf 860285396771553322) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 7305757423382114566186) (lf 7315726437) (lf 7315726437)) (lf 3293509)) (node (node (lf 6107144219) (lf 9150404811357684154414) (lf 6107144219) (lf 6107144219)) (node (lf 860231) (lf 1004423676336767044) (lf 860231) (lf 860231)) (lf 7584211023) (lf 95662008287276)) (node (node (lf 1876101) (lf 963886876006727764) (lf 1876101) (lf 1876101)) (node (lf 8929206032956583854226) (lf 9002677715489687502856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905708437736) (lf 8043735258429244735504))) (node (node (node (lf 13221568645) (lf 1135030259721961496) (lf 13221568645) (lf 13221568645)) (node (lf 7583637521) (lf 1062972117002059788) (lf 7583637521) (lf 7583637521)) (node (lf 68725718605853) (lf 7305676346494193844244) (lf 68725718605853) (lf 68725718605853)) (lf 3227913)) (node (node (lf 1140957193) (lf 7896161319033439420456) (lf 1140957193) (lf 1140957193)) (node (lf 68723839311917) (lf 860290894866645042) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 882808885621522488) (lf 7047274567) (lf 7047274567)) (lf 3178845)) (node (node (lf 85837127663781805736280084) (lf 9150422830154240180278) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478159274122) (lf 1062958376529264710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443662515) (lf 783705503086870544)) (node (node (lf 1035927981531652230) (lf 1135026961187209306) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7852433477) (lf 1062924286098341896) (lf 7852433477) (lf 7852433477)) (lf 2072701) (lf 85769423388696))) (node (node (node (lf 11208417415) (lf 7084333436405832597532) (lf 11208417415) (lf 11208417415)) (node (lf 1466517) (lf 891794096455729172) (lf 1466517) (lf 1466517)) (node (lf 16980353237) (lf 7748515297854340235284) (lf 16980353237) (lf 16980353237)) (lf 3490077)) (node (node (lf 14161207443) (lf 864791188308672556) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 127558314950712) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 8560172059089269456956) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211625)) (node (node (lf 778267) (lf 7822347334334842257472) (lf 778267) (lf 778267)) (node (lf 15906611341) (lf 1004423677276291154) (lf 15906611341) (lf 15906611341)) (lf 139104933028069) (lf 8264898028930557345808)) (node (node (lf 90068884532266470469812234) (lf 882810539452432392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1098999269653364932) (lf 7231790286609372577804) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104127525053) (lf 117653515894808))) (node (node (node (lf 9597722763) (lf 9298113862040845713436) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558553) (lf 860285396503117862) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 7231889380094826070054) (lf 876645) (lf 876645)) (lf 3277107)) (node (node (lf 1677910035) (lf 1008922871206674476) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 1004423675799896124) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 9002956971651933814852) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 1318945) (lf 1116998268758130752) (lf 1318945) (lf 1318945)) (node (lf 102158438020456222141603906) (lf 1099008059235991647) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 783705507516235792)) (node (node (lf 4094009357) (lf 860268902083624972) (lf 4094009357) (lf 4094009357)) (node (lf 6510272537) (lf 8707664920497642422284) (lf 6510272537) (lf 6510272537)) (lf 2056439) (lf 1116992771199516696)))) (node (node (node (node (lf 1597587) (lf 116555749425176) (lf 1597587) (lf 1597587)) (node (lf 7583686697) (lf 909832137485139980) (lf 7583686697) (lf 7583686697)) (node (lf 138003542139091) (lf 8560280119092047478796) (lf 138003542139091) (lf 138003542139091)) (lf 17249018049)) (node (node (lf 702640716170477700) (lf 783718701655769128) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227824150620029098) (lf 882798991828877354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 8560172049193664806954) (lf 7315693637) (lf 7315693637)) (lf 3260743)) (node (node (lf 12550643867) (lf 8265006131814288850990) (lf 12550643867) (lf 12550643867)) (node (lf 565257) (lf 1062957277017636932) (lf 565257) (lf 565257)) (lf 1076488969238724782) (lf 963886881576763476)) (node (node (lf 88859811120685952419553314) (lf 9298140914424935563348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5704933445) (lf 6936741458422261956616) (lf 5704933445) (lf 5704933445)) (lf 8389615675) (lf 8265123208911926280208))) (node (node (node (lf 13221666949) (lf 756690502258327580) (lf 13221666949) (lf 13221666949)) (node (lf 11289920815357025861650) (lf 860278798225293332) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556701) (lf 990873288056438804) (lf 68725718556701) (lf 68725718556701)) (lf 3260685)) (node (node (lf 9731940489) (lf 1008898683024703528) (lf 9731940489) (lf 9731940489)) (node (lf 106115557187741) (lf 1004423675128807474) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577798375) (lf 1062952873400696888) (lf 16577798375) (lf 16577798375)) (lf 3293533)) (node (node (lf 103914386186381) (lf 8265069186607118663734) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663117) (lf 1099000917913403462) (lf 1663117) (lf 1663117)) (lf 2007157) (lf 79172353589264)) (node (node (lf 31338833174537) (lf 1135043453861691504) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995510293) (lf 8560136001704948105224) (lf 51132995510293) (lf 51132995510293)) (lf 68727329235005) (lf 819747494782369816))) (node (node (node (lf 79790579942186610048679940) (lf 8264961085922410414108) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2007229) (lf 945837291984273428) (lf 2007229) (lf 2007229)) (node (lf 9298167940976811344028) (lf 9002893894868871446548) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 1008908577555300396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 134148203995192) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 8560199080687033729084) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309933)) (node (node (lf 1319055) (lf 7896161332227578953792) (lf 1319055) (lf 1319055)) (node (lf 13893198023) (lf 1099000918718709842) (lf 13893198023) (lf 13893198023)) (lf 16712114405) (lf 783705503087034384)) (node (node (lf 129205167022219) (lf 909832137216704520) (lf 129205167022219) (lf 129205167022219)) (node (lf 1098999269653250196) (lf 9002677717688710758412) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445872513899808129212) (lf 138546786959384))) (node (node (node (lf 11476787339) (lf 9298140883638609985564) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 882810541465698342) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 8560136018197622521894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 12282159251) (lf 1008923970718318636) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 1062972120223285308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 9003074065242245660740) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 6509830161) (lf 8265096221399022469198) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 630578718380752904) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577650871) (lf 819734304535265296)) (node (node (lf 11068532865973856059404) (lf 747674510333100044) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 794709) (lf 990868890009927692) (lf 794709) (lf 794709)) (lf 2023663) (lf 1008908577555300376))))) (node (node (node (node (node (lf 286725) (lf 963875879145439256) (lf 286725) (lf 286725)) (node (lf 131403384971407) (lf 1004400582834143244) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120868889) (lf 7305757406889440149516) (lf 8120868889) (lf 8120868889)) (lf 9445859000902036996286)) (node (node (lf 15944059559947) (lf 783718697226567720) (lf 15944059559947) (lf 15944059559947)) (node (lf 11511308765289750265880) (lf 1044940128051331110) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925351) (lf 8560090984400371990570) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 1117015860944044076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 963883583311200390) (lf 891820484734795844) (lf 963883583311200390) (lf 963883583311200390)) (lf 13429788191944845590572) (lf 13086588952)) (node (node (lf 15100813457) (lf 9150548944137946316878) (lf 15100813457) (lf 15100813457)) (node (lf 133604958691475) (lf 8707493781512778776584) (lf 133604958691475) (lf 133604958691475)) (lf 8121131065) (lf 8265006115321614434320))) (node (node (node (lf 4630585349) (lf 1117010363385823256) (lf 4630585349) (lf 4630585349)) (node (lf 3020234769) (lf 990868890211549196) (lf 3020234769) (lf 3020234769)) (node (lf 9224371956382669815962) (lf 6272640663966070390804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 11745239183) (lf 7084387486198430908456) (lf 11745239183) (lf 11745239183)) (node (lf 35738222026797) (lf 990885382885965866) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908965) (lf 9002902914162754109482) (lf 1908965) (lf 1908965)) (lf 3342667)) (node (node (lf 14698111115) (lf 981880383795314734) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 1099000917779185732) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1990771) (lf 117655261069347)) (node (node (lf 100616656707719) (lf 9150566962934502342742) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995624981) (lf 6936777487219280986120) (lf 51132995624981) (lf 51132995624981)) (lf 16980598971) (lf 85764859985944))) (node (node (node (lf 4765048839) (lf 837755296490553372) (lf 4765048839) (lf 4765048839)) (node (lf 16308986035) (lf 105013293023252) (lf 16308986035) (lf 16308986035)) (node (lf 15101305051) (lf 7305757411287486660628) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 5570207763) (lf 837765192095219756) (lf 5570207763) (lf 5570207763)) (node (lf 16980123837) (lf 122608834625592) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 1044943972181000248) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 864793390553235514) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613965) (lf 1044946171204460618) (lf 1613965) (lf 1613965)) (lf 13724918087124272316500) (lf 6420169578360718196752)) (node (node (lf 15637749927) (lf 1004384089891045384) (lf 15637749927) (lf 15637749927)) (node (lf 121510330785941) (lf 8707754990291166740488) (lf 121510330785941) (lf 121510330785941)) (lf 139105067245805) (lf 92366493253656))) (node (node (node (lf 92368171745412) (lf 7822284264148849655836) (lf 92368171745412) (lf 92368171745412)) (node (lf 31339772698647) (lf 1044957719029415956) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 8707809040083765051412) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 10182981044251920580612) (lf 1008911876090232876) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231151776) (lf 909830485197799484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 8707854098070271393852) (lf 1925227) (lf 1925227)) (lf 3178869)) (node (node (lf 1564827) (lf 9298113881832055013440) (lf 1564827) (lf 1564827)) (node (lf 1695889) (lf 1098999263142862940) (lf 1695889) (lf 1695889)) (lf 8121147447) (lf 79172353753104)) (node (node (lf 1053944579064422538) (lf 990866691188293640) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1108007568553853078) (lf 7231889365801174908940) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 909407) (lf 95665028186136)))) (node (node (node (node (lf 1106053) (lf 1116998268757737496) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 846753702135431180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991257) (lf 7305793435686459179020) (lf 991257) (lf 991257)) (lf 8658067521)) (node (node (lf 9887652997286160605194) (lf 954855485616783400) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 32439015923739) (lf 1098983323579875366) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 1044928579018096682) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 31338296188937) (lf 1135043453861691436) (lf 31338296188937) (lf 31338296188937)) (node (lf 581701) (lf 945863680263340100) (lf 581701) (lf 581701)) (lf 138554371817700) (lf 136352529055768)) (node (node (lf 417827) (lf 9150593980134220103758) (lf 417827) (lf 417827)) (node (lf 8929206034056162730178) (lf 7305577260705321746440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1153058410315284712) (lf 7822347307946563190800))) (node (node (node (lf 9463472261) (lf 1135026961187029016) (lf 9463472261) (lf 9463472261)) (node (lf 7583670289) (lf 1044957718492545036) (lf 7583670289) (lf 7583670289)) (node (lf 53332555816989) (lf 765693304271880212) (lf 53332555816989) (lf 53332555816989)) (lf 3326211)) (node (node (lf 13892968591) (lf 864783494948585512) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 1098983323848310826) (lf 68723570860077) (lf 68723570860077)) (node (lf 2007269) (lf 8707709977384637136946) (lf 2007269) (lf 2007269)) (lf 3342675)) (node (node (lf 51129237020685) (lf 1135002771931398190) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385788735498) (lf 1004423676470984774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577896691) (lf 1135043453861691459)) (node (node (lf 1035927981531660455) (lf 1008926170815397978) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6241820741) (lf 882780298319167496) (lf 6241820741) (lf 6241820741)) (lf 16846250171) (lf 954848888546885656))) (node (node (node (lf 13355786375) (lf 85769423519772) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322962) (lf 1004406080929234964) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853149) (lf 8560136008302017871892) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 10403094675) (lf 95665028186156) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 122610311200824) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 1099005860212703288) (lf 8121098345) (lf 8121098345)) (lf 3260771)) (node (node (lf 8117414155484147122316) (lf 9150593969139103825978) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906611397) (lf 1098989367538212938) (lf 15906611397) (lf 15906611397)) (lf 136905641320661) (lf 756683905188560912)) (node (node (lf 1400875) (lf 74773166489608) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 6272559594774731063308) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719037) (lf 102258474057752))) (node (node (node (lf 2885787659) (lf 8043735265026314502172) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161174) (lf 1098959680724262932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 9003056024455457079316) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 10537312389) (lf 1008919572671741996) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 1004418178241675324) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 8707755023276515573828) (lf 16040960235) (lf 16040960235)) (lf 3187075)) (node (node (lf 1564815) (lf 1008911877164236864) (lf 1564815) (lf 1564815)) (node (lf 63228026200147) (lf 1099005860212703327) (lf 63228026200147) (lf 63228026200147)) (lf 16712130791) (lf 7084333429808762830864)) (node (node (lf 33538124898317) (lf 1062954524547579912) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167513) (lf 7231925394598193938444) (lf 5839167513) (lf 5839167513)) (lf 2105583) (lf 981884780365135896)))) (node (node (node (node (lf 1138823) (lf 963886874261880856) (lf 1138823) (lf 1138823)) (node (lf 7583686701) (lf 891817738975625228) (lf 7583686701) (lf 7583686701)) (node (lf 67626206978123) (lf 8560181039900245147660) (lf 67626206978123) (lf 67626206978123)) (lf 17249050849)) (node (node (lf 10537246859) (lf 1134999473395957800) (lf 10537246859) (lf 10537246859)) (node (lf 103916399583387) (lf 105014769418282) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 8560136020396645777450) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 6107389979) (lf 7084387489496965791790) (lf 6107389979) (lf 6107389979)) (node (lf 581641) (lf 1044942878508122180) (lf 581641) (lf 581641)) (lf 16040943791) (lf 107215269134380)) (node (node (lf 15302197380) (lf 9150548947436481200212) (lf 15302197380) (lf 15302197380)) (node (lf 8929206034056095482002) (lf 6272640657369000624136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140754200477928) (lf 8265096187314162008080))) (node (node (node (lf 10000375941) (lf 136347495825432) (lf 10000375941) (lf 10000375941)) (node (lf 7583834129) (lf 1098983321835044876) (lf 7583834129) (lf 7583834129)) (node (lf 68725987057749) (lf 8560054943508725055508) (lf 68725987057749) (lf 68725987057749)) (lf 3178765)) (node (node (lf 9731956877) (lf 8265096200508301541416) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311901) (lf 1004406082942500914) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 891816085010481208) (lf 7047274535) (lf 7047274535)) (lf 3195229)) (node (node (lf 85837127663781805736280076) (lf 864791191529979958) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663173) (lf 1062958370959122502) (lf 1663173) (lf 1663173)) (lf 16577880275) (lf 819734300642705424)) (node (node (lf 1384489) (lf 1117015860944175200) (lf 1384489) (lf 1384489)) (node (lf 5704818709) (lf 7231970428395444469768) (lf 5704818709) (lf 5704818709)) (lf 68727732084845) (lf 1116978477548142616))) (node (node (node (lf 13355901063) (lf 783712104586002460) (lf 13355901063) (lf 13355901063)) (node (lf 2007219) (lf 1004411578487455764) (lf 2007219) (lf 2007219)) (node (lf 14832803997) (lf 8117450179329202356244) (lf 14832803997) (lf 14832803997)) (lf 3522845)) (node (node (lf 12013756563) (lf 1008906378532012076) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 129755190755384) (lf 1564859) (lf 1564859)) (node (lf 136904835915945) (lf 8707746011679214305340) (lf 136904835915945) (lf 136904835915945)) (lf 3178861)) (node (node (lf 86441664369572614215221262) (lf 7896134310629814681664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1062970471896088716) (lf 1044957723190165586) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 139104933028053) (lf 756683909751963664)) (node (node (lf 102816082649227) (lf 882780300131205128) (lf 102816082649227) (lf 102816082649227)) (node (lf 990909030104334484) (lf 7305577262904345001996) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345131228) (lf 123151745122328))) (node (node (node (lf 10403029131) (lf 8265105201110486532124) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023607) (lf 105014500982822) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 846767993437749286) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 1677910023) (lf 116555749425196) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 1044940129527726140) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 9003002007648207601732) (lf 16846250155) (lf 16846250155)) (lf 3416479)) (node (node (lf 2214830097) (lf 1135012667536048192) (lf 2214830097) (lf 2214830097)) (node (lf 102157552558725185994768402) (lf 1099008066416705644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880247) (lf 9150368766067990708240)) (node (node (lf 7315365933) (lf 666609717040283660) (lf 7315365933) (lf 7315365933)) (node (lf 991319) (lf 846753699786588172) (lf 991319) (lf 991319)) (lf 2056431) (lf 1135007169977434136)))) (node (node (node (node (lf 873778601320824964) (lf 1117009263874179096) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362461201) (lf 909804096918732812) (lf 4362461201) (lf 4362461201)) (node (lf 121510733439131) (lf 8707854071681992327180) (lf 121510733439131) (lf 121510733439131)) (lf 17248821441)) (node (node (lf 1140973575) (lf 9150368779262130241576) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029082) (lf 1004410480452206634) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 8707746001783609655338) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 14698127515) (lf 864786793483468846) (lf 14698127515) (lf 14698127515)) (node (lf 7046995977) (lf 1062957271447494724) (lf 7046995977) (lf 7046995977)) (lf 7584211053) (lf 1008922877850550356)) (node (node (lf 88859811120682653817520134) (lf 1008922872280514644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852433491) (lf 7231889363602151653384) (lf 7852433491) (lf 7852433491)) (lf 8255135803) (lf 9298140877041540218896))) (node (node (node (lf 1613957) (lf 7084306414808068325404) (lf 1613957) (lf 1613957)) (node (lf 12550856883) (lf 1004393986301149204) (lf 12550856883) (lf 12550856883)) (node (lf 12839492374438441861204) (lf 1044916484390191124) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3293453)) (node (node (lf 10805715085) (lf 9150593959243499175976) (lf 10805715085) (lf 10805715085)) (node (lf 12685107357) (lf 1044957721042681906) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 1098981670956531768) (lf 15638257863) (lf 15638257863)) (lf 3342685)) (node (node (lf 88521223348365) (lf 9150539923744552026166) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832722117) (lf 945866978798223434) (lf 14832722117) (lf 14832722117)) (lf 68727597867123) (lf 1116971880478343184)) (node (node (lf 57728185999399) (lf 860264503768612872) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045589) (lf 8707709954294892953608) (lf 64327672045589) (lf 64327672045589)) (lf 68726792364093) (lf 864783491727163416))) (node (node (node (lf 92918464454791) (lf 8264979100320919928860) (lf 92918464454791) (lf 92918464454791)) (node (lf 16443220117) (lf 1004418175557320724) (lf 16443220117) (lf 16443220117)) (node (lf 794719) (lf 8560181044298291658772) (lf 794719) (lf 794719)) (lf 3522847)) (node (node (lf 15944596496403) (lf 102262098051116) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362575929) (lf 134155384815672) (lf 4362575929) (lf 4362575929)) (node (lf 128108541542568) (lf 8707773033276978577468) (lf 128108541542568) (lf 128108541542568)) (lf 3342701)) (node (node (lf 1564833) (lf 8043735284817523802176) (lf 1564833) (lf 1564833)) (node (lf 16040714439) (lf 1044956066809110620) (lf 16040714439) (lf 16040714439)) (lf 16712114389) (lf 864770297587662864)) (node (node (lf 102266259726474) (lf 909801897895477256) (lf 102266259726474) (lf 102266259726474)) (node (lf 5839151175) (lf 7231871351402665394188) (lf 5839151175) (lf 5839151175)) (lf 9335178535360133824700) (lf 819750793317302296))) (node (node (node (lf 11476885643) (lf 1008892085954936860) (lf 11476885643) (lf 11476885643)) (node (lf 35737953443865) (lf 882796792805621798) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 8707709970787567370278) (lf 1892581) (lf 1892581)) (lf 3391803)) (node (node (lf 14429642899) (lf 117655261069356) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276495052932) (lf 1098983325056270396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930667) (lf 8707908146763358076998) (lf 68727060930667) (lf 68727060930667)) (lf 3383707)) (node (node (lf 10805813393) (lf 954876378217087054) (lf 10805813393) (lf 10805813393)) (node (lf 120410953392339) (lf 6936606350433440595976) (lf 120410953392339) (lf 120410953392339)) (lf 9150697582724241866934) (lf 9150404794865009737744)) (node (node (lf 1433647) (lf 1004393985764278284) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 1044912086343680012) (lf 8120967253) (lf 8120967253)) (lf 2023647) (lf 102262098051096))))) (node (node (node (node (node (lf 548869) (lf 981890277923356696) (lf 548869) (lf 548869)) (node (lf 855780147877691534) (lf 105012756152332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 991329) (lf 8560136003903971360780) (lf 991329) (lf 991329)) (lf 2105473)) (node (node (lf 24740957921293) (lf 819747494782402600) (lf 24740957921293) (lf 24740957921293)) (node (lf 11511308769138242289688) (lf 1044957720237375526) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1990887) (lf 846770192461004842) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 31337759285257) (lf 1135030259721961516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035941177349128326) (lf 1004411581708681284) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13429788193594314358828) (lf 116561319460888)) (node (node (lf 15101075617) (lf 9298122896727891165262) (lf 15101075617) (lf 15101075617)) (node (lf 133605361377491) (lf 9002641686692668473352) (lf 133605361377491) (lf 133605361377491)) (lf 8121032761) (lf 864770300809052176))) (node (node (node (lf 1409392645) (lf 1135024762163740696) (lf 1409392645) (lf 1409392645)) (node (lf 7583670313) (lf 1004423672578670604) (lf 7583670313) (lf 7583670313)) (node (lf 1810525) (lf 6936723450620822208532) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 13892722831) (lf 837761897184313384) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 1004423674591936554) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 8707908131370195288106) (lf 16443613413) (lf 16443613413)) (lf 3162451)) (node (node (lf 14698373275) (lf 1008901981559586862) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 909835989198389318) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7852679251) (lf 1117010368419266646)) (node (node (lf 127005875314855) (lf 1008923971792142422) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158341) (lf 7231925392399170682888) (lf 64327135158341) (lf 64327135158341)) (lf 16846315739) (lf 819740897712504856))) (node (node (node (lf 9597689991) (lf 864776894657429532) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 122605479067668) (lf 16308920467) (lf 16308920467)) (node (lf 139103322218715) (lf 7453331363877431509012) (lf 139103322218715) (lf 139103322218715)) (lf 3227925)) (node (node (lf 5570453523) (lf 864786790262095916) (lf 5570453523) (lf 5570453523)) (node (lf 16980091037) (lf 115461539381304) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 1044946171204288568) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 8117288054694580748428) (lf 9150449853951027707962) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1941725) (lf 1044957722653294666) (lf 1941725) (lf 1941725)) (lf 13724936101522781798484) (lf 7084252365015470014480)) (node (node (lf 128104447402121) (lf 860278797419986952) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470319301) (lf 8707908112678497615880) (lf 134704470319301) (lf 134704470319301)) (lf 139105067245757) (lf 1116985074618007576))) (node (node (node (lf 92368641532038) (lf 8265006121918684200988) (lf 92368641532038) (lf 92368641532038)) (node (lf 135801968320663) (lf 1062930883168428052) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 9002956945263654748180) (lf 1827035) (lf 1827035)) (lf 3195179)) (node (node (lf 10182981046450943836164) (lf 105560632983596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441922720) (lf 1004413780195098684) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315742795) (lf 8707908141265799938108) (lf 7315742795) (lf 7315742795)) (lf 3277173)) (node (node (lf 1826971) (lf 8265105220901695832128) (lf 1826971) (lf 1826971)) (node (lf 1843345) (lf 1099000919389798492) (lf 1843345) (lf 1843345)) (lf 7986896951) (lf 1116971880478507024)) (node (node (lf 4094009387) (lf 1004423672310235144) (lf 4094009387) (lf 4094009387)) (node (lf 6510272597) (lf 8560054939110678544396) (lf 6510272597) (lf 6510272597)) (lf 115457138689183988937637950) (lf 1116988373152940056)))) (node (node (node (node (lf 1138821) (lf 1135012667535654936) (lf 1138821) (lf 1138821)) (node (lf 3154485289) (lf 882810539720867852) (lf 3154485289) (lf 3154485289)) (node (lf 12691900407449786155032) (lf 8560172032700990390284) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 8658034753)) (node (node (lf 9887652997285959254020) (lf 1008898681950535720) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94905178124558541550665754) (lf 1098969576328912934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1089999768121016514) (lf 1062942977796014122) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227973)) (node (node (lf 3825410057) (lf 7084369475098456277038) (lf 3825410057) (lf 3825410057)) (node (lf 7047012421) (lf 1004418178778546244) (lf 7047012421) (lf 7047012421)) (lf 1957999) (lf 963877533110681628)) (node (node (lf 1384581) (lf 9298167932724164952142) (lf 1384581) (lf 1384581)) (node (lf 8043744303020015894674) (lf 8559955857719852957704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153058410315284712) (lf 7896134284241535614992))) (node (node (node (lf 10000343173) (lf 123152819290136) (lf 10000343173) (lf 10000343173)) (node (lf 4362412049) (lf 1062954524816015372) (lf 4362412049) (lf 4362412049)) (node (lf 68725718605909) (lf 6936741465019331723284) (lf 68725718605909) (lf 68725718605909)) (lf 3350935)) (node (node (lf 1187857) (lf 9150449844055423057960) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 1098971775352168490) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876165) (lf 8560172053591711318066) (lf 1876165) (lf 1876165)) (lf 3277145)) (node (node (lf 51131384569877) (lf 9298276001523035996206) (lf 51131384569877) (lf 51131384569877)) (node (lf 14698537163) (lf 1044943978019749958) (lf 14698537163) (lf 14698537163)) (lf 16846332147) (lf 756683904919994384)) (node (node (lf 1035923583082487942) (lf 9150593986731289870426) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7852499029) (lf 891787497708126216) (lf 7852499029) (lf 7852499029)) (lf 16846119099) (lf 981870486713761816))) (node (node (node (lf 11208351879) (lf 1116978477548273692) (lf 11208351879) (lf 11208351879)) (node (lf 1548467) (lf 882786897200971796) (lf 1548467) (lf 1548467)) (node (lf 139103053766813) (lf 8707709960891962720276) (lf 139103053766813) (lf 139103053766813)) (lf 3375389)) (node (node (lf 14161191059) (lf 1116988373152940076) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 127550328660024) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 1099008059235991608) (lf 66528037642281) (lf 66528037642281)) (lf 3309923)) (node (node (lf 8117414157133615890572) (lf 9298167921729048674362) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832672909) (lf 1099000918181838922) (lf 14832672909) (lf 14832672909)) (lf 16712114419) (lf 6420223621556246741008)) (node (node (lf 32438747504683) (lf 860290892048072712) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206549) (lf 666609714423037964) (lf 134705007206549) (lf 134705007206549)) (lf 141304224653501) (lf 105557411594264))) (node (node (node (lf 5033271307) (lf 8265096193911231774748) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220062870) (lf 1099000914557960212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450695200) (lf 9003074038853966594068) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211569)) (node (node (lf 14295474325) (lf 963886874261880876) (lf 14295474325) (lf 14295474325)) (node (lf 680003) (lf 990896933999181884) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 8117513256112264724548) (lf 16846266603) (lf 16846266603)) (lf 3219847)) (node (node (lf 1826959) (lf 9150593972437638709312) (lf 1826959) (lf 1826959)) (node (lf 63228026216531) (lf 1099005867393450088) (lf 63228026216531) (lf 63228026216531)) (lf 16712130775) (lf 8043564121643404345360)) (node (node (lf 59927477723179) (lf 1062924286098661384) (lf 59927477723179) (lf 59927477723179)) (node (lf 794711) (lf 7305712370893166362636) (lf 794711) (lf 794711)) (lf 2105567) (lf 1008906378532012056)))) (node (node (node (node (lf 1204359) (lf 981901273039798296) (lf 1204359) (lf 1204359)) (node (lf 4362461225) (lf 891789698409218060) (lf 4362461225) (lf 4362461225)) (node (lf 51133398212635) (lf 8707754992490189996044) (lf 51133398212635) (lf 51133398212635)) (lf 17249050817)) (node (node (lf 9731940485) (lf 7084333443002902364200) (lf 9731940485) (lf 9731940485)) (node (lf 138001394393259) (lf 860290894329774122) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 8707709972986590625834) (lf 7047258181) (lf 7047258181)) (lf 3162439)) (node (node (lf 10537361555) (lf 9150422825756193669166) (lf 10537361555) (lf 10537361555)) (node (lf 7047012361) (lf 1044942872669577284) (lf 7047012361) (lf 7047012361)) (lf 16040911023) (lf 123158389325868)) (node (node (lf 1368103) (lf 8265123246295321624660) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 6936723444023752441864) (lf 1744981) (lf 1744981)) (lf 140754200461544) (lf 954842293356625936))) (node (node (node (lf 1155205) (lf 138546787516440) (lf 1155205) (lf 1155205)) (node (lf 11216124835161132335144) (lf 1098955282677751820) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53332555767837) (lf 6936777493816350752788) (lf 53332555767837) (lf 53332555767837)) (lf 3195149)) (node (node (lf 9731956873) (lf 8265105207707556298792) (lf 9731956873) (lf 9731956873)) (node (lf 68723570745373) (lf 882803389875388466) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 990895278289027128) (lf 6912794663) (lf 6912794663)) (lf 3244381)) (node (node (lf 86322065875085) (lf 9150449851752004452406) (lf 86322065875085) (lf 86322065875085)) (node (lf 1810635) (lf 1062972120894373958) (lf 1810635) (lf 1810635)) (lf 16846315731) (lf 864770297587499024)) (node (node (lf 3825541159) (lf 1135030259722092640) (lf 3825541159) (lf 3825541159)) (node (lf 7852433429) (lf 7305757404690416893960) (lf 7852433429) (lf 7852433429)) (lf 68727329366109) (lf 1134992876326060056))) (node (node (node (lf 13356032135) (lf 9150368772665060474908) (lf 13356032135) (lf 13356032135)) (node (lf 16443138197) (lf 909808494965243924) (lf 16443138197) (lf 16443138197)) (node (lf 139103053717661) (lf 8560172037099036901396) (lf 139103053717661) (lf 139103053717661)) (lf 3359007)) (node (node (lf 14161240211) (lf 1116992771199516716) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 129757338239032) (lf 1564855) (lf 1564855)) (node (lf 136904835899561) (lf 8560181066288524214332) (lf 136904835899561) (lf 136904835899561)) (lf 3244397)) (node (node (lf 1319067) (lf 8043708263219759530048) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 1062964968028889170) (lf 1695823) (lf 1695823)) (lf 16980582645) (lf 9150341744470226436112)) (node (node (lf 129205167055019) (lf 891817738707189768) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269653364884) (lf 8559955859918876213260) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513900345131196) (lf 7516553240))) (node (node (node (lf 11476770955) (lf 8265123215508996046876) (lf 11476770955) (lf 11476770955)) (node (lf 31339772715033) (lf 122606687027238) (lf 31339772715033) (lf 31339772715033)) (node (lf 827427) (lf 1044926379994841126) (lf 827427) (lf 827427)) (lf 3178809)) (node (node (lf 3691192343) (lf 1117009263874179116) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 1044957721713770556) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 8707908145663846449220) (lf 15772246187) (lf 15772246187)) (lf 3473789)) (node (node (lf 6509830173) (lf 9298276011418640646208) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 5460866824533992112136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975) (lf 9297942718657935556624)) (node (node (lf 7315234829) (lf 1004384090159480844) (lf 7315234829) (lf 7315234829)) (node (lf 712729) (lf 882782497342423052) (lf 712729) (lf 712729)) (lf 2056415) (lf 864793387331960856)))) (node (node (node (node (lf 1089541) (lf 1135023662652096536) (lf 1089541) (lf 1089541)) (node (lf 7583834159) (lf 945860934504169484) (lf 7583834159) (lf 7583834159)) (node (lf 9224371956933029675210) (lf 9003001976861882023948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1157563659344150720)) (node (node (lf 3154255887) (lf 7084369471799921393704) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150619963546) (lf 891817740988891178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906709733) (lf 9002893906963499352106) (lf 15906709733) (lf 15906709733)) (lf 3195211)) (node (node (lf 12550627475) (lf 9150449847353957941294) (lf 12550627475) (lf 12550627475)) (node (lf 860169) (lf 1062972120760156228) (lf 860169) (lf 860169)) (lf 7584194665) (lf 116555749425187)) (node (node (lf 100617059377319) (lf 9150593983432754987092) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704933397) (lf 7305676339897124077576) (lf 5704933397) (lf 5704933397)) (lf 16980599027) (lf 1008885488885170192))) (node (node (node (lf 1105927) (lf 756690506821730332) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 860280997248581652) (lf 12282388627) (lf 12282388627)) (node (lf 12839366271999406669852) (lf 1062930883168108564) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326221)) (node (node (lf 10805715081) (lf 1116985074618597416) (lf 10805715081) (lf 10805715081)) (node (lf 16980091067) (lf 105015977410616) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 891820483057057848) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 121506840682645) (lf 9298167919530025418806) (lf 121506840682645) (lf 121506840682645)) (node (lf 15906463885) (lf 1004418179181199434) (lf 15906463885) (lf 15906463885)) (lf 68727597867093) (lf 1134986279256260624)) (node (node (lf 7046897705) (lf 630578720997998600) (lf 7046897705) (lf 7046897705)) (node (lf 64327135043605) (lf 9002857859474782650376) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658419772) (lf 954855485616750616))) (node (node (node (lf 92918464454789) (lf 837755300114546716) (lf 92918464454789) (lf 92918464454789)) (node (lf 2007189) (lf 990873288258060308) (lf 2007189) (lf 2007189)) (node (lf 778331) (lf 9002902902068126203924) (lf 778331) (lf 778331)) (lf 3162407)) (node (node (lf 15944596496389) (lf 1116994970222805036) (lf 15944596496389) (lf 15944596496389)) (node (lf 96718788228421268288241696) (lf 882810542942093372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425576) (lf 8560235109484052758588) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3285391)) (node (node (lf 1826977) (lf 8265096213702441074752) (lf 1826977) (lf 1826977)) (node (lf 13893165199) (lf 1044957723861254236) (lf 13893165199) (lf 13893165199)) (lf 139104664461525) (lf 954842291477250064)) (node (node (lf 128655344124075) (lf 1004413776705437704) (lf 128655344124075) (lf 128655344124075)) (node (lf 1108007568553951430) (lf 8707610877302113878028) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445872510601273245884) (lf 864786790262095896))) (node (node (node (lf 13624369291) (lf 9150593952646429409308) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023593) (lf 1004410480183771174) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 8707908129171172032550) (lf 1925349) (lf 1925349)) (lf 3473723)) (node (node (lf 12282159239) (lf 1008926169741606956) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 1098981670956818492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 9003002015344788996178) (lf 68727060930605) (lf 68727060930605)) (lf 3408255)) (node (node (lf 12953329821) (lf 9298113889528636407886) (lf 12953329821) (lf 12953329821)) (node (lf 133605092925651) (lf 7231754255613330292744) (lf 133605092925651) (lf 133605092925651)) (lf 2039929) (lf 7084387473004291375120)) (node (node (lf 3154468903) (lf 860280996711710732) (lf 3154468903) (lf 3154468903)) (node (lf 6510256153) (lf 1062926485121597452) (lf 6510256153) (lf 6510256153)) (lf 2023615) (lf 1116994970222805016))))))
set_option maxRecDepth 524288 in
private def p19019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78a2d7c5af08491446338865d047215a428886ca849716a408f824b0541195632a86f88493092413446fb8df60dda49bc11d08451c06052820a8abf142c2af85d48dff044409a4419822616641b584188dfb146410546fb8b861b4436146f585a60b9a32bc6930cad1bce0bf8d32808f011c02481708ddf18ac32b44db893e136a030c01500c11bb6034809b0152081a341c6830d8d1bae1f58d028dcf0b646ae46e39af624da283c0270a0d1b8624c8d2e8d8b088c6be42718f7609c235fc2cb1a891ac61748d508d1700ac6a6463189d634fa05cc02d017111be015863083a7062c0e941d183160742196c2ed06590dde22e846e833b06240ce419b8312066a194c2ed065108ee0c6823a85bf0b2c16f42fb85d20bea17fc2ef06ed0bae17582fe86e70bbc1b9437b85de0dea1bac2ef06e9190634586408d071a2c34141558d8a0552329c6c50ca51a1636286b080171a14005463f8d0a18fa315c6bf0c551aee35f86ba8c7b1afc31e46df8dc61b82336c6e30cd9032637a80c88da31bd4379467d8dea19f2365c6fd0d9518b637e862c8cf71bf433d46cf8dbe1b9a35cc6df0d711abe36f86ae8d6f1bac35b46a18dd61a8231cc6eb0c7119e637786788cdf1bbc337465d8dda1972310c6ed0c411a9e37686a68bcf1bfc2f346cd8e02179a365c6fb0bcd11ee366847a8d931b2c23d465d8d9211ea32dc6d108f5195e367847a82ab196c0aa46418cba0552316c65702a9032632080c8801718b4005462b8c56002a313c62700151886310800a9af30d6c17a428f859a0a3a148c2cd0521106622f8418864f0bb4193432b85da0caa192c2ed06490de6177837898c70ed46314d77838635e26b9c1c51aed1fae16a87ea85fb0bc417e47f383861fca173c18705cd359e16a8d669a7b0bdc6b9461182f6184268fc5391a79107e1748d1e84130b64104436188d60d82199c467083d0bd617a833284d70b5c135426f85ae09ba150c2d505410a6e16a829a872b0bdc1ca438f85ee0e3a184c2f306110f9623483e487c711a41f1426985ae09a2136c2d704d9342e16a8d0a860f0bcc183430385e60c0a182c2f306090e4e17b839287bf11a41ef43e188d20f82171c2d305c50b8616982e088e31194238442588ce1092210c4670841108e233842286170bcc1854d89895234e21c6c2f70719349616b8d249b0f029403046598cb205526c2c5450d261ba26c1c17f05c9360632586e88617015c264830a9aff02ac054801c9afb089411387869af70e741db83b318a535e60188d6d08fa06526bbc4bf1a7600340d84133822204ca6bac1770d8e04cc32ac68b0ca9227e44f874d04561d5244fc229046a22423f5c5a505350bf601982fc87d710141fe83eb10411eee3f5889f0f7a09d43dd489f850209ec44f47eb850609e413f87ea9ad312fc26d4d4b895e352a49bcc5b073e33ca435cc6919ea0ea467f427d8bd617cc2ea427184fa09c2430c8a310d62184152884e8fff20343ff82a50fb1237e17a84f7091d228e6b488e9054e237a14ec2d505391fce018804b00c109f63f9827d04e6228a3f9c8af04ee24da138c7f30f8e09c44064d039a0a340c1b589a89ae7033c1c94d719ad635b26b7c24d003a0754091829e9adb012c0d8438d88ce11a41c64d6b898e130c3024239831a08e26b4c2ab0562251a6b3c5a505390e4617b83909acb0bcc25e8306835b12fc0d6429f85aa0a7a6b1c2d50b4a0a7a6b0c11b0295357e27b808103c5083616c820c97d30b4c0bf82e097c72fa45f181eb18112fa60fa81e717d1325e0f98c969abb08246adc5170a2a123a6acc10f02122f3a173c61d05cd355e5cc8109185935562f985e90b29354e0148d5189360bea349c6bf0d25192e35f864a9a9f0a0c2a24d4d85d204b468f86310d2a1936342864c9a9700f40ca4d0d899234326a4c61d030e0b926a3c61705c9351630682de8c231174308846e9a87060c17246ab89321aaa6a0cd370c26181269fc07103a119c637686709a7b03641ca4d3b894a065269cc0370329194637a86509a6f16842cf848e9a6b0b4c30d82e69a670b4c1734d31806a032c00e414f814a060c060414d829a055c0a74d2d88f634b42824631877e030c07345978dde18c22c9c5970bd6164a697c5b70a0934b636a86ed0d9134ae28f85009a53139c28046d78d1e050637586d68173050405c809a9a4f16e42a34d258af6040c136469d8d3a1bb43464d23802a003c0314d218176018a68fc49d00560efc17d4d1d8756031407346498dbe192268dc69d0dda18d22c4c5890b161812283c12d012101a603b809a80cf01a400680668a07014c0d844738a0e11cc28146639872096c62040cd800a000c33140cb819a032c0b846d38ce21bb4372420b85b2082a2efc46b0a320d822eec5dd0bd2177a331c529047118be31786628d2f1bb434e46238c461a5a332c6ed0cc91aae2dc85048c5318a435546258c4a1b4a339c6290ce51a6631286989a331a8437586a89a2f1a7437686d48cc31bbc3304d15894a12bc2548cf6840f0b64103465f8dda197a689c2f105f9344607e81010039343e07f80fb00390b9616982e49a1b015c0d84d0b857605fc1724d098cf61bf43784d0780ba017c00e4c9783ee07a464b4d0587fe0ff41f388249a07340c1fe83eb1345340e4d783e71349318e1cd83ad18c5) (ReplayFast.packedGroup 6 0x21ae0b2864b14e229d416a85f105ae17fc16988d911a609ec474858f04aa096c4358a7290872a140b2864b14e229d42f885ff05b20b4c0f38a7904b62a342c785830f12084c48f41cf85aa0b6416981ce8ff705943258a7114ea0b5416c82d3138e041c0e7c7f70fbe073c3e7464b85aa0b643fd416594ea0b542f885ff05b20b4c4fc816504b62a3432588431a7e2a142c78583128e247c0e78a7111aa07dc5444d3f908627e40b282591476009c12d8a8d049e29cc53a82d3108a34fc6a58d3b14f600c424e89c704ee041c3de4d3f9086059412c8a3b13f229d40b6815d05a607244e380c1020e02cc39b48438c9627e40b282591476009c12d8a8d049e29cc53a8843150a211433a8499151223540f48a70908b129412d8844908727e40b282591476009c12d8a8d049e29cc6ca8a748c9727e40b282591476009c12d8a8d049e29cc53a864b1a7e210c5428d95892a19d41cb83bf14f6360601e8d4f895e344a421c1650c9634fc4fc82591476009c12d8a8d049e29cc53a84a51a62210c33a4d3f94ea0b5c169885191d2234c13d87ce8c9727e40b282591476009c1278a730186096c546852914ea17c42ff82d30afe163c4288d310a8a19d413b86e91116192c0e480e5020e271a698c25b151a127424c8a7b06862a22428c25b0be217fc2c784a5108b2a3412c8a3b10870e5c1df8a7b03db00f4689416593f229d416a815d02ca0b5c1698a7903da34c412f8a3b028a04ac4218845108e09d415488610aae2142698c9f914f207b453a815d02ca0b4c6988a3b028a04ac16e88469a632a344fc81ed14ea17c42ff80391a7e2a142c785831a6134fe4fc81ed14ea05b40ae82d31a7607244e380c105ba02cc3ae4d319a7e1f620f6c1f903da34c269fc2d705a6235e474827311ad34c65448a7111ab0b5416c8d028ceb14a40618279047219d4338864b0dca0394140854484f309d413988d484ef14a40618277047219d4338864b0dca353c072427784ee09e446ac0e51b02151241cc397107121ae1458a7890b7124c6954839877e344c53d480180da023a339c03b0ce51fee03b81dc8ce712ac33947b78076344a342c4ab05f919fe294854483570b5c16c804b0355170e2cd85c28cfb02640be814a8cdb18642c840a38142028c00e459d8c321672147c1110b360a3a2cec18108e114fe0c18d348a270adc0e78d3e88330adc15788dc822b060c05281151b590b9e41783f9134d04560c18dbb00ee045417382e08707343c00e823f04d90b9e15c81e303f711fc69c4115822a10240fd42cf80ee34c20fdc1151b7601dc0c182e10572029469985ed041a068416182a30c3617bc2f481cd010636c4169818f059e07ec3da880110710b3e03b82b903c6122c16182a3039a020c169818f04b6096400e81fb06920d1406987b707b220043d687af0a7e10a443541159b7601dc0c18d3305c202942f6820d057206842f785e905a6045404b81fb83c6122c00e80d31b7904560c18d330c360b8416982e71b760e0c03b82c3014a17b410681a30572078c1b2848b03420a8c2f785eb0c0e36540e680831b62235404b8349068a007418380cb01a6096c1ec81150ff6372469f83df0d0219fc336868503f613fc4d6899d134e1064219843113410456440885b10fa21dc42e886f09fe0b3c2b281150a7e117c2ce82910cf619f437885e70b7e144c4c748d591b6241c481884b11aa23fc166859d1a7e159422f867d0bce144c476c36511d920060bb84391a9a1b04361867b0ca234fc09a81130ff11ede41687b71002138e0bb84e29b7702940c1814f1b76365469985ed1aee08326e4c40d10651fee20687fa9b8f371c66585851a01371e2c08587199d37166e088311b870fd44104dc187ee10344d44905920a10343ea4dbf8812101c1fd881c9b77053c4dc80a51b7536f66af842500fa04840f1848b003936ee2f6820d1b73012c6dbc03100c936ce2048db29b6b10ac3db4db3880e35861f7882481af045c0a240d381ae034c0b840338066019208cc14b1ac204640f149b9830634ca4a6c04b1ada12140f1800f00c921fe007801500c90e0e05281831b5a36c44dc82b9129a166c161887f0222241415180a50e52073403b8d5f03c60a4437c84f50cf626d411386f109fe182445e85c30342109c219843b012e26bc4cf801d07060cca6d8c2c51a8d36be0c180a51b5b082c2f68d329b5700dc04d4da9858a0b8a6d3c11b053d369641c842b1055366627881e089c704442ce842d0522366409a44e189c211f427141a9815606a41064da386fa0f8a6cdc5191b35368627a81e28b3316642e14d9f846608b444946fb8c161bea6cecd7f0419366e056820c86630cc409284229b2b34cc2f585ed1b29195632a81349b33194c3404d97806a026a37ec4490bda17a4056832f041a0d8419981a303421bf26cac19f041a05a41374d938992015c18446fd86fa0c22335c0ad0df918ae315866a9b2314641b4402f805e12843394d8f805e011c00e4d8d898a0c22339c3d11a25189e025801c81eb045c08c8d0681e703d407982390ce6189a697c1111a5d362e08b8119003934be1578d2e9a8f060c6a346dd8c7e1b726bec5730c0935762f6820c9aa301340314d4d8872182c1bb4d458bea0a7a69fc1111a5f166c1484d0389e2077a344c6d10d111be6103820d0a2a)) (q (ReplayFast.packedGroup 6 0x17f42c683b707e320741f888188e7f20441f888128d131194233882913fe17bc2fe858d0e7d16fe34485be8f6b11a4233894a8f6311a4233846b06060c14242801505e91cfe1f8882a871b2d7c2fb85ef0bfa119c569838d0b1e1cfc2ea85d9058e0b143d887ed105610b43da47ed95a60e342c28b6e8f6317dc0b585ef08ca17f423387b10e1620a44188809086209d413f88190fde1f0c2af85090f5b09b41378241034e123a39fcb5f08ca17bc2fe838d0b1e2dbc56987ad0e7e1614418473f88ca119c324815f02ce10ac214881f01de051c0a4809905861f6c39f8229101d1eb623385ef0bfa0e342c78b6f15a61614415438d96be119423387ed071a192632487ad105210e441647ad885a10cc419438d88ca119c2b08551071a2d541cc8817103210b43d647ed95a62d7c2fb816b0bde057c0b385fd08ce1fb457b82e5029605240778257071e09b414e8b550fea176c19f8b470732104c40b47f588ce1fd440387f9055220b23f6c16b08ca17f423382c704a20b0c13687f510521fb4403882d04ea10d4415855d102d1fd623284670fea20cc40487ef085e09d440c855d10611fd62158429101e1fd440f82750aba36924ffc46908ca20842f785fd0b2a36ca1d5c3ab0d2927e612f85d493e7272c5aa4633811218e431949ed815e0da24f4c04b00c9276e0678394871f11a4233838e939f230c51649cb8a620e321c7c0cf071d252e17b8d1e9227013418248c388d211ac1878a19063a0c1402689c0914710ac4364863856a0abc3fb47dd89ce126c4ed47af857e359a324c7af1b6a1ec217ec3c705f914e6353864288f701bc045432980de139c1944457947611ea1d5c64d01c90de6063852b06f10026004823a84f3252c4a7842d10c5073e016853881b3073c12989e901b2093c22b82791582291456383ab157d09e622b824f039e095412989e901b209e45078adf0c9626f454c427984f227cc524864b137a28fa13cc5f109f617e42eb864904f20eac505427985a6192c13c8a970b720b740fa88ea84f3031429383bf0056033416c82d303d607fc3498279118d1a4e16b82d911850eae1d586930dd1192650f8ae90c9626f45504457849e095451a8afd15b2192c4de8aac839f09544f68a15039e28bc56a824f15f2192c4de8aaa839f27a40e78a07049e282c46a89bd13fd073e46a853b01b20b542f885ff05a63624129824f039e28fc5508a95152e00ac1df80c508ae34740728107139607242c78aa90b06228a22bc6490d22107a0e7c53b019a0b5416c82d3039e291455f83bf03ce07fc46488c7118a0f6415482a711a2115c42041cf9b1226f45248ae900560efc29380c51492033416b82d903fe244c4e78107039e09e43ee49138a7617c416b85ff05b20b4c0e4858f15ea160c48f89f91225285658d88d51532093c56f8ac1137b033416c82d3137927a606682d905a627a424e84991636093c46a8adf158226f454c49e993d2126c12a89ed819a0b641698b71049e235457e8ad9155a26f60f389bc93d3095459049db85f6140636b85008d271a4c20f49d7893e13624e9c041020e016a1d5c3ab0a4e349a4dec1ff05ba231a11bc1ff046d21ae2c185448dc302ec03341ad89d21b820b6c06f08260caa0aec10b01c903360d680cd02ba05b44358a2914e600844f4486b819a29cc0ae816d019a21ac4e980211379274e066886b0626275a0aec15d02db29e40b680cd068a29ea0f2c213045224720b6c1ad068a2c520aeca79035a03344358a1514e60574597831513d10576066816d02ba29cc06089ed151213a427381e50a3e274a0f2c9ff03ca286a4e9c0cd14e607dc3b280b313a60cd44ed49ed819a21ac599831713d92a265448493019a29cc43589bd0a3e07dc2804a8d8a3e134a544c0cd14e621ac36d863d137a2a240fb8313019a21ac4eb8a9f01660794045806f164d2a2636d863d0daa199403681f103a2022c169851f043a239a50aca79035a28541a18b14942b0d0c54449bd937a0c5c50a4a8994f6033253cc0cd14e603340d6886b151229e44f44a89835a0334435831d06222cba0d6c0cd05ae0b640e281ac950b15fc26c4a7b90d62c0c539831713a5234e13d828111a529e6187831d13ad29d600681949087077c42181dc94e7070c0d54a71910a08744454a3b8d9e15124e3c06d0115079616a82d909ee02040f2494789d60ca2499c40b134523661f989ae8e6b1cd413a873690d70b5c16c88458992015c0d94843890a00540d94839809a0c223ffc07109d60caa3fdc06f011d14e60268d20849b14c42b140d985aa0b5c06c8539049905964b9827b1269033616a82d302ca00dc3258a71019a34ec0e487ff0ff628ec129825914e629e414581e711b11ffe0668165006e34ec0e489c714ea0b7453c824f04b2096c4228a7314762a340118d310ce903360b2864b14e229d416a85f105ae17fc1698a85019a28ec12f825304b22a342c78a7314f2160c1458933128e09cc3ff40cd94ea210c066825b05ba29e2066c843150a29d42f885ff151a163c24a858310d606440b2803714ea0b6441c82dd14f2093c53985290cea15143728671019a27e613987d904221f9a435ca8d02ca192c5388a750bf217c46a58d8914f62a2401583bf0cea29cc1278a790bae07bc2dc890c90871fec0b2864b14e2073c43580bb1085) (q (ReplayFast.packedGroup 6 0x288c01c8323127a098c1298a0486470e9c6a78a1285df11ac234830b143228241778a33007e17bc2fe81bf0a3e0c8c0e1825f0b1e28e42c188be86470c5c4e042ef939e0d34509401f8bee17bc191801f13f20bba1b6c4b503fe098c0cd42ef803e0c8c177825f06da2dd45b385bd0a810db61b685b70b761b2a1b6cb630b72096457942ef803e0c8c2f7803f0bfa097c2c7815f0bde34cc177851f16ea2b5c2c1890d045625da177c82b137509e65a5841316b1007e530832314d2007c53785b70bee17bc2ea800513ee09e4177842d06da0264534803f0bde057c28f890b0f4608a4699897486db29a401f851f11050bbe534803f08ce147c4d9427994d200fc232851f136d001e0038882803f00fc1918a690926298422b85f70bde11940af816708ce095412d8a43053a052452685db148e0b940c685bd003e09e452e828b05de14ac520838d14b2139c0fa8d2c864700141a589cf0686284a00fc9cb0aba161c4304005800a0ce400f41ed8262023a00fc03f03da001400f833514a107b60f68005066e0cd401f838d06460c6454e4323866a00fc1b68525105a0dbc191436d86da0cd401f84930bee17bc2fe825f0baa163428083cf08f2201a1e7c2e909d2062c1e7865d16ce1a341d98d528a0313a40f8818b09261bac5898b250b6e1cb469643cf80520ba427481f103161b2432e8d2d0c721a34400843b1aa50dbe274818b09260f3c174836f100e2d4c1d385270cae354a1e7c4e903e2062c2498b0f0dd60f3c589436d866a0db21e7c2ef0b6e149c696436d807e16041b6436f85d20ee40d686d71aa50db601f832384be0c6459241ed807e00143d88313166d007e3fc830f14a9001e4d9842d136d00160f683230a020d1c01f8029003e0f1431e800506822c3a002c341092600a40038001000a11a458586eb09ce147c0fb8d2b0daa1a5c32e832b0a4e0dbc1b68b25079e264a31ecb1f079a353a280c1ed007e140431e831906822c7a365c25915f518f61a381ec8a8309645804501864600fc280854109ce124c232846b03ee34ac36d863d13da11ea2a0c25f169d140601f81ed06460f1428081f70a822cfc28f834116160e9c47a4541878a0d04273806f05da00fc24984690a822c3c37585270a3e34ac36a86970cba0cac38f836b0e49140601f81ed06460f3436581f70a011b2e2738319161514060f68323079a0e5c01f8493078a1b2c59f8b0b05de147c2808d528d9717f429d85ef03da0c8c2c683cd072e00fc1e282ed0d96124c58786eb0a4e1604695851f0daa1cac32e46cb8a3e1f722b2c5650d95207e27881e2878b0f141c7432383da0c8c1a08a51061e00fa191c1ed007e295439f89c506820c7452841ed83da0c8a3fcc73f063a271222bc46908d612d42598a3d06162952191c03f063e0c4c4e2873f14a907b60f6881f06461fe4419803f0bde17f42c6868908ae104c18f831313c61cfc5954833903e07b419187f90d1200fc2c0846508d2119c5ad8413080e0fd44d1482b8b02161c56e47f9807e0c7c18989df0e7e2ca2375c46908d612d42598a7f06162c1a191c81f03da00fc2f785fd0b1a15045858b250b021bac53f832308af11942348467134a26bc1f9882a864712d40c48581075e12541768413161e20b4191852508ad1bae234846b06160c4c5834541863200fa23cc029092e11942338479096a12cc37587f907720f4c17d8999133e1a4421585408ff300a41c783970ff11bae234846b15220c2c59d432388ca11a42358323131a26141f986ea905b11a423389da903f00fc18f8812902f1cfc596481393ce1cfc1898b2c901f094c55d480788d211ac25a84b307e32a0c1858b2c83db0fc412f81ec8feb13c428641ed9396020c0af816708ce298452c814714ba104c0f6839910d907b652c8a6113962974209808308ca119c0988a4d0fea265c21c899b0ba20d5425581ec8feb272c3dbc39914b90fc6041803f02be059c12f8a61028e0fc42ae825b149a291c0988587109d0fc612f825b03e629321e5c41306f100fe01f83f1163100fe1a287b70fea0f1c5aa803f07a2299408489eb0e7e2cc41ee83cb16be1194234815f02ce28b40a3812d081221d23dbc7f507e22c6425587b707e22c643fa803f0d0a27ac0838ad28feb0fc458c87f5100e0cd45a34807900e0d045af4807807e104c5aa868914ca042c56947f99b0a0bea3fac03f0bde119423485fd08ce16343fa88d913491fd6232846908ce0fe449946b18d3a1ac23f7c4e70d5218a435086910656000435847ed878e272a39fc46908d6244a1f8c73f07e11ede3db8a648d130f241c743f1861a2cc20d6c1f103590eae232846710e6266c21689a0871b119c2358371810213dc17a434f80560eac20f433d802a026a01fc03f067a27cc2fe85ef007e16541f8433d807e17bc2fe87ed0b1a29941f8838f16a900fe1c689ff08d211ac3f782f1079a0f2c1e0834f069a0cf45328b6f0d122d545168b6b168e1fd4177837107ba009c03784e709322cc41858303060a2a1c258803f03121bba3f7c9ff07de1fba3fac46908ce0dbc2948b551a3e2af23f7c7ef0bfa17bc2c689ff08ca0fd441847ef96320e344ff83c316aa0f74598873f88d211ac18d8305009a27aa375c46508d61cfa2a0c6cf0a810fc64ff846508d2119c37583f08fdb2dbc4ff85ef08ca) (ReplayFast.packedGroup 6 0x5cc4dc86f5094a12b42fd858f095e0a8c0c88259049e0ae4162851104da0554058868b0e6208cc3dc40b189fa11fc248850f199a330461e8cab016214f4174802b083e0634061873f03c61a3463b806b0ce21974310819904711a2e13d8283110d02c65678ccd15a2330461e8cab016232321e7c1930122012436680af094a12b42fd85ed0b1e12bc0c88259049e0f3c36d868b0e5a1d62345cccd198230f46558bfd00560efc345871f19921a5431f833708f6331a36dc5fb0bda163c1e786db0eb31ee411887ce8db71cb436d80bb17611cb6140828311151b6e0848c3c8d9b0644146467580ee081a28dc7cf046a1cc2288cd9f0ecd09de13b821f0462221213bc88b0436231a0c9c4a5095a01242f685fb0122163c66582771212064c268c2830fad09de25284ad0bf617b42c78d011a2a12440c88ccb0bda13444dc8259049e31ac658802b077e09dc33a888a89a317b42fd828d1a6605646658259049e31ac658826d00560efc13b8887112609ec3dc4091812206442f684a5095a17ec2c7890909a22242046c08d099f05a4060446f862e0c746764091894a12b42f685fb0b1e02444dc8191099a0f3e47482311125024625284ad032202421d3c8e904ff08d43b340918bf617b42c7809084771d9c11088ce8383006404d41b7836e088410f875c836f231c11a875a812320cc11984cf0ecd012602481c1012207ac0fa81f70bda0b8c23f85f50bf612b425285d70b1e32e46038c9508ae01dc0f0820318f606dc11d827f0322106413a88a1047a0f3a13fc191115908ee0fa81f7180e0b8c115822d09fe14443c580bb0db5024602481c10bda0b8c2fa85fb095a12942eb858f0122239c485890904760b742dc8ccc8477129465c827f032502462f6823b0bda12b42fd84a50b1e024417185b9199a0b7447481910ff102461718091047706442374091895a1294257848109fa02440c8823a812333a42db8ce30692301c19b8cdb00de334c014872d08f618d431f86970d2a0cac38f8411072e0e9c69e8cde811b11fc23e86031266030405380a50a35000604880010119193e0268d648ad308a411288ac8a2308ac11684ff044e1d646a188b088df22540aa82311a8623aa146c23b0eba08c43a6423b846608d4445418b82fa0264060411b82360a720aac89504661da2058c0c30a5213a40c58521077e00ac17485b70b6a107c34686950ce2144432e864d06de08ec360864f0ad211bc072828d06ee1b3407b813502aa02c43b1472d99d2334c62685b70056107c671869506920cdc31f8c0708f6336a0e0c049038212b4252819119960b742f682e30bea175c41d81f303ce308465387b118fe06dc396886a9077332c16e85fb0bda163c47487f991160a0c3e747bb869203023a0c0a5040d07062528ce6809312b402481c10bea17b42eb8191099617ec2f6858f0a3e0b8c3a081bf115a22fc14087c48e8307ac0fa81f70a3e32f45fa8c870f6231d40dc88c10b6e0d2465b41c1895a0702313c21d1199070628f85ed099617ec2c789090a3e13440c9c1911121012625681c103221fe40f385f50bda175c1718049118606fc31387b1191d012625784cb0bf617b42c785f50bae0b8c24186030c0208ac1168215044e20ec3a08751112e22bc08d8da702fa029414e81d502e203440c9823d003a01243dd888999860c745d947f9899617ec2f6858f05c633ac65d8583037e064420cc8bf045622ba0e0c191099617ec2f684ad0b1e17d42eb82e3127a10640e0862710662242313c1b9037e31e20e0c4ad099617ec2f6858f127a17d42eb84830f620a7c091811f0ff206fc0e08bb30062189a20cc4191112133c11888e89113222c44a82a9111124f66758cbb0b0606fc449493382ae058c060490d82fa051241dc22b0e82360c45882ad11491fe644a883b1112055c08d82e50ff120ee15482af1116360c41d48d9809a0c1a461c8c1056622b244fc529018608ea43ac5190c7921b61ae863c8f6311fc23e87b08e8308ac116886b05ca060c3ac82b70e8121ae45882b7107920ce266889290570c74608480782fa0302400c0c306dd1fe644a883b056a222a3eec22f11cd106648588dd08320aa46c188e68f63080c0d7801503c11cfe10181de8833213420c890a8e5b026444f8d83115a1d44116888a8e571254435436d83720db2280c1bb13a506ae0d58d7087d70fac280461d80520bea2afc4530abd07460f881d081ff03fc30e42fd89560bf2147c2af051d1c960bb8d4c8e3f0ba46a94631831618c2365c0310d95074603684e903a11c2637c81dc8dd712e425d86048db712940e546d780ee01cc10546cb839234ea364c11d0841015602a83048caf05840ac81468c7b1304183461d834a09ba053c46b014e05c22c6c709091d15062bf8dc11b8514ce35b86a88a0334144188d0507da26a2259c1870c3a11c223cc5330ac5115e03b81e2879f0a740b08268878b15742c9436f8a5208e21a6c3971b010c2e1a6831f06150d3639f8a810647012c0e18db682bb03141cf815c85df132c00f84b3096a0bbc08585fd099617bc2ca858708ca20c42348d60861711a423589d906162722177c46908d62b141858a7682d701dc0f0401f803e0d2400f800513ee00fc0b585ef0bfa2824177826f13fa097c2c78a390b060c8c1e688c314250c8e12f8a39078a)))) (q (q (ReplayFast.packedGroup 6 0x8ac3a7876d081a25ba445c1010e9e103404648418696053a3b6c10108121db42038835045620323b6c11508da36423b2c03700d11b3636681f503ce323a366cc8703d632ea173cc9717c506662fa85ed0bae0d4c2ec411b857a091408d41558d9a222a080c1990fae225c0cc87d7020205543b282e7030e1db23abc40311e905563ab81550332040417383670ec91d5e37a8154879f048c0f04155833224240cc89030332055211cc15705c906660808239079e066211cc23906ce04041e784090ead1f76276850c8e3311540a6471789e605aa382c4b909b10f3e1e7823887f3087c420437f9192087c47042398bda08e41bf85fb074f15742c842398472040437a81b68473040411d8239081621d21bfc101036e08e41bf83a7030e0ffc43a43a782020dfc11c840504750dfe46482210ebd040602485fb0a32145c1bf87191ab60e9c1fc8705020223f43eb83f3115e240a382c7dd0e0a1f5a1fcc37f074e23d41b387d707fe240a1d3c37f00920e9c3eb87191ab617ec38b890307f22424457c54d0cd90fe638c8d5b115e0fe447e48af8a32145c08047178e32356c28c851702020fcc47e41018bf60402382c40b12110e9e1bf88f51b220dfc1d385fb00921c643828d5a874f0dfc1d387d68e07091414e43a786fe1014484437f8e060d9c1d38703030e145428b80490bf61c141bf471598ca0e6c62c47058a9e19b20c3c1871a690e9e38183670e0a146c382840d074d1c1637a87038a2a145c28c80490bf61c0c38b87d507ee100c47d810111e51c0e28a85170a3201242fd840907f60fbc3e9870502021f421efc45b06a909060cf824104d50dfe38182350e2a123a080c37f07c60f7c0808306915b0bdc17983de9143234c46b47058e0a123a38bc717091d22763eb889786ce1db620489028ebb17b42fd854f0b1d1d3e08a874e8ea31024479474f8dea36423a6cd1107c91c0e381848e8a231444484444f8896108a117c07b03c108662278936841f0864117874d0446083c3b6474d8eba085c3ad422f84321d343a782110ea1086644b8225045e0864463489794e208a41098896912b0c3c5f743779aea0dda449c68b12112226444890291231e7c11289028d9b144411386cc911722fc11287a091131e7c1098926910f17b42fd858e847708ec3bac215045a1dd2442c215045a1daa43ac875045a088446548758ee208543b1486b82ae108241dc80b04521cea419c409102b10344da47f9850209cc4a047dd86ce240a0dbc1e5036d1ee63ee87b88fbf08f43d746ff82ee0aac37f404989520122313c1e5036e1d94173c62711cd09de17384fd04ee239c10b88cc8fbb085411587cb8812246a3dec7cf0f92087c3eb47b18f621ee610a822b0fbd1ec640582110fc91e1e1f989928ed3032c0824767862e328a3acc0971a1d1d5e4728755843e232a175c4b705d51cfe081826e8ceb30845c28317182d19565e38cf7062233f22cccca717460c7464e43cf8bda26e2173c4fd04ee2242089c1130caa166216fc6f506d10b2e2a082df11221d9410c88cc851b134414688910fba1d920d7c1af00ae21d2024c19100910246115822d0f050236115822d0f11018608f8d068093023404880490bda01841e784a50bda17ec25680310b1e093c16589e904d609c2165c03109a213f405286750f620b2c05f84d080c3023402485ed05ce00b469989b900c202e2173c091011a02ec268408d81220b9c0c8808c8d1724ac10987a0811b1a2c04646cd8eae08b445f428385061cea362c24f04d902360c8808c8ceb1b345ff81e9191d106660081f7199d023625284d1011a06142f685fb095e12b42c784190d8a19d4396c68703ee1b6e5bd8bfd063a2fda366c1f703d62f82362c22b044e1ef420588aa85cf024417381910d1717b44dc86f51b221502173c19105cd07960f2822b045a08543b646758cea088c141880a8ceb1f1414088ac85cf129402480910bf617b4256858f049e00dc268848305ce09c413680931a1d180e1fa840110290b9e26884af095a02f42fd85ed0b1e106401b84fd014a120c23f86030c021a1c34587b108ae01dc0bc82bf02e219d468883671b660b9a20cc4190446089c4b9468b8d0e07ac6468b99063a3222343c889199519d6115822709fe22c2307cdb31b8220ba2dac92d04261e8a09dc075027515a63d0822912e51596266889c8a8315041168215044e1d3a268c4d10d8a08ac116875089fb13f41158215044e225a27ec4fd115a084444d41af80ae06ba2afc0a90ce905e60b18179040d15062a08755041e1dca2a0c213044a226a29ec73b04261f92287c96d0422249a0f2c1e50f0e08443b944fd8446083c48e44d18ad21b143aa44918a82267a1e7c9b900cd0cf6006833c827704ec04d42df85be086c119875a859701943018601002a011c165874085bf1d34110888485970a5437c42398e6208843e441998f9e087c3e4419384ea1f2a0bcc29500fa1be2058c29503c5024625684a5016202442f685fb0b1e1bd4484890302ab102c3eb4091816202440c9804911ce129425684af054617b42fd819104b2093c448858f1212183c2688ccd15a2330461e8cab02aa0b7c0bc87d682ab00ac1df88f5018614a430782cb092217d42f6850f0d0e0bec2af868d121619c42da8565047102c6048819300920f3c2f68d3302b2) (ReplayFast.packedGroup 6 0x151201ec02505d2031401e8b67093a149c20f868d0d2a1a44338864d0d9e0394073854502562bcc1278abb159a09ec1b7403d818a095412d8abb15e6063409580e70c8618841f886cb13cd00961cb83b316ce097c4e58a6107522d4a00fc0051626205c232846b01760da2005c0051626009401489e7144e072437040058bde119423485fd068a0cd41a18a2716862d8c176806f09ce007c01f800b0042009c4f380050b221d32005c03d1a9e0e5c0928b2d095e0bbc5b387ed07a22d4c53080c500162a0c0e2855d1ad1002e1ee8189008a002c356852b05fd0bbe0928b2d0932149c3778a83096e0bbc0628a610d122d4c063880e8ddf12bc32dc1c5061712fc26e401f803e204a177c1890ddd007e1a28a270996007c01380c506862d8c24982ef066a2d0c273806f05da11a4233846b07e20c5c596830b03120c0c182800b090e005c32d83950a4e2d4c5b3852b8a56095455d412588d211ac09248178f6a279a017c30f102d0016530802f00090fc6234846b0082010c1f847b588d211ac18e8311007e049459640c5818a030c3da45278a52149c3dacabb0f6a2d4a2acc1591a6515362ac854d091d26d616c85170c0926ce1288d24824b12f41814121824a04824d4caf115c20eec52549a584b6095414e499f83060b82364c52f0a621b221bdc45f08c22c245868a11018e0dec68c89848243048400e45af881a20a22d5c45112f1049e09385ae8b4f169c2d5848e8dff003c37f4573897615cc247403b80760f246894999930a13ae09686a3065b1ae421f407188c6117c03884eb065925b64c6896d1325265600b80f0930b118c22f89849327117c22e899286e7117c230852706e514ce22f84610a4e0e8c4ca853306e5265622f845d0b6e0e8c21e49938b6e10f24c6c46308be139c192498580de0c9a4bbc12d06ea14cc21f4971825a10fa1bac45f08c203141ba496f864e25b634b86b28657139c195496185ae15c4302494780ae251a4a7c56f0b1d252e64c8c9b062e2e724a3c4c9060d0f962bb83e487030bdc1c08d7e8a6f0a5c6d044df890a11fc26f45358a6e14d4302452d8a5e14b4302456d81d603b46bf456b8ada15ac24749438c361bca4a0c47b1a360ca2474c56f07c9226615e8da6912f131430247a18dd613623c1cd93041a146444b475f803a35fc025820c81231d7c0488235045223d23afc75f0f051e5e3d0822912111d7e3cb822b0ebd0246470809112c1220e474808d12e505d623e84850a1903a60ba82b7010e044a071c4ef0a19000e074800301c51fe615488828e4b1c943fc486790ce25c421989688e7f26b44db843310f9085e10b88988a03008c28044c38c2e36a2120c5750481046e2d4811a8433168c10c40f78af61cfa079c0f701e506be26181ae80cb004400b8064927b00c448e47518ea21f42371c6e31af60ed41cd8c668437086c4ce493792be2194216895c884305842104931887a248635b868e923b12a40ca421b8436206c3c3c3e71045086e1ff8786842f086c10b8231124d226644c88aa916f0fb445b490b897220c625284dc8fd71fac41848eb868e1762473cb81061e2e0a46ec071128d1bbe02286ee91b712e424f84dc843725b410d891a913322ec10f88988ca7194c1fa8407116d235e0db85ed0bf622f2469c1070f6122c6673831d19a9228615589309063219c4a182ab11c920660c7801c832722840c987d8854b22c442682a510bd1db66df876d1032100441848cd87ca1d3242ec31118291fae3f5885d054a212a461c5570b1d22f62ab8590917310243ec48b185620a9c46e47eb85620a9c46d475981261d621e7c7eb079e359a3dcc40712091c9639282a9056a2172392c94f054e2202341c7250d0634ba0cec04503391c6607787188f1312443a6477d84422482223c4470ba91de611e87b905390bae02282ea8e6b00b403142818efa1cd4140827b0ef11df63c4873d04e61df2412c34909650876412821d046a22c2412c8250f3d08764b6821d124d22c6110891a915f102c48d48258ee2087c3c2476d881a1db23fbc0cf07a51e9e3d582750f4d1fa63fb82750fd1018609180608ff3219c4a182af12e11fc63f88275101505963fc816487c70e041f140ff81fe0e0a40ec81d06320c7c5da481d99a60c6c5dd46038c060fdc20684031329180e301881d07d2209244bc4c10605133e0ac84ce912725d443482af12891d366d98dc4892322b43a643eb87d636fc248468180ea01cc0b8405180a20c1a329c8bd07de22e22b4c07d02e106de0808569036e17b432989b90f6106de0808681042217b432989b9036e25cc1b38889881625b243ac23d0f5e1ee60b0826c8edb1024201899e8dff00640784681836e15a4495865306ce1db2329c8890f72040410982150e75144e21c851310ea1a040fb86530dfd22262b487b902021ccc11687e490eb0adc2898d090b851ee62b481b710ea1ee4449487583ca04023dcc6f5081606dc2b485ed137222223b6c40b124d1d3e0f58be6847713cc0ef41b7847615a41b381b6847715a408087b90bda26e40dbc1b70476102c37a88748ad304043b6874f0ad2225c405882f04520d9c39d48978ad21d3c3b68101045608b440483670e6d222e00a80ab0df120564b682290f3d15a640a836711161d3c080840d0ad12056445876d1029222e44583670202)) (q (ReplayFast.packedGroup 6 0x95a13cc46711e209e447c82c7029509e6232842b11e5052e23382ef04f2052c12b88f9085623c212bc435085224020a5c167084e0bbc13c867d0bde119c0a58435085216e46c1822912d5052e0b3842702be052c0a482ef04f2095c33e836b08561e642f78d8306f308a44b2436b8bde119c4cd82b30de6257212bc38f08ce2bb41a2833b06962b8c5738afb0742104c3f7899b06f216dc55a8257160109e60b3842702be052c232846704f20dac1c6834506762b8c2a78ae686d71194234846711f623fc1b588f2871b0bbc13c874b0bee119415982ad0ebe104c217875912920e3444c475f8bde1194233875e84f30bbc213815f02ce05241c7814b08ca2bb43ba834506760d2c58782790b7a26841dc825f16b51dd62f7846508ce23fc4d882b30ebf1bcc4b4475988ca23cc2f78ae7055a0acc4a48d0b12bd1d2e232846908ce26ac4d8836b134116e63c984350f390bbe213815f02ce052c2fb85ef05dd153e20983a1132d151e1ed882d07a50aa6229855504f909ae43187a905521eaa120c19f0482063c0c880450e1a1c8a11cc2390ef209b42f4826a89d3156c2a7844e801314a424c85b909d2151c37286650ce2002239cc3291a2e34a2394c56f0b2103a621980e88e4f020427b81e08b17110c23881591b45154e25f84a10b16162429684f5089d122625f84888983130444b40138026154a391c0131b39039600980e48a9b004c2a645a78026169a2b9c0130ae5048600981208e43004c3af471f8026362a2b5c0130ad515b6009856c8e3b004c3ac471b80261eb2387c01310310186009806081eb004c07a40ff802603fa051c01301450e0e0098382859f004c167470d8026356a385c0131b1d1c1e0098d6e8dcf004c373468b802635022bfc0131a6d15660098d0e8a27004c688448f8026341a00ec0130039113e009848e88771dd434544378afe1ee21cec3af07390fc62d1844e81f712741f8404581f601121bbc0770a6d06360098d7e82ef05dc1bb40f3831a03ca172c60b0a2509ae0ac82e484d309ac13485eb0ab108e62f985eb057208e414e439d87660e746774399875e0eb41cc8cf2886310c421d843713611c0e3818bb5062e334a381c311061e2eea2c6c317197d149e03181ca891b2ebc1878bb089170c4418e8cc48913071c26e448386c20da2200c61311850fd630d82e3049e1b821f4c31d19410f862b8826e85ef1a3420f42f38be61762178c8d7046d04ce052852680370abc099401385e60bdc2008013115a0f842f5815908e21c2a009c401091a120c24584890e060fa42c68723002616743a58727080a1c6a009c40105e20bdc00983d304be0f52009c3e90e1e122c2448483091a1634200801b05e2004c17b871b01e203846318c550732314a1f4c40107ea1ce41f443f587ee0fd43864703891a120c245848907de1f62200c40107de100439487e08803100422887290f8e1c8a200c7030e0e1234241848b0912100438f87ed0e35100639084010e521c9a381c7030e391c1e22883e987ee0fa438347298e161ca422887f90e0d1ca638f84510ff21ed2385c71f0e16102420687288e171c7c38584070e191fe6201871f08021c323f6c4030b191f862468483091612243ecc4090b191f1e1fb870a8e431c8420687068f6b10343904797838a06c217fc23d04d609a42f982fe8ed317cc2f485908bbb184c45e419d896e06722b0c5610bb91d2e17882f701de0f5239ec1e304111ce617882f70aba0f4a38fc56f1159170e15785c28e2b05840ac81488e070fec201870a8df702b42ef46ef988e312c2098c488dc315c413681591a69045e08b80eb029118f66cd863d04191ab61b289468d1f14d41c94689809a36da337c43902ee1bea333c4c50ade20e2330c4ed09de1812288c51104ed074e0e982e48a230a340db823682ab0554288465385621d2a307c60f044e194a32cc4ed09e21c0215ac223045622ea153c893054e217c15a8950854f0a9c3fc464f87fe269a1f1c56f07c5190e2fd85ed0b29154e2a58553091d176e0ad820a81cf186c073427f901a08c43e3408d91061e5c046827e8ad3096c2c944d3841a12d602487dc84eb13c413a41d382b608320c9c19310050026145800903a509d640f81df00f6083211bc0a5041906e60188062833706e428f81f7096a124c28281ff0cce1984312866f0336134c13a82368a8b0d6c4a3452b81921962183c35b060d149e0cf820c826b04441578134822710cc089450583fe07420f6c06f03d90fc61dc861c87bb11a46be43d1906a0f44406822b0fb10f461e881150e790f4641a822d0fb10e7e0b2883485ff058414e42ef8696176a0c9c81b03261f42174c61b05c5064e0c9822d0e7108fe2d487028327064c3e841f182ea136a0c9c81b042a04543f0414185862fa2092c1dd00f615a2073c5710b29039626a84d7091d03163b48170804b0094428408b890a11fc26c4045847e09a201fc5f5053900f6059808a8073009c095808e805f0d6c327402585b6064a00fc715076a0e7c678400b807234ea002c0051626002c01f87b5005e279a005c0051626002c012801f16860e3419d8aa7144e01b419c8b6309361c7c0f884e9007a1a3c530814104be09642828b670b722bca00fc00516260094005801f144e01bc01e8a6104be2d9c566849d0a4e187434886cf0b0a) (q (ReplayFast.packedGroup 6 0xb8c0ad8d5c8d9b029410680490e1a065400780310df224cc11f468f83d63252302c8a7113620fc45d82e51181028e07580a281af035c07587228baf36640ed8274866330fc0848bb282cb0b742eb8164855b0cc41168975055a2512198c77f055a1e2a06bc20d0e46056c06b429f813601a414f80e90d9a1814109822d0227249c20587e481d3020c15b84fb06a60cc4347811301d1181630282150e6609ec3b541db83b6052a347c2b70c0a085408984ff0eed18163a487810f3e1e8c172877281d3084c496885501d2249215bc6050d1e084c49682b710a91a3e3a482b70f451a2e0db820d0156082403d870f0a96011414086008d032ef40f58b9a8cfb32440f58cd4854b0a942d6c29f0b5a052a33ccb97021e31d2083cb9518e2041c6124249841a1c8c0b4807b0492078a33bcbbd03ee2df2330c0370dd914d616e8535045a0aaa329c5570be61002155c869056e0aac4ba89450b4a155a03ac075013518ce27685b9841a1c8c0b182090c2e09d412187ae89db145c2764405973607a45be42a58b7208ac15241459706160c5c340ef895205145f484ed0416185c27884590742053404680ef073e1014048414582c6056c2b681448c2f12a43fa405380a6185c387454b8c661c3a29ac54b0a69191612a89a504da210a300c60103ea07cc5ff44c18982301a153c2dd0a6a08b4153463987421432209c41303ce07cc5f04633903e185e08f8552873f0e7c115883a873f1cdc116880a85030e7c1168280822708b410a87450eee044c3b74605845a08543a282b70eed18065fa81f71975104e5fa81e9190d040e2bd810308260e0a2fec39f0456175a2fbc1070c91179e0fa81f317fe234c5ec45b98b7208542f345b98b7221a22f3c9150556214a2ebc46b042a179a2abc5570c26175a2f7c0490b11179e13d890e8b730adc15589751ac625122c4c1b70eba1c322b9c27b0f4e0aac3f4455383ae052a2a7c54f0456228442c454f854a24d20a5c1910295151e2f985e90b1d0ace2a382b3056221ca2a5c2b30ca5066605281988a8f259415b88648a6b1d1c15b878a89db17ec2f68049036e13b43ee80130b1d134e269820d0bda17d40db8517002623aa296ccd7063a2eda280c31d18050666269820d0a1606dc386854b03310e862b583a083a7236c268861703a513062c18c0a8977186c4eb4481809a1cd2235c91f042a25ca234c5c907550f8629f84e0873f05943f8839e879b0f8413784bb09b10f2e27b854d09b10dbe1a28c1e819303242f3426b8e4a10241f7826b104d0aa615483a0850f0b7449c42858b4e108a11cc11f003900f6010803c845315cc24840c78dc209442334089847a0ae411c405383aa048c6a2820a809f014c0278170804732ec6c083971a96008c627825f04a60f241e68ceb195a33846728529018e0224673872b0dca0cd435383cb19b902262c281b50d9607145de8c7d021e098c142836f0ce219da011cd4b0112339c36581c5177a31f40118345066a0d046048cdd19ca02cc037812d0c661402044c10b1b020e5c6a581b508d20cd41a2834119ba3024672806f004e04b400186470c8a18e433c808904520a1a234c5871975119e2b8858e88cb02f41674005800a154a21ac005098110ce00286608863001434740c5800a0312092c005024910be00289b4885300143d04413800a1a021f5c0050a690f9e002852c877700144b043ab800a1baa167c005059d034e00280d2874f00143854047800a011a1d1c0051ad506ae00281aa87430014345438f800a1622065c00501950e36002860482e300140b8437990120f9c402436b86d60de445a83f311650de61ff88b686d71efc3e083e70f850d3e00285c50b9614246b5844e82df1ebc2b1400588ca11a43a680050bde17f4365859482bf14a413188010da61caa0a5c23f089d00160a5800502de11940af846b0f760da2177c4a704f1052e0a585ef08ca11a42fe85950e99030e20f868d0ce2030c2948801093a107c1a7869104f628ea0e4c4bf0f2d052e0af81c906d605bc300820d0bde34cc2fe82ef0296109c1bc859109b2121c3138547068a03021bcc14b08ca11a42ae874c8393052c2f785fd03920e9c270436b838a0bbc0a585ef0bfa0e9c6b442ef8942052c21384810946151a13cc4f10ba214320b3c49700560bea0a5c14b08ca11a41f5414b82ce155c0a54257801a26520b3c5ef0bee109c0a581670ba9052e0a5827904ae0eaa13cc46508ce10c413c8429085e220213cc46708ca10c443d843510ed059e0b3836b04f20e3c1d78a6f07760bba1b5c3a307420bbe1a18b2484f32d6c1dc8343161d059e0a584270bee17bc232846704ae0eac2ec816710e2212411582c5126d059e13c842d08ce11a40b342798296095c1d585f70bde109c2ec8465133a23cc23282c50456257a12bc14b08ca119c12b88a310dd095e2328467087210cc4cb416787de26420a5c27905de272c0a583b10f6d052e0a5815f05860b1c213816704f2051c04c825708ca119c1bc836b132e257411485b886f3052c0af82c3058e109c0b38279028e026412b83790f310dae0a5815f0586109c0b38279028e026412b846508561e54114895e85df17bc23284690bfa16441f5427984b2052a12bc14b08ca09e412b82ef085e0b1c48342ef84ae119423388fe84af09e40a58467058e) (ReplayFast.packedGroup 6 0x2ec0a4405383ce07d46538c9d063a02ec5d1402383ce07d42cc401f8146007c0c8802300a60b9c03a86270e4e352417182e10bda186c0ad84d9097a120a03ac01f0146014c30082e7004607140c786d301ae1a2c03a85fb0bda052a03ac0a3003e0714029818f0d96008c17386010da6035c03a86771b360834028831501dd035e24284b909aa09241404075803e028c029860105ba07143698023031e064434580750a6a035c386811b055901d62bf855680a7008c05180750046007c0e2818f0322157c330811709b2014c28a870d030213a4103818d0ada091c1304117890a121c25c84d50dce083439181e302c6056c2b68117048611540b7826080a70834391815b00a5060628a870d0236078a011c0a3003e07143658191133e06040118601099e0f340ed86cb0cee180408787b083b707d40f982dd17be2e142f3825317e6098c49a8215121d008e0c080a3003e1b2c0118485097a05ac0ed82110d020c441a2867c83b71b2c0f381f519462e8c18883451939008e0c0899f0146007c0e2819109b2076c1358717004509ae1a286cb0d020c6c33e4211853e324a011c3450d96192c03b816b03ba13d417f838f0aae008c3d88679021e2ef45df840902162e241a4836704a62ee45d285b704c624fa0edc01f032213644cf818101461ec404c836703b60aac10a87ca83b7084411582b110a9060600f81c502cb08dc2fd85ed036e145c0a5c51509d21642077ccd903ee3012051c0a3003e03bc31384c305c605d425d40ef803e07140c7819100f616e2051c34b003e07143658191099e267c1a183cd00f608dc05180ef09aa12f42378bab19660c4465a40ef8146007c1a586cb038a064403d8237068624cc2eb84050636152a051c99f003e0d2c36581c5032201ec11b84cf079a0d0c0f980a309aa12f42378b7b17ee0c445fc40a3803e07140c8834b0d9601ec11b818f0146267c49985d7054901ee46b87dc80472eac18d8cb2803f063c00f80ef02ca01ec1738727004607946a482e305c2018c2f6815b009a120a011c07b01de052c00f899f0f620d9c0c08d81004607dc603851f078a20ca0c0c18103ee339c18c8cd48303301c18c8c028297007c1f4899f00f607d407781f31842180416e801f0f621034085831908d62f6460886730b2501ee077807b0296149c1a183190a95052e07781e700f607cc5f3834306322f9203dc165003e366469181650386007c27881df1b3201f40a5807b11aa267c0c08343017e05c427881df05fe366400a8019020a15dc30b840108de32e418c8cb2830305944cf81c3003e03bc0f984f103be0bfc6cc807d0c2e1ebc2d2825506860d1c2ec861308de2ff418c8bf682cb007c0b281e5003e03bc0ed82e702ca0b8c1708181039618042f585e90c36055c0ac8645087613040fb8023054d076e077801f04d613246cc807d03b513262028527063a0d0c2a541db84d6007c6cc84f103be076c1a184c90a5909ae0b2801f07d1059607781650a9e19dc280826a8a9f07d40f98b85063e30820b2c0ef1266007c1a181650a5a153c2028527063a152a2a7cd9909e2077c26481da82cb03bc1a181e703e605945bc8be5063a2f9a0b2c0ef003e13c40ef81f3133e24cc30b87b1068e0d943d787df0b4a09540e585d9128e184c0b28b7b17f20c5c5fe454b980607a46484527980e07a464a40a39266201c051890c853f07ac66c40ef81de0d2c00f807583ca063c0c88d490282130c17182e100d2026c03a86070bd617a42f6861b02e6056403c84f908761c6c14f40ef817603ba0a4c6810cfa22c418e868e81df03bc0a444c98992072a237c5fd0f6103be00f83e901de02ec0e544138a260152077c01f01de0fa60c081e481df0d2c0e181f5003e063c0cb80cd068a02f407782b78caa11bc5e0830f178906060a084c3056d040e4a5810307d22e7a081c30f06222e82077c8451b26015c081401f803e06442c4820d015608dc0c7852680a70604330401f81de007c0e180530cee104c280c02303ee0c7c603441381de007c0e18053054f19dc135c8b103ee1404603405381de070c00f81f503e630845c28053063a304438c8d8080a703bc00f82e70402068c0d0805303ea07cc0e1826b0c02104c6c08341183a152c2b082a71a920b8c1b486fd0c91152e0fa81f3021e2e12209c0ef003e07d40f981c305672e144158c2084d71ab433a41818692045a00fc01f038605261a2881c803f070c07781e703ea007c653866b1746251c3b3401f868a08040d181a100a6357c0fa81910b121b5c38780ef031e007c0a080eb0e3e09ac04c834902921c540c0839f06d2177c6c983e308060242135c141033e070c077809905021a1a00fc6d7040207d416c8069022a0d9c05e84650fd6034c20388610ca609ac0b880d504c2157400f82b284d7144c13540ef832216240c785b909da03bc0ccc4c305c2185c2ed40ef89da067c0d181c303320b640c8854b0e0219ac105841301de251c0b185ad050218e41a18509054e14b6381852d19a1152e27681a1033e068c0e1819905b2064410084f100a618e42a780ef06860b6427686390a95153e0e180c1068605f42a5c81d03e621842a785730db506660c785ef0a96066410687230dca19822a5c6d7031e068c0d0854b0e1e1c04105809b0dcb056c1a981168dc3267c16546d385c2))))) (q (q (q (ReplayFast.packedGroup 6 0xeea009c51700250126029828d014a007c02482c90132201c43f8db90e110126029828d014a01242f6820d0bd6007c149807504da1c746dc84ce80eb007c029828d014a01242f6820d052a0a4c1208d0d036202f469c825904b6352c6bb8075056e051439640bd80a60a34052820d1a1a007c16c847d0ab635b4281817104b2352c14c80bd00ea0adc0a2c1f7028a07cc1df82a483630d9c30f40498482007c0eb8295052e01240d8856b085e13a42c741b180a60a3405281b714ea0a02024c2d900920e340d883bb0af6014c14682d9014a0124106826702e20614307429f8f8a102c45f41b180a60a340528049041a0b6423e81b10356013c14f84e90b250a960618895048d0a7e13884af05330a3405e872c85030b641c6820d0236131c0d8427d8e5e08b43e2426b856a22aa120c053003e2474007881f057e185a11ec753045a22ea0f9cc0d181e0c5c5bf41db89de16a4227411787ba15dc22740d78326256c1f9895e81a70de41ff83ed12cd026e1cb84310dc5014e069809b00a6007c0c881410b12096c38080d681df040c0f582b68137070c2f78208802706dc28a8013110d014e0698053003e09640c8818f0b12096c12087010416056c054809b022e34d411e827d03ee07ac5e68beb16f203bc5f341178e02076a069c01f01a60b0c08b41459832304c1888b86822f007c06982b9022a045c0e5888b0371045e00f80d30572357c37a8115031e01a412d82c50322093c12c80530386068c0d08593047a07cc1cb827d03ee09ac1a08593047a09f40fb8117028909f62c98dc707a209d6087810b172109ae2c9823d040209ac1e841f39b0207ca0a2c593047a08040a283d0840335640858b7683e7034c00f82b91abe1bd408a818f00d20b140298355040206840d1818f0322116c2d38dbd04ea07ca0a2c14504fa160c1b785f717b509f660d85f7029509d60d081a303220e241c3870f03b2113a135c27504fa07dc1358bcb063a340213ecc13170e0c7461142758b06052c12381f704d6030c6584247981e030c5f8414b97ae07dc63540d3803e06440c7858902960afc06981c3046e222c03140d3829609040c7805301a6091a0f9c30903e509ae67d858319ed091e00f82c700d2096c12c81db8b260a0411e40d3803e072c10081a302960afc6af825b0322162402982d903b6091c06983c105520d9c13e8345099e0d944a388cc81a70684069824988a60d52123c25b04b2114c1eb423d83ce0f44108c1f503ee0cc20facd5916f5079e20c81e703ee371a0f3c58117f9076e00f81cb03b6080412d8349018206142c9876c83b7052c0c8801f0396068c2bf825b00a6175430986150ed9034e16c86d701a61c3a0a5c1910b12063c0a581c30e4608dc00b81b88297007c0e581a3034208040a581e703b507ce1b483370bbd079e0c8824f04b20d2449980c1099e201c0c282c903ae0754227870f01b60e141c5845a8297052c00f81db84b6035e2c980d68297007c0e582010342068c12d81910b12093c12c82d9029624cc06084cf100e061416481d703aa113c38780db07d6164c30f414b83a6052a069c0bd01a5074e2b4801e8297007c12d825902960d141ed414b86ce1db2029c14b00a6074c33586f510820da20e9c4c30c2d05260a48d57021207a45bd4199986a07a45eb418197a607a4618416f97ee07a4644416b991a07a45fe4149979e07a4616407580ea315c5c7831118b901d603a831d061e2e3203acb8b062e3142029c01f04b212a416c824f031e16242dc81a300a61c04105816302b6052406b863906960d1c0a385090591014e0c784a90b1216e416c801f0c2e17242e781a309e2113c1ee80530ba601d412d825906860f64301414b8062070c319414985420afc071411b8af215d422741178b4e04842114089902a08ac044410588fe115a077c58102120f4206bc08d081a0e7a053c2750411028e00c8104811308b43c2407585b213c4101863880af1cec205879e80a70b642e785090a160fac22740238b92173c1c6401f803e01d402b8023094a34ec69c800f05ce078424284dc8047015c03a801f1a960b2c0118031032a11fc43f81e100a60b9a011c05700ea007c6a5802302920224153402380ae01d400f8d4b0046035c044c1fb02d5015e00f8057094a34e426e84bf0d9a1b4c2684057803e015c053808900ea352c153801f00ae029c6cd80891a9634e423e8049041a01442964057803e36e40448075003e352c0a4852d00ae34346c9857b054e00dc03b83828113007c04480a3014f00c40ca80490e46083400b8d86814702246cd81f500ea007c6a580d7056e34e423e804900a20832044c0a3011204543f94089814607d403a801f1a96035c15b8d391a1a251c23f808908ae19aa051c01f051a36e405281f505b201d400f8d4b01ae0adc01b8d3900a6015c686847f00ee115c2ac801d023e02f40b8407580ea007c37084fc80eb01d400f84a909ba12fc0ba80a303a501d600f891d001e24f46c48d4b00ea366416584fd099e24cc0c18d4705a60304053817500a214b40f3810280eb007c48e800f095224f46c48d4b09da066414686cd0cb201d4380850d03c60d941a38255053208f44a385d90c2614b413881f30db501d632c807b00ea143206bc1f503e60aca051c0a50cb2134a03ac7011266359c40f405380a6) (ReplayFast.packedGroup 6 0x1a4019801f002607146cd8045009619840a1804b0b3a0da2022c0450dea01440258069873e004c00f86cb018d014600f804b036e00cc00981c500a21982029cd9b06d1014610482bd0116115a022c01f0066004c0e28045036e083405482090572022c0f1404580261b2c00f82590066012c1cf8093009602240468013003e09640db81c5041a02a41048537015605a40bc82d9006e1984028824f057a0b1c02280db08ae014c30f83eb090a0ff42be8381012100ce00986cb0066012c03480748067012c31380330026135c4a1804b0c4e186c00f825b1b561d9403c85910ed217ec27c856a8067012c03a803300d3031c00f4033809610ec0258075002607140258627003e00cc01b80688067012c313801f04b2093c019826904f603ba063c2590127024c10840a1893e07c46b485cf0a220b4c063404b8142029402580131216083425f883081430284025853f09f9028602580a0818f07c423484da814313840094093840207dc13a404b80961bd402589b90bd6004c29f809303061294365818f09b2030425e80a10f11024e0258013094a00dc4dc85eb0dea14fc00984d9097a024c3c440c389e21fd413c856b0b9e164205cc49f13ae05d42e785c9085101460e2855f0e1d001e0038439085621e2025c0510026007c12d81c5009608dc04bc5fb0bda1642025c3670095014602883670e99014600986cb017215bc00984d5012e133c1b2836711d201444a3801f04b616442f6820d009502e604b80b90d96004a05cc013099e015c25284d8812f025c2b78013003e096c0e2866d0b2217b411b804b80961ec204bc0970126004c289805709b212940094057897a0f92023c5a90541004e02b804700ce015c05d8057008e019c02b804710fe02e43448013003e00c46a5819508fe078408284fd0a7e36c437a82c30572051407a40b9808e24f402b409987de2012023c1d3008d012e204850f0456085448d40478026030c02380990026007c02582c505860ae437a8259017220cc07f40b98dea007c15c82c3058a004c10a80b9018e052c2c38113122e166c49740b9842a004c00f80b904b6147c0f38bff03d224a442b892f0d06245a07fc7b30ffa1f9441782e5106d02e65fe81f71995012e1b3804a808f015c05d8057005a004c00f86270276348c39a82d30172011a063c10b0fce101c3f1409980260264061c43b081a01d204cc343003e02642e885d304b20d9c06340998686015c04c801f049e070c37a861704b609640ba810306ca236407a80ff01860e5c3b640ff81fe048c1878c2303d232a2091cc9f03d2304a07fcc1903d23292061c0ff0332091c0f48c9b0186321207fc0ff0302048c0f48c8102be31ca091cbed02be2f7207fc30f01fe030c64181e917dd03fe61981e917a903d60b7816b061e2fe40f48c8a8133007c02b805d0952185c07180ff04b2040c16480f5068e0262081c0bb00ad01a603480770576077207fc24f0542048c08f870e8147005405140ef910a03ba05ec5b5045a08543bb40758a7a08b410a873280af007c2b4801300ea02f437a8057087503be3bd8213122101d605e801f05860d9c1b2810301de02f40c180c10142133c03a89b9031e17ac07f410381de0d9c1b280bd03060304267810300eb004c6a580ef017a0b4c00f82c5057234d4092807500a205d4082872d028b06fc30282150ac9044e00f82a3042a133428f892f125219bc42b4105820a1d3c610410583d207dc6534103817a14fc0778367030603040508013031e26e40e585eb108a1e22077c0bd003e0b0c05e80ef003e004c081854104b604146d5807300f206dc0e581a50dea069c1278d250612120a082c61b08cd040e07780bd137217ac00f871d0d8903be1a280bd003e0b1400981030a82007c01b80bd058601a46d581cb002a21140d9817501dd015e08280570426044a082c22d042a1dc42058732820702f40c1801f04b634d412c86f50692031e1ed876c817b004c0f2801f04b60d9c2c9804b8026012c3d8409982fa051a025c04b1065014e0db861f0719012e1158215115e11aa019cd5703d60cc2009c053002600cc0258daf00cd012e0298033051a17bc38040138096007c162804b0066014c14680130e0101d608181e90179012e03a804b006619ac16f4075822a012e0198053051a1c043a084b5035e352c077404982360e32019c0530066012408a80668093007c0198075013201240a780530096055204cc61b018d012e0258225044e1cec20586f51121012e37a804a80eb00cc024814f0482014c00f80751a9602640eb80bd83e6239c18e885c8133343415c888b1a6a056c31e407582aa352c3968075044a089c14140758dea0554025c27d081608f2024c01f00a6012408a803280931d9469c82bd020900ce0248053051a0294120801f00ea0b0404c84591abe201c1aa80330096222a03ac053051a01240528241039a02f46af88d7041a06c40d4807506ca251c0fd8db9051a0d9c49981d707e205120fdc5710801075e0fb8d4b056d01d6146801f11ae357c1b381cd01060ddc04b8075028a04841f84145803e0a8c0a2822b044e229441e88a909c609aa0a2c145044625cc444880a8363014c14680a5009202f446b820d048225340d8801f04b6352c396859304e106c60fd8456828b0a7c13540bd80920afc00f40758c26)) (q (ReplayFast.packedGroup 6 0xcac0b680f90ace098c20a8417019100fe00e86cb1726128c0da81bb061630a200ec03f003a2e4a01fc03f18da011c1a18c6e808f147c24980b30042004c19a80b118c100fe1a28bda806b2e4c3658c6c803b1b2c2c986cb18da007428f8c6f06860c6462d401d80261f5c20689088017070c30b80470986189a003c0070e7d0026005833d006a018c0058035001220943b280fd02890026005825904be00d43b280fd0012025c174811680130d2c00e834504be002c12c8253001e06441cb8d9700f201cc3b28369007e002440e403f8e0a03a426c401d80161bfc6cb400b84a6096400e800b038a013c075813d026e033401a856d007e0b3c076404f97d2189a00ec141006a03ac04a801d019a04dc09e804f02c204e40e580d082c304dc075813d019a02541d34139827a033409b80eb04a6096401a803f012a007201fc04f111600fc39140d98efa2672066c3490272192c041834501b2097c06685f905aa17c416c82590bb2058456c8abf152a2ac42dd81ff051624620b0c64b019a0b5c169801302c2098c34981ff155a2a5c2dd828682c32acc4de8a928273192c5518259159226f45774121876204bc001411f838e0192077c99f021e05ca068c0d1041d024e049816e81cb175407785a10b3e0392012c0130049041e1b18370820b248417d40ef8a8e1752012c02501dd036e16586890df5029e1cb83910209011e02380b9014d011e25480db049e0afc30b804681b7036c0c786d30519036e25482d90272047c2f685f50e1a1f740908551048a0afc2ec87af01b6114c0b0810704c1047e25481390e46047c0bc87af0c2d061e3d281870812212a0c3c195081a213c4268235030e211a0cac3670e85063625e83068207110c1be858b08e217cc43540158fea063446a87f502c6008c0ca84f11b3208bc00a810306c1065605586fa831b146415f823a8303004c47287551205058e2e785c902c505e600c8243103d05a60098169108d05ce00987bc82cb004c0b24171802602e447088f5046e087c464416f886a0c220b4c3f9109905961bf88f48013059418c831b17422f1c5e48009175105960b2831f02d22f0a0b5c13f0fe9035e2f985e901ad05960b28cd282d32f045d38bb500122e720b2ccf9195e326c0048cf682c71424049415f8172189c16c838c8097129c025415b88ba1184231898082ab076c2d8400983de002207bc61901ed04862798120829f12841e5414b8aa616b20a4c143026204bc5e741458172045e08b8626828730e465b812d17e904fe27883cf1a0504ee3b18125920608d44724121840a08ba08dc11b0e35011e373820702c6011a080c1210201040e2f581031b1902b61e98125072902ae3c180ab015a0c1209cc6e7049603b2092c7f707b503b60c6820680fb03b403e41238346080c1d04107820e095a08bc18d0415039e2c080e6822717ac1794107827e04e40b8410587320e7467a839b19fd040e2f985fb012504062d3842481ff02cc4a040fd8022070207bc56f0b2903be077848b091903d6009802481df33042c68bac801f003c37a8367051901564a3805481d312f41b0400f801e004c04c85930aba026a007c00f07c2129426e84bf01a1003e27082cb051a003c174405581ee0c0c02a84c504dd039e2a484750a85038e052822e81b70a6c14e81d5047102de05b870681a3059413b40b781a202da06bc4a70866171428640d38c261762024c2d70091019e3358d5f0df50196032806701a6190c30d8d350a7e039c6aa81ab02b6083416540d380ca1bd404cc0130111019e270853f00cd019603285fb1216190c43f80670d120d9c018878880cb019c032887f0d12034c1b380d70062129439082290131035e242847f09b9034e06d806710fe1a242c9855d06ce034c2b780310921034e06980d681b7019443f806706ce00c439082170812101c13f88348133026410b40d3872e034c1b5823101b61e1c41740db87da193a06bc21b01ae08c41b5409987de102404c882304621f0206ac04d10d9031e386820c800f11b400340b5816a1192062c50b069d030e009885a817b03f41f1407f832e01fa05cc013020102de06a8170816311ec36e8d28815318342df86be814302fc05b81708127045c1c6408b8116024c3ea409b8ea20fec20187d48127022c1fb88fa81170fbc20487d2811310dc45c890480ff03341d1407d8e3e0312034c4a70ac5012e1f38562806711f42438562803f01fc09082f4802701f4034804b003e004c01980a109a2150430d8d3302b6236c105406980261b2c0344075857e207a034c07d0066007c00981c500d20b6410480b90bf617b425a85d10b2101a603e8033003e004c0e2849f009601d431382d30172135469a894302e6055c0ac83cd01de022400f825900d205240f4810704c6093c0858c2a8113012c313801f002600cc16980b90c361bd412c849f06a6096c6d58351067e0ae41628019050a12d407180bd01d20e3430483db0ade026c10d407d803e00cc009849f0fea173c46a85c90756030c4eb4069840207d2028c07d016100ce0198013003e01440348089001f186c69d8d3305720fd4007815b1ae61be2044c1b700d201440198013003e129469d82b9001e137c6b4873c80d300cc025828c80a300cc0258540808b00142c84033809600cc00981c5008a366c16f40458096) (q (ReplayFast.packedGroup 6 0x20c00f845f08ba02bc1248455089211444d8887713120d9404a88fe815f118c22f80af088a0d8c4bc40af88be11744cb844b133a268427f88f2815319ac06c40398682118c19486a30d72264c31483730d9e12645a88d810792297c01c8af1049e2ae456585850cfd015e00e8397011e015c1d98d811621015e01d801d076602a41a08057015b0cdc584405788c6139c19486970daa096402b8ae081530ecc1db8341149d028e231846105d5028600988fe812b13fc043879e811f0ebc00e403b803e023c58e834d007501be037846308be25bc053403b803e023c58e8335169212bc037801f011e2c7400e846308be0c9c35186290d720dcc5ab803b14ce029c1a08b60811f007c00e849d07660c6403a8b6916920c3459a802f063627ba018c3371621008619b80211612118c018406b86722614584401f80d6007c1a1834b003a0d1c047849d076601d418c8a2b00cb0c6c032408f88be11745088a4f16220ebc4c286a30d7210fc098825915c101ae00f834306720d2c00e8a1d1612295c0358347168101ae04785bb04b22b9200fc34306720d2c00e845f08ba01ac00f8b09077e028200fc01d06960ce41a1806b003e125404a80a9003e125403580950145029e22f845d12e101ae231845f08ba284450e83bf068e107c512868d0d2219c434b86b900e20c9c192843f140201ac272812f03c628341448293113e280a00fc0ad014e284450e8a2b093e0d1c20f8a250d1a1a4434b86b900e2007c50085b30fe9029e056845f08ba029c58480a1868e107c5a080a10d2102b61df80a9877a0d1c58840a78146127403a40a388be11741a3898509d62c42050c12d065902561df80748127117c22e89dd13322792047c45f08ba03ec1dc893080ff01bc4c28d1b007901d64c2869d0c39019636589be80871864394401f88be117421e401d803e2dcc1a18b230026007c5b9834706960ce45b28a37169a01bc01489850d4a18fc04781ed025a2bfc12c801c803f118c00f86cb13e2010c5918345066a28dc5a680210061010e00f86cb063627c2018c01301fd007e5b6801f068a2c8c009851f00fe010c4c6401f96da28dc00f831f13e1007e5b684930126118c018804d00ca070c56d8a8f0026147c0cd8aaf012a2c8c0508b4d06b6020427b8413003e01d40dc40a18652010e68b8042812b118c19a87391699024e59c809306262db2049cb390d960c544f8407f86762d32002c07f000a004c47a82311119001603f8093012a02e438082db02e2004c3e8840d11ee001404b80f707ee23ba04ac0950125025e009809a812b0d9c3b68593012e08dc0cf81a10391024e03f82db02c901fe009809300fe14fc4704093881a064a03fc963022a248a03ec0b90416189a024c0490125012e024804a80f7012403e40798092035a03ac049014101ce024843480c70124219406180920e3a02fc049019501766d1837d084100160248203000901160248619008a03da02dc2730151015e0fc86aa80170c6c5c48057189a0c3c6228031009a002c031405786361b2c5c4400b8026227405c8007189e147c62686cb1712010411b80ef1871001e1a383431886001c6a480b900160d9c313831b04121fcc5c4400b800e35246218019051a0c6c0058b88800f001c6218c4b00260d2c19c836917a20534623835700de061c02b88dd064e30bc2168763120602cc5c482330026002c4474057988e01bc00986a50d2e18bc31f868d007a03ec5c4801d01b61b2c00587f304aa198c6268c2f184e0db461b40078092310c6258013015e0064617834b06722f440a68c470052271c31a863f0cca1a5c34a86310ffe03ec0ff84110dde00746138531018a001c324821f133e102443340518026013e1b38088809317e42f885ff05b20b4c0af817306ce10240c0403983f2139c03786ab0dba00e2023c0890ade022a021c49b1a5100d606680b4804b033416740238c2a168c223401986ce006425487f5004601d446b85cf0b9213c402888d502c6012405180a0804700641a384a90fea00d4278834b11aa008c02381de8047019402e805f022602fc08c8d470d96164c07185a500c21ebc43a823f016e094c07a804302d10066254800f00461fd46a384f101c600d4027815702b2046c02d81e11a061c9c09f8019048a16941f88343068e113c069802500ae12fc05680a702e1009600781cb108a009202dc4f1001e038c027815900461fd446a803505e2048c1b28347128e044c466402389e2235425487f500f6008c0b1856b0e99013e1a580c0808f01940e182f0808705240a18bfb025630ea01ac617094e13c401a8551089d00d625384870b96171403f803505de09540b54035814a031a00ec01d18b60c6c18c80348083129432d403f86b6236200ec01d007e310200ec34318de0cd463084e705da00741a28bdb00de1b2c5c98021068231a45368a6b0082317c0218d4b008e31040e284771852004c059894108f60d6431a86370cbe1a5c3108597033a0cac0b6805b04c6099420b810d0a55010600e86cb17260d145ed8021066a318425184bd09ba07146208c290082004c059847b0c6e165c087805a808f0d0c637833518c2139c176801d068a2f6c03786cb172600841a08c6914da29ac0218c411a9607146148189096e004c05980b108f6148428e86350cbe1a5c310865d033a) (ReplayFast.packedGroup 6 0x11740068337089a116422a89ad1362265c01ec3b50067007400480010052295c53384ff00710036010801d00020be422f845d0cae0d541ad832f001a23a42d789ae804f007400083b514cd0086010845f08ba118c4c4815b003a000417c8337004e0df41ea402788ba118c00e8021066e00044bd8027005b0eb452f402788ba118c4bd8023876a0002010c45f08ba118c4c4811d02b6007400082f9000614ec2f181510432263c2268355029a051c27d82a3102205fc4d9895900b624ea00fc1030bd6015a006c45f08c211740ad832f13450006004800d0002000c3398341066a0d0c00f80210d0a0bf41cb802d004e008c533402d88be11745a08a5712ee2cf2013c98509ce1a5c36a80c280430d041a6802080472d840378b48803f000c3398b5d14c6007c5a24021800619cc18f89c3066a024a000c00d066a003400480210046000c3398a5706822d04096801308be117436589dd0166000431d86b9069a10fa011c0030ce6008c02480ac8047000c23183411b020e5c1e3806f16a20dd435486a1065201c45b082ef1549008600683410686000c00686730012008452b8b4116922b9401186b30d4e00cc6c083c716790086001800d0ce600240108b6114be2bc4013812b03f200e2010c003001a19cc00489850d461ae40108a670046292a010c009001a007e1a6806e801b00b458b80210012007c00686b916220ce458e8023009a2b8200fc01f14fa0024010802d162e003435c800309422c44584898500921a7c4ea83550d32012c0518b05097a03544eb80610a5e13bc2d38154803f00b458b80030942196a006c63b0d361a8c4c28b09003e2a6c0068545160a00be00184a1062a12244ea400d89ee0204009800309422c4453e80a3160a063401784bd06b6003400b89d511be0bd405986c90a0e053c0788a4e803f1a8c4c28b090cd200f453e8505003d00f6036863b0026047c01e89d4805b0084004802d00aa2c7401f86a300d500fe35c83971622000c22f845d087e04c401f40578bd2017202ac02d072e008458880090006117c22e80550d72008c21f8ae1025a097452740558db2008458880030026147c23985bd007d013612d80028097000c22f845d0b661744220813115c10126009807e807f096c5704033874a0dd2016c313160a0c7c4ea800908c62b0c2c3802d0d661ad434b862500d62c7424983291612151401f8a7d096206f4546402d863e27541898b05099600b40108b110012000c58e802315c2012401f80330b8e1734039404980420d52019cac30006118c22e835b0a8a00fc489805514fa00cc07b893b04a2098c55b402d863e27541898b0501aa01342658003094e0ce40168049009601a423c824d0a4a015a025c003009a035401684a70c3605d43fa88d906be0d9403e40498096199c2ca402d894e172c28485c500910086016800908c600844ea833716120ca427386970daa1b2c0618b1680af0dec55b4039930a346c3fd402d868e2c72011c45f08ba04c42de8440803f0ce458e401d84be000a004c0030012097c4fa40098012284418c8a2b00120194508400980120e5c00183c714420dd435486a1066a28744c68343146100260048a1100ae1b2c0048a11063626fa004c009144a0ec4001846108ba1a1425589bf062a042450b8335143a0d0c518831f131a28ac35184bd0d5e2a14207400980120d045084009876a0d04508802b066e28741a380311461000e0018009004600741a08a24803b000c011802d13ea007c5188009003a0ef44b68335143900b60118003005a288400f8a31001200741a08533144900b600483c91b020022011c3450013000c00e802300b200e40168a1116220ef40048a4e807726345844039807200b618d802c8073008c001801f003a284458e803b162100b60118003003e00740168a11163a2c4401c803b92da0cec5844039805a008c0478b10805b00741d9808300b2008c01680390012297a01cc01f00462d840158031007500b6041801f003a0254015803913de007c00e802b007201640578b69023e2a2c01680b1166a028c31182f6816301646a840af805a00740158039003e0c3c6a88b34812b020c02c8094815b1b2c4e14095863202543658009138502560048a628107007402c80230006007c5188a25137e0ee44c986b30c461a5c4c68a1d0fe627ec0518a17063200bc515405988c61174009836711d9015e18c8a2a80770cec5a04039893a04144c940318d622632011c003003e00741a483371462284450e84e7131a1a5c34686d5083e27d412c8a0d00261aaa001c0570006007401d8023066e126403a8319168a0c6c36589dc804700a424c82fb0d221ae44c9831916ba1b2c18d89e48007015c01d801d0072008c19a8341168216dc4c986bd0d7619343748031025a039c5a286cb13ba042400140318072008c19a803114ae0f246c04031804600e402b803b003a00c459e83730d521adc4c98341168100c619a80238072007401d8b09006200e458480570076007c00e846308c2020c58885b713261acc35c86230db206b454d8059020e008c197898706fa25fa02cc059065e118c22e815b06fa25ea02cc08109ee117c22e83711af20d94582879b014629f441487f300b22752041c039015900c65868533006100e602b801d0076118c19486a30d72264c01c8b110642)))) (q (q (ReplayFast.packedGroup 5 0xe30980e48003001c0008009076a00ac001825b001627344e8810b05ba064c00689e106ea14e40ae400d8002001c00483b50006117c22e83c313ca048409786470d6e10fa000c00106761b2c000800700120ed40158319168a00c41a58b6880170c6c004c00b000200540008009001a073c4ea400d80120c7c58b80010006096c01b84bd0942001c084846308be118422e800d1a922084408882906b60d7418081010b4e0df4030876c801b002400381090026000c12d8ae115860b743e740078002003400e8006802b0d14582400d8016000400e8a53002a120400e800c802b007400080bb001b0c6c4e1400b861a002c0048313162d002e004830d00161a7c34c80a3005e29f2005c00106960cec01d8b1c80130d140004007868a293a000c009066e001c259800108c60d8c1b3800b001a007c4a9878d046a25f2006c00706ce0d8c259846308c225544c182350f1d002e003836706c612cc231845f12ae262c11a879080030074006800080130074000800b001200361da802c80130024005800d130a1a8c35c801d0002005418d801701590036005801d0002002422f845d1682295c006812d087e1ae4348816706362d1400bc6cb01250056000800900ea125c00e8b5d014e298a005c007088a002c003846308be0d8c2d5400d803a00041da8a5680170e5c003801d0002000c011839b14b60d8c298839306320c3400b8a631aca294a003c45f08ba001c006887708c6262400483650f36021c47f40078012000c29d85e308c6054c2f0845d000e109c19b83470892112c00581270042009c4bd89a1002a25241b2812b0f2a1704378867b0522073405440278016007400080270736296a013c02100160004004800302560ea412d8aea8043002c003844b08920d1c19b800d00120004014845d10de2204013887d09fe00cc01c83a91679002e003844b08920d1c19b800d00021174005886f110200f443e400b8006001c2258449068e0cdc2138009000200a429d85e50bc6178422e800b1342267400a812b0b821bdc36f8021006201d424b85228043000c12d8ae4802b007400480010052295c0188a668017001c20d841d000614c42258449001a0074000845d004612b412d89a50ac6002c1748724800f004c003846308ba23b2003c00d00020be4001846108ba00541b4832f06aa129c0c388fb00f2008419980070a620df42e880690a1a15bc30d8062800f007400082f900122b9400389a900de2bc2010c01d001204ac0988a5e802b117409d400d803a000c22e802106ca00342538339068e053400a803f023a051c0bf866b043900fe22f845d01410036094800108be) (ReplayFast.packedGroup 4 0x52003c2d1013e001a001c00300a5002600180088047000c04640218006024200fc00306d1007600187628033000c398401780061d6a00ac76100070d9c00180130112011c2ee40038026000c0c18d35009d0016036862b03a1000e1b380030009004620587c8800b00140b9400f802600363eb8757001a240c1fb88fd081a24242ae8042801b10243eb400b8016000c0b94005802610240068763000a0602006c0130249002e009851b0fad0026009813a80070d9c00280b9001e002c009809b013215542298002800b014400780b9046e068c3808013000a1f6c1b387d50012003403b81d503b21f342a680110d96164a008c0a5100e02e438081cd00261a0c0c3400d80260d9c004808b001e02e411b81a1017a1c3a004c367012d0016002800f017208dc0998d730789001600780b9046e068438080a50266004c002800902fa01ec2b780450135002605c800f0e0208dc0d08005006a02e40078133014a1c0411b81a1000a1bfc004818502ae068c005800d0022033c6b9825f04b2052c6c085471abe36f41ef400d8dfe1c3c007400980be009424780c0800b07f400280b9014a004c006818b030e03846c0823706ca251c004400d81720c8c11b400b80321c02004c00906360c54628400997160c345c64001800218b2003c0010c81)) (q (ReplayFast.packedGroup 3 0xe001800180021bd40084001802e006400082b9000d004600b8018800f005c00c82e90022001a00bc01b046a003a000c00100261f22000c0010986009a000c0130dea0004465817f1a6a0042000c18700521bd400788cb055e1c4c3888001002d00a600988c4804f004c46840118022006e00980168033004c4634011802224ac11688ce8023004c00840078026232a000c1110c1210e4000400580260062000c00101ba05da000c6110d8619440bd800101be006a000c4390c221b0c36886510d8219ec363860b059a170c1478111026a166c34180850b8214a407980070002027400240258156019a00ac8e3046a) (q (ReplayFast.packedGroup 1 0x96c15c861b129e000400f40098442003a001c0410005001e0038013001a002c20183f708120084004855d00860052003c023081a002a000c0250001) (ReplayFast.packedGroup 0 0x437a80068003004c000800508120072000c01301120024001800705d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19019 : (runProg 6 (evenMask 217) (s19019,get4 s19019 0) p19019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h92 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5001 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,Z6043,Z1167,Z1167⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6981 u92 92),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z239 65),Z5189,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,Z6260,Z1413,Z1413⟩,⟨(R u113 Z2527 113),Z7413,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3595⟩,⟨⟨(R u79 Z556 79),(R Z5411 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1809,Z6532,Z1809,Z1809⟩,⟨(R Z2776 u38 38),Z7852,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3885⟩,⟨⟨(R u79 Z788 79),Z5824,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2113,Z6722,Z2113,Z2113⟩,(R u44 Z3085 44),(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5043 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1192 24),Z6079,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2344,Z7034,Z2344,Z2344⟩,Z3317⟩,⟨⟨(R u79 Z328 79),(R Z5244 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,Z6326,Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z7458,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3665⟩,⟨⟨(R u79 Z657 79),Z5490,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z6566,Z1871,Z1871⟩,(R u24 Z2874 24),Z4668⟩,⟨⟨Z949,Z5849,Z949,Z949⟩,⟨Z2141,Z6790,Z2141,Z2141⟩,(R u127 Z3152 127),(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5073 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1265 90),Z6112,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2372 u38 38),(R Z7117 u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3403⟩,⟨⟨(R Z400 u88 88),(R Z5311 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1536,(R Z6454 u92 92),Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R Z7649 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3758⟩,⟨⟨Z711,(R Z5650 u120 120),Z711,Z711⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6615,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z2986,Z4751⟩,⟨⟨(R u24 Z989 24),Z5956,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2167,Z6846,Z2167,Z2167⟩,Z3200,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5136,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6156,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7151,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3500⟩,⟨⟨Z472,(R Z5366 u86 86),Z472,Z472⟩,⟨(R (R Z1653 u88 88) u92 92),Z6495,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7721,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3829⟩,⟨⟨(R u79 Z747 79),(R Z5735 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,Z6695,Z2029,Z2029⟩,(R u90 Z3010 90),(R Z4793 u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6007,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2237 u108 108),(R Z6934 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3235 63),(R Z4959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5008 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1177 u88 88),(R Z6056 u92 92),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6990,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z269 u38 38),(R Z5196 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1447,Z6286,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z7424 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3615⟩,⟨⟨(R u44 Z580 44),(R (R Z5415 u86 86) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1815 u100 100),Z6539,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u102 Z2787 102),(R Z4100 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5828,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2122,Z6737,Z2122,Z2122⟩,Z3099,Z4857⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5047 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1196 24),Z6090,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2349,Z7067,Z2349,Z2349⟩,Z3324⟩,⟨⟨(R u79 Z340 79),Z5263,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,Z6338,Z1504,Z1504⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7487,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3701⟩,⟨⟨Z671,Z5504,Z671,Z671⟩,⟨(R Z1894 u38 38),Z6572,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2921 49),Z4716⟩,⟨⟨Z960,Z5858,Z960,Z960⟩,⟨Z2145,Z6815,Z2145,Z2145⟩,(R u127 Z3163 127),(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5081 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,Z6126,Z1273,Z1273⟩,⟨(R u102 Z2379 102),Z7122,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3417⟩,⟨⟨Z429,(R Z5320 u86 86),Z429,Z429⟩,⟨(R Z1550 u86 86),(R Z6478 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2636 113),(R Z7682 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩,⟨⟨Z720,Z5689,Z720,Z720⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6623,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R Z2991 u26 26),(R Z4765 u120 120)⟩,⟨⟨(R u82 Z1012 82),Z5968,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2171,Z6882,Z2171,Z2171⟩,Z3212,(R (R Z4937 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5145 u120 120),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1388 u92 92),Z6164,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7169,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3522⟩,⟨⟨(R Z485 u26 26),(R Z5371 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6510,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z7731,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3848⟩,⟨⟨(R u79 Z751 79),Z5743,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6703,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,(R u63 Z3036 63),(R Z4798 u86 86)⟩,⟨⟨(R u24 Z1079 24),Z6018,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6944,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 Z3248 127),(R Z4979 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5032 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1184 24),Z6063,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2295,Z6999,Z2295,Z2295⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z273 u38 38),(R (R Z5205 u86 86) u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1471,Z6292,Z1471,Z1471⟩,⟨Z2541,Z7434,Z2541,Z2541⟩,Z3637⟩,⟨⟨(R u15 Z621 15),(R Z5440 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1822 36),Z6555,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z2811 63),(R Z4253 u86 86)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5838,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2133,Z6746,Z2133,Z2133⟩,(R (R Z3120 u92 92) u108 108),Z4878⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5052 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1200 24),Z6095,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2355,Z7072,Z2355,Z2355⟩,Z3352⟩,⟨⟨(R u24 Z356 24),Z5267,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1514,(R Z6402 u92 92),Z1514,Z1514⟩,⟨Z2594,Z7630,Z2594,Z2594⟩,Z3739⟩,⟨⟨Z691,Z5587,Z691,Z691⟩,⟨(R u102 Z1906 102),Z6592,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2946 113),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R Z967 u81 81),Z5865,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u44 Z2149 44),(R Z6826 u92 92),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3175,(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5087 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1321 90),Z6132,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2385 102),Z7128,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R Z5326 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6483 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2667 36),Z7688,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3774⟩,⟨⟨(R u15 Z730 15),(R Z5706 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1969 102),Z6659,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u90 Z2998 90),Z4773⟩,⟨⟨Z1046,Z5987,Z1046,Z1046⟩,⟨Z2182,Z6890,Z2182,Z2182⟩,Z3221,(R (R Z4945 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5175 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,Z6234,Z1399,Z1399⟩,⟨(R Z2503 u108 108),(R Z7295 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3553⟩,⟨⟨(R Z507 u76 76),(R Z5398 u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6519,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z7757,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3873⟩,⟨⟨(R u79 Z757 79),Z5749,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2096,Z6710,Z2096,Z2096⟩,(R u127 Z3051 127),Z4809⟩,⟨⟨Z1086,Z6027,Z1086,Z1086⟩,⟨(R u44 Z2248 44),Z6968,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3252 127),(R (R Z4988 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5038 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1188 24),Z6068,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2318,Z7008,Z2318,Z2318⟩,(R u127 Z3296 127)⟩,⟨⟨(R u102 Z288 102),Z5218,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1491,Z6310,Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z7444,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3644⟩,⟨⟨(R u79 Z646 79),Z5453,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6560,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u127 Z2852 127),(R (R Z4304 u86 86) u120 120)⟩,⟨⟨Z937,Z5845,Z937,Z937⟩,⟨(R u44 Z2137 44),(R Z6781 u92 92),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u63 Z3127 63),Z4888⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5056 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1259 u26 26),Z6100,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R Z7107 u92 92),Z2364,Z2364⟩,Z3375⟩,⟨⟨Z390,Z5301,Z390,Z390⟩,⟨(R u90 Z1527 90),Z6435,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2621 113),(R Z7640 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3746⟩,⟨⟨Z704,Z5607,Z704,Z704⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6599,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u113 Z2958 113),(R Z4744 u76 76)⟩,⟨⟨(R u24 Z977 24),Z5871,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2153,Z6835,Z2153,Z2153⟩,Z3195,(R (R Z4921 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5116,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6140,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u102 Z2394 102),Z7135,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3462⟩,⟨⟨(R u65 Z452 65),(R Z5352 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6490 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7703,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3814⟩,⟨⟨(R u79 Z743 79),Z5728,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1990,Z6668,Z1990,Z1990⟩,Z3005,Z4783⟩,⟨⟨Z1065,Z5996,Z1065,Z1065⟩,⟨Z2187,Z6899,Z2187,Z2187⟩,Z3226,(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5184 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1403,Z6250,Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z7341 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3582⟩,⟨⟨(R u15 Z524 15),(R Z5402 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1712,Z6526,Z1712,Z1712⟩,⟨Z2750,Z7767,Z2750,Z2750⟩,Z3879⟩,⟨⟨(R u15 Z764 15),Z5818,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,Z6716,Z2108,Z2108⟩,(R u127 Z3062 127),Z4827⟩,⟨⟨Z1096,Z6038,Z1096,Z1096⟩,⟨(R u44 Z2252 44),(R Z6973 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3256 127),(R Z4997 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5005 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1168,Z6051,Z1168,Z1168⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6982,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u127 Z3261 127)⟩,⟨⟨Z247,(R Z5191 u120 120),Z247,Z247⟩,⟨Z1414,Z6280,Z1414,Z1414⟩,⟨(R u113 Z2528 113),Z7414,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3596⟩,⟨⟨(R u79 Z557 79),(R (R Z5412 u86 86) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1812 u100 100),Z6534,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2777 u38 38),(R Z3988 u86 86)⟩,⟨⟨(R u79 Z792 79),(R Z5825 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2116,Z6728,Z2116,Z2116⟩,Z3086,Z4852⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5044 u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1193 24),Z6080,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2345,Z7035,Z2345,Z2345⟩,Z3318⟩,⟨⟨(R u79 Z331 79),Z5245,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,Z6334,Z1500,Z1500⟩,⟨(R u113 Z2570 113),Z7459,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3666⟩,⟨⟨(R u79 Z658 79),Z5492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,Z6567,Z1885,Z1885⟩,(R Z2880 u40 40),Z4680⟩,⟨⟨Z950,Z5853,Z950,Z950⟩,⟨Z2142,Z6791,Z2142,Z2142⟩,(R u127 Z3153 127),(R Z4902 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5075 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1267 90),Z6120,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2375,Z7118,Z2375,Z2375⟩,Z3412⟩,⟨⟨(R u1 Z414 1),(R Z5314 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1538 90),(R Z6455 u92 92),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R Z7650 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3759⟩,⟨⟨Z717,Z5659,Z717,Z717⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6616,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R Z2988 u26 26),(R Z4752 u86 86)⟩,⟨⟨(R u82 Z999 82),Z5959,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2168,Z6847,Z2168,Z2168⟩,Z3201,(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5137,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1343,Z6159,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7159,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨(R Z482 u26 26),(R Z5367 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6496,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7727,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3830⟩,⟨⟨(R u79 Z748 79),Z5736,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6696,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3012,(R Z4795 u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6008,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2238 u108 108),Z6935,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3239 63),(R Z4962 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5009 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),Z6058,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2261 44),Z6991,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z270 u38 38),(R Z5197 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1452,Z6287,Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z7425 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨(R u44 Z581 44),(R (R Z5416 u86 86) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1817,Z6540,Z1817,Z1817⟩,(R u102 Z2796 102),(R Z4108 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5829 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2128,Z6738,Z2128,Z2128⟩,Z3108,Z4858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5049 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1197 24),Z6091,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2351,Z7069,Z2351,Z2351⟩,Z3325⟩,⟨⟨(R u79 Z343 79),Z5264,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1508,Z6342,Z1508,Z1508⟩,⟨(R u113 Z2575 113),(R Z7575 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3703⟩,⟨⟨Z688,(R Z5506 u120 120),Z688,Z688⟩,⟨(R Z1896 u38 38),Z6580,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2932 49),(R Z4721 u120 120)⟩,⟨⟨(R Z964 u81 81),Z5859,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2146,(R Z6818 u92 92),Z2146,Z2146⟩,(R u127 Z3164 127),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5084 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1280,Z6127,Z1280,Z1280⟩,⟨(R u102 Z2382 102),Z7124,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3418⟩,⟨⟨(R u65 Z434 65),(R Z5323 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6479 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z7685 u92 92),Z2647,Z2647⟩,Z3769⟩,⟨⟨Z721,Z5701,Z721,Z721⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6624,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z2992,Z4767⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5970,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2179,Z6883,Z2179,Z2179⟩,Z3214,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨Z194,Z5146,Z194,Z194⟩,⟨(R Z1389 u92 92),Z6165,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7170,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3524⟩,⟨⟨(R u90 Z491 90),(R Z5372 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6511,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z7732,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3854⟩,⟨⟨(R u79 Z753 79),Z5746,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2084,Z6704,Z2084,Z2084⟩,(R u127 Z3045 127),Z4800⟩,⟨⟨(R u24 Z1080 24),Z6020,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u44 Z2245 44),Z6945,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3249 127),(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5034 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1185 24),Z6064,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2300,Z7000,Z2300,Z2300⟩,(R u127 Z3291 127)⟩,⟨⟨(R u102 Z277 102),(R Z5206 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1478,Z6298,Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z7435,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3639⟩,⟨⟨(R u15 Z622 15),Z5441,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6556,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u63 Z2814 63),(R Z4255 u86 86)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5840 u120 120),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2134,Z6747,Z2134,Z2134⟩,(R (R Z3121 u92 92) u108 108),Z4884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5053 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1201 24),Z6096,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2358,Z7073,Z2358,Z2358⟩,Z3353⟩,⟨⟨(R u24 Z365 24),Z5292,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1515,Z6406,Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R Z7633 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3742⟩,⟨⟨Z694,Z5596,Z694,Z694⟩,⟨Z1923,Z6594,Z1923,Z1923⟩,(R u113 Z2947 113),(R Z4736 u76 76)⟩,⟨⟨(R Z969 u81 81),(R Z5867 u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z2150 44),(R Z6827 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3177,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5091,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6135,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u102 Z2391 102),Z7131,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3456⟩,⟨⟨(R u65 Z447 65),(R Z5341 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6484 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,Z7694,Z2669,Z2669⟩,Z3794⟩,⟨⟨(R u15 Z734 15),Z5725,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1970 102),Z6660,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3002,Z4780⟩,⟨⟨Z1048,Z5990,Z1048,Z1048⟩,⟨(R Z2183 u108 108),Z6891,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3223,(R (R Z4946 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5177,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1400,Z6242,Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z7297,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3559⟩,⟨⟨(R u15 Z513 15),(R Z5399 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6520,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z7758,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3874⟩,⟨⟨Z758,(R Z5750 u120 120),Z758,Z758⟩,⟨Z2104,Z6711,Z2104,Z2104⟩,(R u127 Z3056 127),(R Z4810 u120 120)⟩,⟨⟨(R u24 Z1090 24),Z6030,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u44 Z2249 44),Z6969,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3253 127),(R Z4989 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5039 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1189 24),Z6070,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2327,Z7031,Z2327,Z2327⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z294 u86 86),(R Z5219 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1495,Z6311,Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z7450,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3647⟩,⟨⟨(R u79 Z647 79),Z5460,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6562,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R Z2855 u120 120),Z4652⟩,⟨⟨Z939,Z5846,Z939,Z939⟩,⟨(R u44 Z2138 44),Z6782,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u63 Z3128 63),Z4894⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5057 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1260 u26 26),Z6106,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2367,(R Z7114 u92 92),Z2367,Z2367⟩,Z3376⟩,⟨⟨(R u104 Z392 104),(R Z5307 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1529,Z6436,Z1529,Z1529⟩,⟨(R u113 Z2622 113),(R Z7641 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3747⟩,⟨⟨Z705,Z5628,Z705,Z705⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6600,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z2965,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z978,(R Z5872 u120 120),Z978,Z978⟩,⟨Z2154,Z6836,Z2154,Z2154⟩,Z3196,(R Z4924 u76 76)⟩⟩,⟨⟨⟨Z162,Z5123,Z162,Z162⟩,⟨(R u90 (R u82 Z1332 82) 90),Z6147,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2397,Z7136,Z2397,Z2397⟩,Z3465⟩,⟨⟨Z455,(R Z5359 u86 86),Z455,Z455⟩,⟨Z1606,(R Z6491 u92 92),Z1606,Z1606⟩,⟨(R Z2695 u120 120),Z7709,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3816⟩,⟨⟨(R u79 Z744 79),Z5732,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2004 104),Z6672,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u90 Z3006 90),(R Z4784 u86 86)⟩,⟨⟨Z1069,Z5998,Z1069,Z1069⟩,⟨(R Z2188 u108 108),Z6900,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3227,(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,Z6254,Z1404,Z1404⟩,⟨(R u49 Z2524 49),Z7350,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R u79 Z550 79),(R Z5404 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1737 u38 38),Z6528,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z7768,Z2753,Z2753⟩,Z3880⟩,⟨⟨(R u15 Z767 15),Z5819,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,(R Z6719 u92 92),Z2109,Z2109⟩,(R u127 Z3063 127),(R Z4835 u120 120)⟩,⟨⟨(R Z1101 u18 18),Z6039,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6978 u92 92),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u127 Z3257 127),(R Z4998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5006 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1171,Z6052,Z1171,Z1171⟩,⟨(R u44 Z2258 44),Z6983,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3263 127)⟩,⟨⟨Z249,(R Z5193 u86 86),Z249,Z249⟩,⟨(R Z1418 u26 26),Z6282,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2530 113),Z7420,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩,⟨⟨(R Z562 u76 76),(R Z5413 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1813 u100 100),Z6535,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2778 u38 38),(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u79 Z793 79),Z5826,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2119,Z6729,Z2119,Z2119⟩,(R u44 Z3087 44),Z4855⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5045 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1194 24),Z6087,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2347,Z7053,Z2347,Z2347⟩,Z3320⟩,⟨⟨(R u79 Z334 79),Z5247,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1502,Z6335,Z1502,Z1502⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7460,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3670⟩,⟨⟨(R u79 Z659 79),(R Z5500 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),Z6568,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2912,(R Z4681 u120 120)⟩,⟨⟨Z951,Z5855,Z951,Z951⟩,⟨Z2143,Z6807,Z2143,Z2143⟩,(R u127 Z3154 127),(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5076 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1268 90),(R Z6122 u92 92),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2376 102),Z7119,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3413⟩,⟨⟨(R u1 Z415 1),(R Z5315 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1539 90),(R Z6460 u92 92),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R Z7657 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩,⟨⟨Z718,(R Z5660 u120 120),Z718,Z718⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6619,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R Z2989 u26 26),Z4753⟩,⟨⟨(R u82 Z1000 82),Z5960,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2169,Z6854,Z2169,Z2169⟩,Z3208,(R (R Z4934 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5141,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1349,Z6160,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7161,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3517⟩,⟨⟨(R Z483 u26 26),(R Z5369 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1656 u88 88),Z6503,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,Z7728,Z2700,Z2700⟩,Z3842⟩,⟨⟨(R u79 Z749 79),Z5737,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6699,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u63 Z3025 63),(R (R Z4796 u86 86) u120 120)⟩,⟨⟨(R Z1075 u81 81),Z6015,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2240 u108 108),Z6936,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3244 63),(R (R Z4963 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5010 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1180 u88 88),Z6059,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6992,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z271 u38 38),(R Z5201 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1464,Z6290,Z1464,Z1464⟩,⟨(R u113 Z2537 113),(R Z7431 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632⟩,⟨⟨Z582,(R Z5417 u86 86),Z582,Z582⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6547,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R (R Z2801 u86 86) u120 120),(R Z4116 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5833,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2130,Z6739,Z2130,Z2130⟩,(R Z3118 u108 108),Z4876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5050 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1198 24),Z6092,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2352,(R Z7070 u92 92),Z2352,Z2352⟩,Z3327⟩,⟨⟨(R u79 Z346 79),(R Z5265 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1509,Z6346,Z1509,Z1509⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7586,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3706⟩,⟨⟨Z689,(R Z5507 u120 120),Z689,Z689⟩,⟨Z1897,Z6588,Z1897,Z1897⟩,(R u113 Z2940 113),Z4731⟩,⟨⟨(R Z965 u81 81),(R Z5863 u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u44 Z2147 44),(R Z6819 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3165 127),(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5085 u86 86) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1287 u81 81),Z6128,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u102 Z2383 102),Z7125,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3420⟩,⟨⟨(R u65 Z437 65),(R (R Z5324 u86 86) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6480 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),(R Z7686 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3771⟩,⟨⟨Z722,Z5703,Z722,Z722⟩,⟨(R u102 Z1967 102),Z6627,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2994,(R Z4768 u86 86)⟩,⟨⟨Z1023,(R Z5983 u92 92),Z1023,Z1023⟩,⟨Z2180,Z6886,Z2180,Z2180⟩,Z3216,(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5173,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1390 u92 92),Z6167,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z7171,Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u90 Z502 90),(R Z5393 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z7739,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3866⟩,⟨⟨(R u79 Z754 79),(R Z5747 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2089,Z6707,Z2089,Z2089⟩,(R u127 Z3049 127),Z4802⟩,⟨⟨Z1084,Z6022,Z1084,Z1084⟩,⟨(R u44 Z2246 44),Z6961,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3250 127),(R Z4986 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5036 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1186 24),Z6066,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2303,Z7006,Z2303,Z2303⟩,(R u127 Z3293 127)⟩,⟨⟨(R u102 Z282 102),(R Z5207 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1481,(R Z6302 u92 92),Z1481,Z1481⟩,⟨(R u49 Z2543 49),Z7441,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3641⟩,⟨⟨(R u15 Z634 15),Z5443,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6558,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u127 Z2847 127),(R Z4272 u86 86)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5841,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2135,Z6764,Z2135,Z2135⟩,(R (R Z3122 u92 92) u108 108),Z4885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5054 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1202 24),Z6098,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2360,Z7079,Z2360,Z2360⟩,Z3372⟩,⟨⟨(R u104 Z383 104),Z5294,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1516,Z6408,Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z7634 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3743⟩,⟨⟨Z695,(R Z5605 u120 120),Z695,Z695⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6595,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u113 Z2952 113),(R Z4738 u76 76)⟩,⟨⟨Z970,(R Z5869 u120 120),Z970,Z970⟩,⟨(R u44 Z2151 44),Z6829,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3182,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5099 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6136,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u102 Z2392 102),Z7133,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3458⟩,⟨⟨(R u65 Z449 65),(R Z5348 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6486 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2682,Z7695,Z2682,Z2682⟩,Z3810⟩,⟨⟨(R u15 Z741 15),Z5726,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1975 102),Z6664,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3003,(R Z4781 u120 120)⟩,⟨⟨Z1063,Z5991,Z1063,Z1063⟩,⟨(R Z2184 u108 108),Z6892,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3224,(R (R Z4948 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5179,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1401,(R Z6246 u92 92),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z7332 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨(R u15 Z517 15),(R (R Z5400 u86 86) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6522,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z7765,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3875⟩,⟨⟨(R u15 Z760 15),(R Z5751 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2105,Z6712,Z2105,Z2105⟩,(R u127 Z3057 127),Z4811⟩,⟨⟨(R u24 Z1091 24),Z6031,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6971 u92 92),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3254 127),(R Z4990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5040 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1190 24),Z6071,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2328,Z7032,Z2328,Z2328⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z305 15),Z5220,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1496,Z6312,Z1496,Z1496⟩,⟨(R u49 Z2549 49),Z7451,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨(R u79 Z648 79),(R Z5461 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1834 36),Z6563,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u24 Z2863 24),Z4660⟩,⟨⟨Z941,(R Z5847 u120 120),Z941,Z941⟩,⟨(R u44 Z2139 44),Z6783,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u63 Z3140 63),Z4897⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5062,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u90 Z1262 90),Z6108,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2369 u38 38),(R Z7115 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3378⟩,⟨⟨(R u104 Z394 104),Z5308,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1532 90),Z6440,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2623 113),(R Z7642 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3749⟩,⟨⟨Z708,Z5636,Z708,Z708⟩,⟨(R u102 Z1955 102),Z6607,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2966,(R Z4749 u76 76)⟩,⟨⟨Z979,Z5954,Z979,Z979⟩,⟨Z2155,Z6837,Z2155,Z2155⟩,Z3197,(R Z4926 u76 76)⟩⟩,⟨⟨⟨Z173,Z5134,Z173,Z173⟩,⟨(R u90 Z1333 90),Z6148,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7142,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3467⟩,⟨⟨Z460,(R (R Z5360 u86 86) u120 120),Z460,Z460⟩,⟨(R u24 Z1617 24),(R Z6492 u92 92),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7710,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3817⟩,⟨⟨(R u79 Z745 79),Z5733,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2009 104),Z6691,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u90 Z3007 90),(R Z4788 u86 86)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5999,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2191 44),Z6922,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3228,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5187 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1411,Z6255,Z1411,Z1411⟩,⟨(R u113 Z2525 113),Z7351,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3591⟩,⟨⟨(R u79 Z551 79),(R (R Z5405 u86 86) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u100 100),Z6530,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2755,Z7794,Z2755,Z2755⟩,Z3881⟩,⟨⟨(R u79 Z786 79),(R Z5820 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2110,Z6720,Z2110,Z2110⟩,Z3068,Z4836⟩,⟨⟨Z1129,Z6040,Z1129,Z1129⟩,⟨(R u44 Z2254 44),(R Z6979 u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3258 127),(R (R Z4999 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5007 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1176 u88 88),(R Z6054 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6989,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3264⟩,⟨⟨Z261,(R Z5195 u86 86),Z261,Z261⟩,⟨(R Z1420 u26 26),Z6284,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2531 113),(R Z7423 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3614⟩,⟨⟨Z579,(R Z5414 u86 86),Z579,Z579⟩,⟨(R Z1814 u100 100),Z6536,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2779 u38 38),(R Z4096 u76 76)⟩,⟨⟨(R u79 Z794 79),Z5827,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2121,Z6730,Z2121,Z2121⟩,(R u44 Z3091 44),(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5046 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1195 24),Z6088,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2348,Z7057,Z2348,Z2348⟩,Z3323⟩,⟨⟨(R u79 Z335 79),(R Z5255 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,Z6336,Z1503,Z1503⟩,⟨(R u113 Z2572 113),Z7486,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),(R Z5503 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),Z6570,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2920 49),Z4688⟩,⟨⟨Z952,(R Z5857 u120 120),Z952,Z952⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,(R u127 Z3162 127),(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5077 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1271 90),(R Z6124 u92 92),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2377,Z7120,Z2377,Z2377⟩,Z3415⟩,⟨⟨(R u1 Z426 1),(R Z5316 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1545 90),(R Z6470 u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2635 113),(R Z7664 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩,⟨⟨Z719,Z5661,Z719,Z719⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6620,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R Z2990 u26 26),Z4757⟩,⟨⟨Z1006,Z5966,Z1006,Z1006⟩,⟨Z2170,Z6881,Z2170,Z2170⟩,Z3210,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5144,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1387,Z6163,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7162,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3519⟩,⟨⟨(R Z484 u26 26),(R (R Z5370 u86 86) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6504,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2706 49),Z7730,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3847⟩,⟨⟨(R u79 Z750 79),Z5739,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6700,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u63 Z3031 63),(R Z4797 u86 86)⟩,⟨⟨(R u24 Z1078 24),Z6016,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u44 Z2243 44),Z6943,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3247 63),(R Z4964 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5011 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1183 24),Z6062,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u44 Z2265 44),Z6998,(R u44 Z2265 44),(R u44 Z2265 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z272 u38 38),(R Z5204 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1470,Z6291,Z1470,Z1470⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7432 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3635⟩,⟨⟨(R u44 Z585 44),Z5432,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u36 Z1821 36),Z6548,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2806,Z4168⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5834,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2131,Z6745,Z2131,Z2131⟩,(R Z3119 u92 92),Z4877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5051 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1199 24),Z6094,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2354,Z7071,Z2354,Z2354⟩,Z3328⟩,⟨⟨Z353,Z5266,Z353,Z353⟩,⟨Z1510,Z6347,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7594,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3729⟩,⟨⟨Z690,Z5508,Z690,Z690⟩,⟨(R u102 Z1899 102),Z6590,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2943 113),(R Z4734 u76 76)⟩,⟨⟨(R Z966 u81 81),Z5864,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 Z2148 44),(R Z6820 u92 92),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3166 127),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5086 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6131,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2384,Z7126,Z2384,Z2384⟩,Z3451⟩,⟨⟨(R u65 Z441 65),(R Z5325 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6481 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z7687 u92 92),Z2665,Z2665⟩,Z3773⟩,⟨⟨Z723,Z5704,Z723,Z723⟩,⟨(R u102 Z1968 102),Z6628,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u90 Z2995 90),Z4769⟩,⟨⟨Z1025,Z5986,Z1025,Z1025⟩,⟨Z2181,(R Z6889 u92 92),Z2181,Z2181⟩,Z3218,(R (R Z4941 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5174,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1392 u92 92),Z6168,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2478 u40 40),Z7172,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3546⟩,⟨⟨(R u90 Z504 90),(R Z5397 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6518,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),Z7755,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3868⟩,⟨⟨(R u79 Z755 79),Z5748,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2095,Z6708,Z2095,Z2095⟩,(R u127 Z3050 127),Z4808⟩,⟨⟨Z1085,Z6023,Z1085,Z1085⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6962,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3251 127),(R Z4987 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5037 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1187 24),Z6067,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2304,Z7007,Z2304,Z2304⟩,(R u127 Z3294 127)⟩,⟨⟨(R u102 Z286 102),Z5211,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1482,Z6306,Z1482,Z1482⟩,⟨(R u49 Z2544 49),Z7442,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642⟩,⟨⟨(R u79 Z645 79),Z5452,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1828 36),Z6559,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z2850 127),(R Z4300 u86 86)⟩,⟨⟨Z917,Z5843,Z917,Z917⟩,⟨Z2136,Z6768,Z2136,Z2136⟩,(R (R Z3123 u92 92) u108 108),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5055 u76 76) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1204 24),Z6099,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2361,Z7096,Z2361,Z2361⟩,Z3373⟩,⟨⟨(R u104 Z386 104),Z5299,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1520,Z6411,Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z7639 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3745⟩,⟨⟨Z702,Z5606,Z702,Z702⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6596,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u113 Z2955 113),(R Z4740 u76 76)⟩,⟨⟨(R u24 Z975 24),(R Z5870 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u44 Z2152 44),Z6830,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3194,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1324 90),Z6139,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2393,Z7134,Z2393,Z2393⟩,Z3460⟩,⟨⟨(R u65 Z450 65),(R Z5350 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6488 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2688,Z7702,Z2688,Z2688⟩,Z3813⟩,⟨⟨(R u79 Z742 79),Z5727,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z6667,Z1977,Z1977⟩,(R u90 Z3004 90),Z4782⟩,⟨⟨Z1064,Z5994,Z1064,Z1064⟩,⟨(R Z2185 u108 108),Z6898,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3225,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5183,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1402,(R Z6248 u92 92),Z1402,Z1402⟩,⟨(R u49 Z2513 49),(R Z7340 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3581⟩,⟨⟨(R u15 Z518 15),(R Z5401 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6524,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z7766,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3877⟩,⟨⟨(R u15 Z762 15),Z5752,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,Z6713,Z2107,Z2107⟩,(R u127 Z3061 127),Z4812⟩,⟨⟨(R u24 Z1092 24),Z6032,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6972 u92 92),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R u127 Z3255 127),(R Z4991 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5041 u76 76),Z35,Z35⟩,⟨(R u24 Z1191 24),Z6078,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2342,Z7033,Z2342,Z2342⟩,(R Z3316 u120 120)⟩,⟨⟨(R u15 Z308 15),Z5236,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1497,Z6314,Z1497,Z1497⟩,⟨(R u113 Z2568 113),Z7452,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3663⟩,⟨⟨(R u79 Z656 79),Z5462,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6564,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u24 Z2872 24),(R Z4661 u120 120)⟩,⟨⟨Z948,Z5848,Z948,Z948⟩,⟨(R u44 Z2140 44),Z6784,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3151 127),(R Z4898 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5070 u120 120),Z88,Z88⟩,⟨(R u90 Z1264 90),Z6110,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2370 u38 38),(R Z7116 u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3380⟩,⟨⟨(R u104 Z397 104),(R Z5310 u120 120),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1533 90),(R Z6450 u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2624 113),(R Z7643 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3756⟩,⟨⟨Z710,Z5649,Z710,Z710⟩,⟨(R u102 Z1960 102),Z6608,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2977,(R Z4750 u76 76)⟩,⟨⟨(R u24 Z988 24),Z5955,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2156,Z6838,Z2156,Z2156⟩,Z3199,(R Z4930 u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5135 u120 120),Z179,Z179⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6155,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7144,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498⟩,⟨⟨Z470,(R Z5361 u86 86),Z470,Z470⟩,⟨Z1629,Z6494,Z1629,Z1629⟩,⟨(R Z2697 u100 100),Z7720,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3823⟩,⟨⟨(R u79 Z746 79),Z5734,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2010 104),Z6692,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3008,(R Z4792 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6000,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2236 u108 108),Z6930,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3229,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5188,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1412,Z6256,Z1412,Z1412⟩,⟨(R u113 Z2526 113),Z7395,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3594⟩,⟨⟨(R u79 Z555 79),(R Z5408 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,Z6531,Z1791,Z1791⟩,⟨Z2768,Z7839,Z2768,Z2768⟩,Z3882⟩,⟨⟨(R u79 Z787 79),Z5822,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2112,Z6721,Z2112,Z2112⟩,Z3071,Z4838⟩,⟨⟨(R u24 Z1130 24),Z6042,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u44 Z2255 44),(R Z6980 u92 92),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3259 127),(R Z5000 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19019 ok19019)
