import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s33764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 7969885253729721565240) (lf 90117)) (node (lf 10773348927598900822020) (lf 6715425576528734748700) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 972882532000006152) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 7231754255613330292744) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3359067) (lf 1098986069003436100) (lf 5033517067)) (node (lf 16174669969) (lf 13690830888) (lf 16174669969) (lf 16174669969)) (node (lf 42336231399437) (lf 122610042732580) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 7748524298456525225992) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1728659) (lf 89620666974236) (lf 1728659) (lf 1728659)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089990970752647314) (lf 1099000916571226162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 882803388063301668) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478164998020038606860) (lf 13087801408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570810909) (lf 131955220676686) (lf 68723570810909) (lf 68723570810909)) (node (lf 51132995575837) (lf 972886377539240006) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054572732) (lf 8117414160427787976742) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1138823) (lf 3440943) (lf 9003002001051137835064) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9297996768450533867548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 860278797688422412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 6789149491433807593480) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 9002984000946279481426) (lf 9887797112474035109892)) (node (lf 92487031319405306755432466) (lf 1135043453861691432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121509793849485) (lf 860290894061338662) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315699) (lf 9003001974662858768392) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 10939433000) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 113262180548666) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426781003847) (lf 1044936275599810616) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 103361341259812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 13825761358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472885) (lf 138552827412566) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 1044946171204460618) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 9003056034351061729318) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 8117540273311982485564) (lf 9463472261)) (node (lf 10994736881380318601250) (lf 131951865233436) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7046995977) (lf 1004421473555382284) (lf 7046995977) (lf 7046995977)) (node (lf 8255266859) (lf 7231925392399170682888) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 9297978767246163886132) (lf 64325255864371) (lf 64325255864371)) (node (lf 999912930287337614) (lf 122606687453222) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 8117414146134136815628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1319049) (lf 927840490224205876) (lf 1319049) (lf 1319049)) (node (lf 16711688377) (lf 12885590080) (lf 16711688377) (lf 16711688377)) (node (lf 5973401685) (lf 1044938474623066172) (lf 5973401685) (lf 5973401685)) (node (lf 16980599019) (lf 1098997064119549988) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 16644595832) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 118760074371160) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1098993770618060882) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 828760195219259442) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 8560199085085080240196) (lf 13355835527)) (node (lf 1433647) (lf 100061195714600) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 105015708942372) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 7305757404690416893960) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702859493557) (lf 119858847760436) (lf 134702859493557) (lf 134702859493557)) (node (lf 50033618231379) (lf 1004403883919212594) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 765703198936973348) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 1135019264605585484) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 990899682979577924) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 6789203551122010554406) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1581217) (lf 113259361976336) (lf 1581217) (lf 1581217)) (node (lf 680003) (lf 860288693024784392) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1044957723861254236) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 7231970454783723536440) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 7969903268128231079992) (lf 90119)) (node (lf 56628003282983) (lf 98966515908636) (lf 56628003282983) (lf 56628003282983)) (node (lf 6912925767) (lf 1004423672310235144) (lf 6912925767) (lf 6912925767)) (node (lf 15638257863) (lf 801715503818375176) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3539291) (lf 8560262136579375169606) (lf 13624254603)) (node (lf 16174817425) (lf 1080977167783411752) (lf 16174817425) (lf 16174817425)) (node (lf 6241755205) (lf 127550328922148) (lf 6241755205) (lf 6241755205)) (node (lf 1990771) (lf 891787500258377736) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 89620667334684) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 1116992771199762486) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610195) (lf 882806688410271800) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643491687329514818043960) (lf 846777889042399268) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832345243) (lf 1135012670153392192) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187765) (lf 14362001492) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766861) (lf 1044943978019749958) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056863) (lf 7305793449980110340134) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3162419) (lf 7305793462074738245692) (lf 1204363)) (node (lf 31338833174537) (lf 9298023790048298139676) (lf 31338833174537) (lf 31338833174537)) (node (lf 4765294601) (lf 1004403881369075724) (lf 4765294601) (lf 4765294601)) (node (lf 108807751488355205487820840) (lf 8117315064743311228936) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10537246859) (lf 3285391) (lf 8560280160873489334360) (lf 10537246859)) (node (lf 102816485367955) (lf 837765193840148526) (lf 102816485367955) (lf 102816485367955)) (node (lf 112713499443340) (lf 1004411579695415334) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306159669) (lf 828739301008506892) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1761431) (lf 1335336) (lf 1761431) (lf 1761431)) (node (lf 66524816023593) (lf 1135009369000935482) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804250415315) (lf 1099000916973879352) (lf 135804250415315) (lf 135804250415315)) (node (lf 136904835801273) (lf 972885277557686308) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778267) (lf 1335380) (lf 778267) (lf 778267)) (node (lf 12685058205) (lf 136355548954736) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1098989372571549770) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 8560118005998136262698) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 990895279363031100) (lf 13221601413)) (node (lf 11745452171) (lf 819754091852234792) (lf 11745452171) (lf 11745452171)) (node (lf 7047159817) (lf 1044912086343999500) (lf 7047159817) (lf 7047159817)) (node (lf 16846250187) (lf 9002812823478508863496) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286629) (lf 7527136372163099492404) (lf 33538930286629) (lf 33538930286629)) (node (lf 647245) (lf 1004403883382341674) (lf 647245) (lf 647245)) (node (lf 136905641205941) (lf 8117450174931155845132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1777801) (lf 12080930868) (lf 1777801) (lf 1777801)) (node (lf 33539064422427) (lf 119859653066816) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 1099000917242314812) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 1099005860212703268) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 85771570872336) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601592) (lf 12818677855) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 1004423677678944344) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 8560136024794692288562) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 8117513256112264724548) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 864793387331960872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634058124478226456770) (lf 107764957872164) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 8117414143935113560072) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 89619861667856) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 63227623530515) (lf 882803389875388466) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712130775) (lf 882796790993436708) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 918836589504331834) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 119860458373196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 1044942872669577284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 8117369124431514189862) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 319523) (lf 117657408552976) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1004406080123928584) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1099000919389798492) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 8117414170323392626744) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 945857084065988664) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7527091322972686172188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 105012488142856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 891787497707962376) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3162467) (lf 1044943972449714246) (lf 13624369291)) (node (lf 32439150206995) (lf 138546787287080) (lf 32439150206995) (lf 32439150206995)) (node (lf 6241755149) (lf 14966161444) (lf 6241755149) (lf 6241755149)) (node (lf 7718199347) (lf 8117513223126915891208) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286277) (lf 1134996726765027356) (lf 1286277) (lf 1286277)) (node (lf 9076653869361651826838) (lf 136351656640566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133264076869) (lf 945860937456959544) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554777) (lf 990893079265738788) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12684894365) (lf 963882483530252364) (lf 12684894365) (lf 12684894365)) (node (lf 12685107381) (lf 16107044948) (lf 12685107381) (lf 12685107381)) (node (lf 138553297944780) (lf 122608834936902) (lf 138553297944780) (lf 138553297944780)) (node (lf 974943) (lf 9002893904764476096550) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8560172059089269456956) (lf 1597587)) (node (lf 57728185999397) (lf 8855355975473992138780) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047159879) (lf 882782499154460684) (lf 7047159879) (lf 7047159879)) (node (lf 1117024664621465828) (lf 6789167505832317108232) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112709673787525) (lf 3178869) (lf 1044956067077619804) (lf 112709673787525)) (node (lf 6863008549520194945170) (lf 11677630510) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 972882534013272102) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 8560036924712169029644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 138550948364346) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1004411581171810364) (lf 135804116164807) (lf 135804116164807)) (node (lf 9187586568371679461560) (lf 1098986069003108388) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86441664369572614215221262) (lf 14362632278) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 105012756471820) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1004421478253002834) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 7969876238833885413418) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 7748524331441874059332) (lf 4764803079)) (node (lf 15771984011) (lf 963869282075574312) (lf 15771984011) (lf 15771984011)) (node (lf 58829979639883) (lf 1098983321835044876) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930637) (lf 7453313342881852227592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3441021) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136882) (lf 112162266251316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 647185) (lf 1004410480452206634) (lf 647185) (lf 647185)) (node (lf 1135043461982863540) (lf 8117477196528920117260) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14564139169) (lf 837769597188259894) (lf 14564139169) (lf 14564139169)) (node (lf 94905178124558541550665754) (lf 9298276011418640646208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 909834889686761540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 6936741474914936373286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 7600869285471334072336) (lf 1318945) (lf 1318945)) (node (lf 12953559225) (lf 74773166325768) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 118760074477656) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 8560172053591711318066) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9731907719) (lf 3162451) (lf 8560262135479863541828) (lf 9731907719)) (node (lf 11745419407) (lf 1116994970222805032) (lf 11745419407) (lf 11745419407)) (node (lf 8634058124478159274122) (lf 122608834625572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7305793433487435923464) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422740499) (lf 864780748316999696) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 8855274924974350483510) (lf 30239992635415) (lf 30239992635415)) (node (lf 102158438020456222141603906) (lf 1004418177570586674) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 1044926379994693668) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 138552156323916) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 122608700719172) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 6936804525309719674918) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 138548129792016) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 891817738707189768) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 1099005865245966440) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 7305793459875714990136) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 972878681830260792) (lf 1138821)) (node (lf 819750800901554310) (lf 7084387479601361141788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575865442498) (lf 1098953083654496264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 74774038741000) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3539303) (lf 9003002010946742485066) (lf 42333143965709)) (node (lf 63225878437907) (lf 16107044904) (lf 63225878437907) (lf 63225878437907)) (node (lf 59928551661581) (lf 860285396503117862) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 972852293551194120) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 105564055535656) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 9150449853951027707962) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262711230532) (lf 1004421476508172344) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 141303956283625) (lf 882808885621522468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684861581) (lf 1080976073842098252) (lf 12684861581) (lf 12684861581)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 138553297830044) (lf 972888583004946506) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105591) (lf 8560280133385698639910) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 8560181066288524214332) (lf 4630585349)) (node (lf 1400875) (lf 10469670940) (lf 1400875) (lf 1400875)) (node (lf 860229) (lf 945860934504169484) (lf 860229) (lf 860229)) (node (lf 136355549880548) (lf 7969759126551875895304) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 6863008549512073887796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 113813078204559) (lf 1044940128051331110) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434528969722038816768052) (lf 7969822179145682452492) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1777815) (lf 819754099167117364) (lf 1777815) (lf 1777815)) (node (lf 16711622839) (lf 9150503900445091135552) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 972882535489667132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 990907372917112868) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 1135026965952036954) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 105015709261880) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1044950569250971730) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 6936804531906789441586) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 891820485607211076) (lf 10134560903)) (node (lf 1400973) (lf 837769590141796392) (lf 1400973) (lf 1400973)) (node (lf 99740291233317385788735498) (lf 105014769303588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408012) (lf 8560117987306438590472) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058227) (lf 12080283700) (lf 12685058227) (lf 12685058227)) (node (lf 7583932433) (lf 1044957720505810986) (lf 7583932433) (lf 7583932433)) (node (lf 2023543) (lf 8117540246923703418892) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 981896874993287244) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 945863680263340100) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 8117333095634495160358) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319069) (lf 105562780467216) (lf 1319069) (lf 1319069)) (node (lf 1597507) (lf 860280996443275272) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1098997064119607384) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 8560262125584258891826) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1812045835) (lf 3342675) (lf 990899677409542212) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 12885426216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315497035) (lf 115455096930340) (lf 7315497035) (lf 7315497035)) (node (lf 16040714415) (lf 8117450172732132589576) (lf 16040714415) (lf 16040714415))) (node (node (lf 10109185075051814371347) (lf 107212048072720) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 93696104730989123407855654) (lf 864791189650931766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410953375891) (lf 1044932977064927282) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 846770192460890148) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962124) (lf 927847087293972544) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860061) (lf 963883575726997582) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 909835982755938374) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975708) (lf 8560118003799113007142) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773132748219717271556) (lf 918820090991149084) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 112163408068740) (lf 1004413776705437704) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274535) (lf 630578717038575624) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8117450199120411656248) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8117459206319666413624) (lf 155653)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 972852292678778888) (lf 5839118407) (lf 5839118407)) (node (lf 108203214782563847118569510) (lf 8559919828922833928200) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9597722763) (lf 3391835) (lf 7969903275824812474438) (lf 9597722763)) (node (lf 1581201) (lf 1080976068271767592) (lf 1581201) (lf 1581201)) (node (lf 59929625469003) (lf 120959097602084) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194345) (lf 7969885227341442498568) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 9150503894947532996662) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929206034056095482002) (lf 860290895269298232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 972875381952888868) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164998020239958028) (lf 1080969474624847936) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11658630518499585720348) (lf 136353267253326) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 68725718556701) (lf 1004421477447696454) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204125884) (lf 8560136018197622521894) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1204359) (lf 3457327) (lf 1044936275868319800) (lf 1204359)) (node (lf 31338833174565) (lf 7527136358968959959068) (lf 31338833174565) (lf 31338833174565)) (node (lf 581701) (lf 1004393985764278284) (lf 581701) (lf 581701)) (node (lf 66528037642281) (lf 6936723444023752441864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797112474236461060) (lf 3260781) (lf 8560280157574954451026) (lf 9887797112474236461060)) (node (lf 102816619602099) (lf 6715425586424339398702) (lf 102816619602099) (lf 102816619602099)) (node (lf 121509793800333) (lf 882810541465698342) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 1044909887589253128) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 13086916648) (lf 1237139) (lf 1237139)) (node (lf 35737953542185) (lf 981886979388637242) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 1044957721445335096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 1098981670956531748) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270363) (lf 13826023502) (lf 270363) (lf 270363)) (node (lf 12953559197) (lf 131956025983066) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 1044957722653294666) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7231952432688632627242) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122437) (lf 3440955) (lf 8560262131081817030716) (lf 1122437)) (node (lf 10994736874783047434250) (lf 136349911810076) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 860249) (lf 990868890211549196) (lf 860249) (lf 860249)) (node (lf 7181262891) (lf 7305712368694143107080) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3473785) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 7084387492795500675124) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978770998050958) (lf 1098983323579875366) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 8560136003903971360780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1515681) (lf 963869287243235380) (lf 1515681) (lf 1515681)) (node (lf 1116998273120780468) (lf 1116998268757901376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882133) (lf 103361341546556) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 1044956066809085988) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 16912769148) (lf 1826971) (lf 1826971)) (node (lf 1581121) (lf 122610311200831) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1099000918718709842) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 9002839868166017318962) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 909834884116725828) (lf 11208417415)) (node (lf 25841409253391) (lf 12214255656) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410282221707) (lf 122607894986788) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 7453331357280361742344) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 16443187381) (lf 9298140896832749518900) (lf 16443187381) (lf 16443187381)) (node (lf 63227757764691) (lf 846774592856358962) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 801731996492808228) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 1116992774085738550) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8043744298613848326220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 990899676537126980) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 6936777503711955402790) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329809) (lf 963849490866536464) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 1004403881100640264) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 120953527591004) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7305757431078695960632) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 909828287046959160) (lf 155655)) (node (lf 30239724199943) (lf 9297969746852769595420) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839052807) (lf 1044940126038065160) (lf 5839052807) (lf 5839052807)) (node (lf 15638257831) (lf 828737101985251336) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3244381) (lf 9002983994349209714758) (lf 11476787339)) (node (lf 131954281660560) (lf 688168) (lf 131954281660560) (lf 131954281660560)) (node (lf 7315497029) (lf 127558314950692) (lf 7315497029) (lf 7315497029)) (node (lf 7852679251) (lf 9002902895471056437256) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 981874339434151964) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995625029) (lf 1004410481391730744) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445145505848) (lf 882806686598234148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230797) (lf 927853686511222860) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 14630469716) (lf 12953559227) (lf 12953559227)) (node (lf 121510733389981) (lf 1044943972181205062) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 7969876236634862157862) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3227955) (lf 7453367414664683094076) (lf 1335435)) (node (lf 57728185999399) (lf 7600977378459460927516) (lf 57728185999399) (lf 57728185999399)) (node (lf 729159) (lf 846753702135431180) (lf 729159) (lf 729159)) (node (lf 136905372803303) (lf 8560036922513145774088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472331) (lf 3457393) (lf 990910672525819992) (lf 13758472331)) (node (lf 133603213615283) (lf 9297996778346138517550) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960038027404) (lf 909832139229970470) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867093) (lf 1044912086343516172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 1597480) (lf 12282159251) (lf 12282159251)) (node (lf 11511056563710617616424) (lf 117660227125306) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119311441748119) (lf 882810542942093372) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 990899676335603748) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 188431) (lf 1597524) (lf 188431) (lf 188431)) (node (lf 16980091061) (lf 138554572243056) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 1099000918181838922) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 828755797172748330) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1613957) (lf 3375425) (lf 9003002003250161090620) (lf 1613957)) (node (lf 15772016811) (lf 837768490630152232) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 1044957718492545036) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 6936804508817045258248) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 64325524332597) (lf 105565196386356) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583948877) (lf 1004406082405629994) (lf 7583948877) (lf 7583948877)) (node (lf 139104664461493) (lf 882782500026875916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1777849) (lf 1080962877555081268) (lf 1777849) (lf 1777849)) (node (lf 67624059232299) (lf 131954281152576) (lf 67624059232299) (lf 67624059232299)) (node (lf 16644776150) (lf 891820491177246788) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 134148204101668) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 9664004112) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 860264503768612872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1044953873624399960) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 9002857882564526833714) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122313) (lf 3293515) (lf 8560235113882099269700) (lf 1122313)) (node (lf 11745452199) (lf 918836583665713192) (lf 11745452199) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 107758515421220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 8560136001704948105224) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 810737552788455440) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 7084387493895012302902) (lf 31339772796967) (lf 31339772796967)) (node (lf 63228026216531) (lf 1004410480989077554) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 909818389160312868) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 12483584058) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8855419052257054507084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1044957722250641476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 8560090982201348735014) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 352291) (lf 119856431841296) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 882810539452432392) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 127556167499880) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 8560136028093227171896) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3424553) (lf 9002956965054864048184) (lf 548883)) (node (lf 88859811120682653817520134) (lf 819740899725983772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 74774039224328) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 972852292208590856) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3260771) (lf 9003056051943247773766) (lf 13624500363)) (node (lf 63225878454323) (lf 14362001448) (lf 63225878454323) (lf 63225878454323)) (node (lf 7315496973) (lf 134153237332004) (lf 7315496973) (lf 7315496973)) (node (lf 16577896691) (lf 9002956938666584981512) (lf 16577896691) (lf 16577896691))) (node (node (lf 1482909) (lf 1135014318951071772) (lf 1482909) (lf 1482909)) (node (lf 9076653868811560468630) (lf 7527136375461634375738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672078421) (lf 945857083193573432) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554745) (lf 1044936275599491108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14832378013) (lf 981896874993221667) (lf 14832378013) (lf 14832378013)) (node (lf 103916399665309) (lf 16643981396) (lf 103916399665309) (lf 103916399665309)) (node (lf 121510666272924) (lf 1099000917913403462) (lf 121510666272924) (lf 121510666272924)) (node (lf 909407) (lf 8560181054193896308774) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 882808888305942588) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 9298077833243826683932) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973270537) (lf 1004410478438940684) (lf 5973270537) (lf 5973270537)) (node (lf 131957033582820) (lf 6936741458422261956616) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537279629) (lf 3228021) (lf 9003056064037875679324) (lf 10537279629)) (node (lf 8929061901273753084066) (lf 117659421818926) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5302214727) (lf 990896932522786854) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389332) (lf 6936741460621285212172) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 11678277678) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 9298276008120105762874) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211661586583) (lf 1004413780195098684) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 972886377069330468) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319067) (lf 14362894422) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 12818571300) (lf 532543) (lf 532543)) (node (lf 942147) (lf 990907373118521426) (lf 942147) (lf 942147)) (node (lf 1827007) (lf 8560172049193664806954) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 7969885260326791331908) (lf 2617434119)) (node (lf 102816082649227) (lf 981883680853491752) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385855918146) (lf 1099000914021089292) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630988) (lf 7748461248061741924360) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 3506557) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447603) (lf 9298077846437966217268) (lf 103916265447603) (lf 103916265447603)) (node (lf 7583948817) (lf 1004413778987139114) (lf 7583948817) (lf 7583948817)) (node (lf 1117027414004498612) (lf 8560199054298754662412) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14564139145) (lf 864791194952532022) (lf 14564139145) (lf 14564139145)) (node (lf 94905178124558541550600218) (lf 927853679062138956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7231889380094826070054) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 98965710602256) (lf 2214830097) (lf 2214830097)) (node (lf 17248559293) (lf 122604673597448) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 118754504335448) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 9002893911361545863218) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907717) (lf 3227987) (lf 972885278900027460) (lf 9731907717)) (node (lf 16040452263) (lf 1135009369000722472) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 111063492804644) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422773267) (lf 878307490117713936) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 9150422830154240180278) (lf 65424633258023) (lf 65424633258023)) (node (lf 102158438020455122562727954) (lf 972882534818578482) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 91266713174052) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 1135009369000796218) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 9150666036628746534988) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294605) (lf 1098986074036666436) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719037) (lf 7231952430489609371686) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1466531) (lf 810733698323644444) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 891787499385962504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134155989721284) (lf 1099005860212703327) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457297) (lf 7453367412465659838520) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 9002983986652628320312) (lf 1204357)) (node (lf 1035927981531652258) (lf 837755298235498524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 963883583311200390) (lf 1099000913752653832) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161895) (lf 1098953083654012936) (lf 7584161895) (lf 7584161895))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 1098989367538319434) (lf 9887580933094851559428)) (node (lf 92484965266054652776169490) (lf 16643981352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59929625468941) (lf 801731999512805414) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 9002983960264349253640) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 112161125400616) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 9298023806540972556346) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106587207) (lf 990893079467360312) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283609) (lf 972880879511109668) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14832345229) (lf 1135019269370642508) (lf 14832345229) (lf 14832345229)) (node (lf 139100906021021) (lf 8855419057754612645974) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 972888576562495562) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 990883184735125542) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 8117477222917199183932) (lf 2483134469)) (node (lf 32438747488267) (lf 1116978477548601372) (lf 32438747488267) (lf 32438747488267)) (node (lf 565257) (lf 945832893937762316) (lf 565257) (lf 565257)) (node (lf 1925227) (lf 8560054936911655288840) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 3375481) (lf 13758472325) (lf 13758472325)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 1044926379995160614) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676543674628493180980) (lf 8117396131735627300876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416376969) (lf 819754092724666420) (lf 12416376969) (lf 12416376969)) (node (lf 12953526453) (lf 9298077853035035983936) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061472918) (lf 1004421476776607804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 1098993765584617508) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 16107462768) (lf 1826977) (lf 1826977)) (node (lf 1581247) (lf 105015977697340) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1044957723190165586) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7231952437086679138354) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 9002902928456405270596) (lf 11208302727)) (node (lf 12684976269) (lf 864791188308672552) (lf 12684976269) (lf 12684976269)) (node (lf 120410416455883) (lf 122606955348004) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788191944845590604) (lf 828737105475076104) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 1135006070466052148) (lf 134702859460787) (lf 134702859460787)) (node (lf 925713) (lf 122606955888682) (lf 925713) (lf 925713)) (node (lf 8121147479) (lf 972854492574449676) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 12215148598) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 13690896460) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 1004418178778546244) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558077) (lf 8560054953404329705510) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10805813393) (lf 918813494458548240) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 1004396184519131144) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1099000919121363032) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 9002983983354093436978) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2885787659) (lf 3424597) (lf 9003002007648207601732) (lf 2885787659)) (node (lf 1581231) (lf 1080969471201902632) (lf 1581231) (lf 1581231)) (node (lf 5167996941) (lf 122609640030244) (lf 5167996941) (lf 5167996941)) (node (lf 8855513644349823500462) (lf 8560172030501967134728) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 10939924496) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089990970954113218) (lf 1044957721042681906) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 1044928579017981988) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478164982626875817996) (lf 927848738507571264) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738221977629) (lf 13825114190) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398229021) (lf 1004413780866187334) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975676) (lf 828753598149492774) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10773348927599102173218) (lf 85767544438812) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1026932878448541828) (lf 945860934235734024) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 6124949611188743929864) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 8560172056890246201400) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 8560181064089500958776) (lf 286725)) (node (lf 30239724216359) (lf 7084360458003596869660) (lf 30239724216359) (lf 30239724216359)) (node (lf 6912860231) (lf 1004421473286946824) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 747672307484622856) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3440987) (lf 7969939304621831503942) (lf 10403029131)) (node (lf 1974465) (lf 1117004865827602472) (lf 1974465) (lf 1974465)) (node (lf 51132458688525) (lf 122610311200804) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952553) (lf 8117459179931387346952) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 981884780365381686) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076883) (lf 1004406083345154104) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943288) (lf 1044932977064558628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361549) (lf 1080971125838446656) (lf 10537361549) (lf 10537361549)) (node (lf 11658900736126696767540) (lf 138552290541646) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725718491165) (lf 990900776048754758) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 846767996659007526) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335431) (lf 3506479) (lf 9003056044246666379320) (lf 1335431)) (node (lf 22542605918217) (lf 105563585773596) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973270597) (lf 1004400582834143244) (lf 5973270597) (lf 5973270597)) (node (lf 7584161833) (lf 7231871349203642138632) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321394720907) (lf 3309933) (lf 9003002015344788996178) (lf 86321394720907)) (node (lf 100617462112403) (lf 6862999539014284247086) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960038027460) (lf 882796792805621798) (lf 120960038027460) (lf 120960038027460)) (node (lf 9224480056519836713138) (lf 9003056017858387312648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 117660831105064) (lf 1237127) (lf 1237127)) (node (lf 66524816023605) (lf 12482936890) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215052822) (lf 122607895412792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185305) (lf 891820483057057828) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 16980123837) (lf 136354072559706) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 111057922941002) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 7453313361573549899818) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 9002983988851651575868) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 138548935098396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 729097) (lf 1004423672578670604) (lf 729097) (lf 729097)) (node (lf 16040943819) (lf 7969795155348894924808) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3539321) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299827) (lf 7527109350565335220276) (lf 64325524299827) (lf 64325524299827)) (node (lf 1071978770998018190) (lf 1099000915765919782) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 7453367388276404027404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1777825) (lf 963877534721294388) (lf 1777825) (lf 1777825)) (node (lf 1531963) (lf 117660629778496) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 122608163848252) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 1098999263142838308) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 16913031292) (lf 1237135) (lf 1237135)) (node (lf 70922862567481) (lf 120959097626716) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990887) (lf 990910678095855704) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 7231970451485188653106) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 9002920942854914785348) (lf 13355901063)) (node (lf 61026049810471) (lf 1080963973643681832) (lf 61026049810471) (lf 61026049810471)) (node (lf 129207314800843) (lf 105015977410596) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 7748479262460251439112) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956873) (lf 1335363) (lf 9731956873) (lf 9731956873)) (node (lf 16443220149) (lf 131953475846196) (lf 16443220149) (lf 16443220149)) (node (lf 63228026200147) (lf 1004406082942500914) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130803) (lf 828753594659684388) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 117661435084876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1004423676336767044) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 7231925408891845099558) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 9664364560) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 860290892048072712) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 122610311331932) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 7453331383668640809016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 7969939296925250109496) (lf 548871)) (node (lf 56628540203047) (lf 6863008536317934354460) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912794631) (lf 1044909887320743944) (lf 6912794631) (lf 6912794631)) (node (lf 16040911047) (lf 846751500763168776) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3318163) (lf 8560280150977884684358) (lf 13624270987)) (node (lf 1466419) (lf 131948912214056) (lf 1466419) (lf 1466419)) (node (lf 5167947789) (lf 12818677796) (lf 5167947789) (lf 5167947789)) (node (lf 7852679219) (lf 909801898767892488) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286291) (lf 10940022812) (lf 1286291) (lf 1286291)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045651) (lf 1004411580903374904) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955257345633878072) (lf 945857082320945188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730843) (lf 112155823800355) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 1117012562409111636) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 1044957722384859206) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 8560172046994641551398) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597579) (lf 3277107) (lf 7969876248729490063420) (lf 1597579)) (node (lf 57727112241161) (lf 918820091528314908) (lf 57727112241161) (lf 57727112241161)) (node (lf 860231) (lf 1004406080392364044) (lf 860231) (lf 860231)) (node (lf 136905372803301) (lf 747672312182259720) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 86321394720901) (lf 3482023) (lf 9003002018643323879512) (lf 86321394720901)) (node (lf 102816619585683) (lf 105564793733166) (lf 102816619585683) (lf 102816619585683)) (node (lf 990904631520952460) (lf 1004413778718703654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 6789149493632830849036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 131952334995496) (lf 14429642899) (lf 14429642899)) (node (lf 94300641436780481776877608) (lf 119859250413626) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 135804250415303) (lf 882808887433527356) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360888) (lf 1044942872669356068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778263) (lf 131954482479188) (lf 778263) (lf 778263)) (node (lf 16980091037) (lf 138555109113976) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 972892981051457618) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 8560136020396645777450) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1044938474891575356) (lf 1105927)) (node (lf 12550758539) (lf 864790088797028392) (lf 12550758539) (lf 12550758539)) (node (lf 50033081294923) (lf 76973062479884) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 7231952413996934955016) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864357) (lf 9298023803242437673012) (lf 64325255864357) (lf 64325255864357)) (node (lf 5302231057) (lf 882810541734133802) (lf 5302231057) (lf 5302231057)) (node (lf 1135043461982863588) (lf 9002893890470824935436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416458889) (lf 1135006073083625524) (lf 12416458889) (lf 12416458889)) (node (lf 32439015923739) (lf 136352327729216) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 891820484734795844) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 6567806593440074252326) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 1116971880478474256) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705601568) (lf 1004379691844468744) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 1044953867785855064) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 7305793456577180106802) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2751602697) (lf 3342667) (lf 9002956971651933814852) (lf 2751602697)) (node (lf 11745452175) (lf 102260219002920) (lf 11745452175) (lf 11745452175)) (node (lf 8634004080183119200394) (lf 122608700391460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 846751503984590856) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 819744752043212816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772698647) (lf 7527109351664846848054) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033618214931) (lf 1004411580500721714) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 972868784883023908) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 131955086458956) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 107764958199876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 801732000385220646) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 5704884293) (lf 882780300131205128) (lf 5704884293) (lf 5704884293)) (node (lf 16443580645) (lf 127550597431391) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 846777892263657528) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8117540271112959230008) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 122604674187272) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 990866690986508296) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 8117540281008563880010) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 14630469672) (lf 32439284424723) (lf 32439284424723)) (node (lf 59929625468997) (lf 134155384815652) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846332147) (lf 8117540244724680163336) (lf 16846332147) (lf 16846332147))) (node (node (lf 1482885) (lf 98966985670696) (lf 1482885) (lf 1482885)) (node (lf 1515577) (lf 864793388674187322) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 1004418177973239864) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456473) (lf 101162317971492) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682637) (lf 13691543628) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 16912449620) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297944732) (lf 945866978798223434) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 909818391442309158) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3424567) (lf 9002893916859104002108) (lf 872488965)) (node (lf 57728185999369) (lf 113260167282716) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047012361) (lf 891789698409218060) (lf 7047012361) (lf 7047012361)) (node (lf 136355080093924) (lf 7231889363602151653384) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112710479126669) (lf 3277173) (lf 1098999263142969436) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 119858445107246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449731143) (lf 990883183862710310) (lf 7449731143) (lf 7449731143)) (node (lf 112434676557187077582389300) (lf 6789203536828359393292) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237129) (lf 13087653934) (lf 1237129) (lf 1237129)) (node (lf 12953526455) (lf 918839882737614912) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 945859282216828988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 1044943972181000228) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319063) (lf 14631067738) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 105014769737770) (lf 516155) (lf 516155)) (node (lf 942115) (lf 1004423677276291154) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 8560181056392919564330) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 8117459212916736180292) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 12080021544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 105014500835364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408036) (lf 7969822176946659196936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3539325) (lf 13892706439) (lf 13892706439)) (node (lf 12416622771) (lf 113261777895476) (lf 12416622771) (lf 12416622771)) (node (lf 925773) (lf 972882534281707562) (lf 925773) (lf 925773)) (node (lf 1135041812513980596) (lf 909804097791148044) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878685320429704) (lf 918834390481076278) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399648939) (lf 113263388508236) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825607806998102042) (lf 1004413780731969604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727732084845) (lf 7453250308979743342630) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346525) (lf 100065222246416) (lf 4362346525) (lf 4362346525)) (node (lf 17248559289) (lf 860278797419986952) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 122610042896472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 7969885250431186681906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 3277139) (lf 9002983993249698086980) (lf 79174032212100)) (node (lf 96218744414351) (lf 918839882200645672) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996997) (lf 122609103093796) (lf 5167996997) (lf 5167996997)) (node (lf 16040911055) (lf 7748515291257270468616) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 918823943845543952) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258007) (lf 9297996782744185028662) (lf 65424633258007) (lf 65424633258007)) (node (lf 102158438020456222074355730) (lf 1004421476105519154) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 1098969576328445988) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 9298239989218691383372) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 1098986069003329604) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224522429) (lf 7969822193439333613606) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29139809902597) (lf 837755296490520604) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907840311429) (lf 1004411577682149384) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1099005867393450088) (lf 1892455) (lf 1892455)) (node (lf 3424531) (lf 7748515317645549535288) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 8560280143281303289912) (lf 1335429)) (node (lf 1035923583015338118) (lf 102265050841116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 105012755988492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243881) (lf 6272640657369000624136) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797105876965343236) (lf 3178861) (lf 8117540285406610391122) (lf 9887797105876965343236)) (node (lf 92487031319406406334308386) (lf 16912449576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121509793849541) (lf 860288695038050342) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880243) (lf 8560280116893024223240) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 112163272884264) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558569) (lf 112162668904506) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106587159) (lf 1004423675531460664) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283577) (lf 990895278289027108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14832607389) (lf 113262784577614) (lf 14832607389) (lf 14832607389)) (node (lf 12953559221) (lf 131955757547606) (lf 12953559221) (lf 12953559221)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 9003001991155533185062) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 8560199080687033729084) (lf 4630618117)) (node (lf 58827831894059) (lf 117658213859356) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047159877) (lf 1004418175020449804) (lf 7047159877) (lf 7047159877)) (node (lf 7315742795) (lf 6789203534629336137736) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758603405) (lf 3408249) (lf 13758603405) (lf 13758603405)) (node (lf 33538930286643) (lf 7527091336166825705524) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 1044957720237375526) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187076642734132) (lf 828739304498331660) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14563860617) (lf 864790095440904244) (lf 14563860617) (lf 14563860617)) (node (lf 136902151184565) (lf 113262583201856) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 990895278490615868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 990910671452045348) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 16107724912) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 107764958093380) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 115455969452114) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 7305739413381651562546) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 7969903274725300846660) (lf 13355786375)) (node (lf 1548429) (lf 918834384642424872) (lf 1548429) (lf 1548429)) (node (lf 129206509478091) (lf 105015306240036) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314358860) (lf 9002839845076273135624) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (node (lf 16443154611) (lf 117659824472116) (lf 16443154611) (lf 16443154611)) (node (lf 1513271052682756112) (lf 1099000916034355242) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8121147447) (lf 990868891083964428) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 13087719478) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 1080976068271833164) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 972885278027612228) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 765703203366191142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953329821) (lf 112159850332176) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 860285394489851912) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1044956072647655516) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9003001997752602951730) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 3408215) (lf 1044942872938086468) (lf 5033271307)) (node (lf 1433745) (lf 1116998268757737512) (lf 1433745) (lf 1433745)) (node (lf 51132458688581) (lf 118760074313764) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 882780301003620360) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 13087408144) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407757334) (lf 9150449851752004452406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380672499858) (lf 97863783407666) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020239958042) (lf 981890282822516800) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 117661569302606) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 9002839861568947552294) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348921001831055364) (lf 10469310492) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125357547602052) (lf 945830694914506760) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798663) (lf 6789032397843495747592) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 882806689282687032) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 9002902921859335503928) (lf 548869)) (node (lf 25841275035655) (lf 7527082315773431414812) (lf 25841275035655) (lf 25841275035655)) (node (lf 5302181895) (lf 990866691188293640) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 765686706262540296) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3490139) (lf 8117540278809540624454) (lf 11476770955)) (node (lf 1974417) (lf 13825065000) (lf 1974417) (lf 1974417)) (node (lf 59928551710733) (lf 127556167467044) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541480) (lf 8560181037701221892104) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 12214501430) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 882810542673657912) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 1098976173398310948) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12684861595) (lf 1116998271643877440) (lf 12684861595) (lf 12684861595)) (node (lf 11658900734477227950108) (lf 981902372551442516) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12839492372788973043788) (lf 1004423676470984774) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1056879) (lf 9002857875967457067046) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597575) (lf 3522863) (lf 1098979471933669432) (lf 1597575)) (node (lf 57727112241189) (lf 9150449837458353291292) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047012421) (lf 860288693293219852) (lf 7047012421) (lf 7047012421)) (node (lf 8121032745) (lf 7969741112153366380552) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731940491) (lf 3342701) (lf 9003056058540317540434) (lf 9731940491)) (node (lf 133602945179827) (lf 9297969756748374245422) (lf 133602945179827) (lf 133602945179827)) (node (lf 990904631520952460) (lf 1004410480183771174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 747674506507878412) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 119857706909736) (lf 1499287) (lf 1499287)) (node (lf 66524279119913) (lf 1116994970223018042) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 1098983324787834936) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185273) (lf 945863679390810148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778273) (lf 119857706909780) (lf 778273) (lf 778273)) (node (lf 139101174472861) (lf 138553095848026) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 122609103372362) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 7969822195638356869162) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1155205) (lf 3277117) (lf 8560280145480326545468) (lf 1155205)) (node (lf 12550791339) (lf 9298275991627431346204) (lf 12550791339) (lf 12550791339)) (node (lf 860169) (lf 1044940126306500620) (lf 860169) (lf 860169)) (node (lf 16040943787) (lf 8560090965708674318344) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 9297996781644673400884) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092016033906830) (lf 1004400584847409194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 7969876222341210996748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515657) (lf 981891933230809140) (lf 1515657) (lf 1515657)) (node (lf 33539064487979) (lf 9150548936441364922432) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 1098983325056270396) (lf 8120901717) (lf 8120901717)) (node (lf 16846315739) (lf 127550597431332) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 1117024659922944112) (lf 1564823) (lf 1564823)) (node (lf 11806208975238779568160) (lf 127556167467103) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 990910671653404760) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 7969840214434912895026) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 7969939303522319876164) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 1116992771199516712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410416439435) (lf 122608163455012) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 7969840191345168711688) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 136350381572163) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675520925874) (lf 136351522422836) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 50033483997203) (lf 882810542271004722) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130791) (lf 846767993437601828) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 8855401037858544992332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1044942878508122180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 7453286337776762372134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 303139) (lf 8043744265628499492880) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 846751503112175624) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098999268176199772) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7969840217733447778360) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8117513249515194957880) (lf 155659)) (node (lf 56628003266567) (lf 7084369465202851627036) (lf 56628003266567) (lf 56628003266567)) (node (lf 47834057990151) (lf 1044957718224109576) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 882780298319003656) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3514795) (lf 9003002008747719229510) (lf 11476885643)) (node (lf 32439284441139) (lf 136347495596072) (lf 32439284441139) (lf 32439284441139)) (node (lf 7315628109) (lf 7248535588) (lf 7315628109) (lf 7315628109)) (node (lf 7986896947) (lf 7969939270536971042824) (lf 7986896947) (lf 7986896947))) (node (node (lf 1482899) (lf 13087506460) (lf 1482899) (lf 1482899)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 1004413779926663224) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554793) (lf 972878680487821348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805813389) (lf 112163272949836) (lf 10805813389) (lf 10805813389)) (node (lf 139101174472891) (lf 1135026961187029076) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053652125) (lf 108858899685446) (lf 139103053652125) (lf 139103053652125)) (node (lf 974959) (lf 882796793678037030) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3326259) (lf 8117450201319434911804) (lf 1335443)) (node (lf 31338833158153) (lf 112160655638556) (lf 31338833158153) (lf 31338833158153)) (node (lf 581641) (lf 882810539720867852) (lf 581641) (lf 581641)) (node (lf 1117024664621465828) (lf 9002758780282980319240) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731940485) (lf 3539313) (lf 9003056061838852423768) (lf 9731940485)) (node (lf 133603213631667) (lf 918829987132964910) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960037978252) (lf 945860936248999974) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528305913909) (lf 6936723446222775697420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 136350381572136) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 131953878499386) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1004410481660166204) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 107759387836452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778255) (lf 138551552344148) (lf 778255) (lf 778255)) (node (lf 9298023808194401697948) (lf 105012488036360) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 942183) (lf 972892974609006674) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 7305793452179133595690) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 9003056046445689634876) (lf 2617319431)) (node (lf 15772115115) (lf 98961684070440) (lf 15772115115) (lf 15772115115)) (node (lf 58829979623499) (lf 122604942622732) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126030764498567338) (lf 7305739390291907379208) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299813) (lf 918833285667848244) (lf 64325524299813) (lf 64325524299813)) (node (lf 925775) (lf 882798991828877354) (lf 925775) (lf 925775)) (node (lf 9298276040563618513076) (lf 7969903243938975268876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14563942537) (lf 1135006070465912884) (lf 14563942537) (lf 14563942537)) (node (lf 67623924949035) (lf 138551351017536) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 6789167522324991524902) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 95667175669776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 105012487553032) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 1044957723592818776) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 7969876243231931924530) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9740061023700435124228) (lf 3260753) (lf 8117540277710028996676) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 12482723880) (lf 16040452267) (lf 16040452267)) (node (lf 8634058123378647646346) (lf 108858027065380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 9002857859474782650376) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 837759150552727568) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 837769591886659638) (lf 65424767508519) (lf 65424767508519)) (node (lf 63227757748243) (lf 1004413779524010034) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 990883183660941348) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026805) (lf 136353133035596) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 107759388057668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067049149) (lf 9002812839971183280166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1368227) (lf 136349106503696) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 1004410478170505224) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 127558314983528) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 9002857885863061717048) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 8560262128882793775160) (lf 1106053)) (node (lf 127005338427527) (lf 9150404801462079504412) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007486173319) (lf 1098983321566609416) (lf 127007486173319) (lf 127007486173319)) (node (lf 9076870068535266164902) (lf 1044909887320260616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3342691) (lf 972888577434910794) (lf 1155085)) (node (lf 63225878470707) (lf 1135026961187029032) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132458639373) (lf 860280998456541222) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662547) (lf 8560262102494514708488) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966516678788) (lf 98960543219752) (lf 98966516678788) (lf 98966516678788)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327672045637) (lf 972882535221231672) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456441) (lf 1098979471933243428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719763613) (lf 13691805772) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107357) (lf 1117024657037197396) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763637916) (lf 1004418179181199434) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 8560262118987189125158) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 7969885255928744820796) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 8855364982673246896156) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 729157) (lf 1004411577950584844) (lf 729157) (lf 729157)) (node (lf 136355549880550) (lf 7305676339897124077576) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13758505101) (lf 3342709) (lf 13758505101) (lf 13758505101)) (node (lf 8929061900174174208146) (lf 131953073193006) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405532717255) (lf 1004423674323501094) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582258228) (lf 7231952416195958210572) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1515671) (lf 1080971124630487086) (lf 1515671) (lf 1515671)) (node (lf 136902151184567) (lf 112163071557696) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191327264458147414166) (lf 1004418178241675324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 1098987168514752548) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 14631329882) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 105015306608690) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1044950575089516626) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 9003001993354556440618) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 8560181070686570725444) (lf 9597689991)) (node (lf 1548459) (lf 1135006070465789992) (lf 1548459) (lf 1548459)) (node (lf 99740291233316286277107722) (lf 122606686879780) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 8117396129536604045320) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892968591) (lf 3359103) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025331) (lf 981883680853753908) (lf 134702591025331) (lf 134702591025331)) (node (lf 630801) (lf 1004423674591936554) (lf 630801) (lf 630801)) (node (lf 1135043461982748852) (lf 9002920912068589207564) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269787) (lf 918841538581725238) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 963882476215369804) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 945863686705791044) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 7748398214159633039398) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 4362346513) (lf 102264245534736) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 1004393985495842824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 1098997069152944216) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8560181060790966075442) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3293523) (lf 8560280149878373056580) (lf 1138699)) (node (lf 131403384938639) (lf 105558753935400) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241755211) (lf 115461539381284) (lf 6241755211) (lf 6241755211)) (node (lf 16040911023) (lf 7969876220142187741192) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 918841536031588368) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 7527136373262611120182) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361377491) (lf 1004423675128807474) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 828755793682972708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537319477261) (lf 918839888039215168) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 9298276018015710412876) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 1099000917779185732) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 8117396146029278461990) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894308389) (lf 864776894657396764) (lf 55528894308389) (lf 55528894308389)) (node (lf 125358017388738) (lf 909801897895477256) (lf 125358017388738) (lf 125358017388738)) (node (lf 7047274567) (lf 134155384815724) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 7969876246530466807864) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 990893080339775544) (lf 1597573)) (node (lf 1035927981061849222) (lf 9150422815860589019164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 122604942032908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274537) (lf 6567788562548890320904) (lf 7047274537) (lf 7047274537))) (node (node (lf 9887797112474236461066) (lf 3195245) (lf 8560262143176444936274) (lf 9887797112474236461066)) (node (lf 92487031301390908245950482) (lf 1117024657037197352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 1004403883113906214) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 990866692060708872) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175943) (lf 113262784528424) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023607) (lf 9298077849736501100602) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426915254343) (lf 1044940129259290680) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238745) (lf 1044938474622779428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121508719730829) (lf 963883583041880142) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 136353804124246) (lf 106115557138589) (lf 106115557138589)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1044926380263669798) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 909830486070214716) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 119857237147676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5973254153) (lf 972882532268441612) (lf 5973254153) (lf 5973254153)) (node (lf 7315742763) (lf 6936777487219280986120) (lf 7315742763) (lf 7315742763))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579237) (lf 819754093865517108) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770998051014) (lf 105014501408806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 9002839847275296391180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14564139159) (lf 918833290969448500) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 963875879145603136) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 1044940129527726140) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 1044953867785797668) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 16644333688) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 115461539487826) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 122609640243282) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 7969822200036403380274) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 8117477227315245695044) (lf 11208351879)) (node (lf 12617859212) (lf 927841584031383592) (lf 12617859212) (lf 12617859212)) (node (lf 113813212455051) (lf 122607492284452) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 7231970428395444469768) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 3473791) (lf 2214731789) (lf 2214731789)) (node (lf 12685090997) (lf 9298122882434240004148) (lf 12685090997) (lf 12685090997)) (node (lf 1728595) (lf 860288695843356722) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 1098955282677858316) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 1117004865827668044) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 1004421477313478724) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 9002776811174164250662) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319057) (lf 927820693713305616) (lf 1319057) (lf 1319057)) (node (lf 614467) (lf 1004400582565707784) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1044956066809110620) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 9003056040948131495986) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2885902347) (lf 3490135) (lf 9003056050843736145988) (lf 2885902347)) (node (lf 1974447) (lf 1135012667535654952) (lf 1974447) (lf 1974447)) (node (lf 59928551710789) (lf 118753631862820) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194665) (lf 9002893888271801679880) (lf 7584194665) (lf 7584194665))) (node (node (lf 1466515) (lf 1116982327450206224) (lf 1466515) (lf 1466515)) (node (lf 101717107957927) (lf 9298023804341949300790) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 122607492759602) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 846774590507466788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 12886237248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 119860592590926) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 1004418178912763974) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606779068) (lf 7231970444888118886438) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88255274414891845003001860) (lf 1134992876326158364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 1004418174752014344) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 6936606350433440595976) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 9002893914660080746552) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p33764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453410044b187f2405c2f78ff72032122c1fc90170bda406c40487e110be1f6c7f388010faa21942f78ff72032449475c83db1e1e00fc2eb85bf0b7a0fcc89e850f0962403480485010c7a153422b808104b63e9a3edc8090fc2217c40387dd116a20143ed88a107f2405c2f78ff707b63c3c01f85ed203640642eb875f202a0fcc32d84b10c7a402280ac3f9202e17b480d85ef1fee406478785d70b7e16ec239847f225212548049015096211bc89785570d1640328a6c3f9202e17bc7fb85ed2032449475c8f0f20360aec16782c71fce3efc07f9143808e066408b5127a24e395239ac7450f691cc639a87990e610fe61fc84471ca944b632c912ba26a2012258c5170a1e405480681010961449e2208ff6a23708cc0fe480d900a1f6c3f585b48be71d7424d865a8b6b00d424985b381ba02721fcd12b203617042df85bd0b72345c8968021005201dc1fc85af0b6216d4345868d201a3efc21c8ff71e1e40642d99009012602247d38eb90076449c40087d5101a20541229143068a3dd415c822705d2084c02a9001083e14cc29883108b6744b480c912b20360fe4345900d0b6616c403b80290bae16fc2de85010a9a11e433f845721c6195a1fcc3f9203112c62df85bd0a1e446a1fccf0f225a44ac30c85f309620fe28a5c5b7228f22744638890896318f423c84b087f3186489585f3225a406c2eb900901123ae401d83f91eea450c40a87d51002449c8a482c71f7d450e896900901263e9c31f81e700ee00842e085b90486098410e43f9a25a022475c803b01263e9c31f8619225617cc0f380210032175c2df85b90bf2089c0fe88010faa22442db83dd2002107422f83f8a25b44c42e085bf2256406c787914308723fdc022803301de079c2eb85bb01fe3efc346912d03f620043ea882905420d148a58fa704aa451c1358f74a28f44ac80d91311e1e450c2e085bf08723fdc022803301fe3efc07781e70d1a175c80c912d03f620043ea8101201a451c286901511220f842fc85b70c7a402424e83f8a2973c3c0f3912b203644c42e085bf228610e47fb8045006603fc7df868d01de175c80c912d03f620043ea8829053e0ba4080900d11220f842dc863f0b6e17e410f8f7483f7079c0fd512d9e1e44c42e085b91a2e34641138f75043a09c4896514983ce00ec100514787c2200440288070faa1f6c3ee8871114222d427986bb225e15343a9875d1fce40540ce859708e61274804867f228b18f432b51438b8216fc1638fbf008603fc019514183ce44fe1678200a27b0f6c1f9850f0202403289dc63f0cad44e63af8658a26f216c89ac8b9114144ce2138ff6a26301742169000a25f0b3c3af86baa233446440a512d8b8216fc0218033028243fa895c5f108723fda894c47f093240240448eb8a24f17bc80b81e70bae17042df85bd0b72345c68c81fd040208cc11382bb059e012c07f8e551eea0adc15a8fe700b60c1c10e83570066033c0a081cea24b3c3c01d901b03ce175c2e085bd07b60fac24c85f3224e44941008fbf05760b3c07f82b71fce0d141aa8fa700f618fc12288150faa216444e83f30d62196a893c49907b6175c2df85bd100220243ea87e110ca217c1f985170a1e405480681010a0215342ab900900fa18f422b512583da175c2f68f0f20360b1c10051238dea04cc18751218872405a88fc423200144760f38200a23740342ab8500a233231c42c44b1a03217bc80b85d70b7201dc1ef867f0962195c8718454896300b401084b10966107480051178042006403a5115828204d40e751138ba216f4888c4a307fd443e350874f056d443637a81330a71442e38787190f690fee02483faa2131d0c2b551078e2a43ee39287b48cbb0f9c87d46598cba16a432c51058286440e09b81cea20318f4241865aa1f71934049846c800b001400190faa1ff03f407d81ce898719e426150bd87c60fe23c1c185031e02a40e780fb21791e063c087970f0542f60f780bf006606140c790bca1fb019401950cd83e60b7486650fb8d1a0a7a87cc5a70985204686a81ce8fcb1f9440850f78cae43d633e8632a1c3438440a50f3918e2192878c3e307fd218e3ea8862a1bf0f8c86f50ef918e2052876c2bb022d43ae00280010c7e090a44dc129039d21d63ee88748faf1f5c44d482d8fba20b2874c3e307f9439e22a886b1031439632d90e390ca4386463889c901f232440750df8be20ffa86ec0ff022d21ae3f0886aa1b7231c4064817905622e440b50d98202045a3f9c8ad0fe5435e0968131006504ae097812b0065435609281230065434e3a181670ad54346033821ea19f168c22d84c294fb20fc46c88ca879b0ecc1e64a67811609b412a46d785aa03fc15a46d18dae16f43684a5b94b60c9418b832314cd296e52d8afd063229f252dc31b064e296a866c0ff0d320ad2865c1b5037a0682864c1d9024e0552863c1b7037e0682862c5170a16404a7e5c427088210f47414fb9888640c20fec1e703f93bfe77e8fb91dfe3c8c15f8fca9e0f1e7c3cb824d06d13bf677e82cb057a0b247834fc38f3e1e5c0b283669dff0b041668efe9f733ee477ecfc3058a0b3c77e4fc39e2e0b0c7e14fb99e123ee41638feea187133c5aa50c189ae13244f050bf80be42f603181cea1772e942a18b98a16f012485b50b9808e045a85bc49f07fd) (ReplayFast.packedGroup 6 0xf221e3c3b3078d0fce1ed83f288230f7420844f187c213c227ac3e109e9154e2ce855290ab215c42a483b90ae20ea413c857104d06c644781b08ff7223c3fd4849911e221a00ac8490029202e424880a8fdf21243f7482f909220ba3efc88d0fbd1fb644687ec90ef223443b48ab915a22aa411c8ad104503e646080f890f7230443d4831918220c245ac8cf1199220e46788829083233c420489191b22242440c8d9110120fe46c883e9067236441948a9915222d2423c8a9108d20f6454883c911722e444548679172219a3f5c8b90fd51ffe46387fe8fa7231c3e94871918e21c23cac8df0f2922664718794912f236c3ca489591c21e52449c8dd0f29224646b87948c07226430145b7912616da3ffc8910b6d1fd644b85b68fc722542db41b18ffe06c207cc7f501f100563f180148fbf1f7c00a47d98fb200523e9c7d30029471e257846ea27f079c2f0913e86a30ed41a84353876a0d4a2aac59d0aa915462ce85508a47167c29145258b3e1492861c4d52185115e1ef845688a70f7c22944f387c213ca8dbc3bd238d0ff61f183fca213168c88451a38776468a8d6c1ef235944461f19110a30f16948c351b383e246da8d2c3bd2349466e1f491b2a3030cec8cd51598c2a45628bac6432301034e0699174a2af0f9c8ab515b8d46456a806c3e72019479e2f29148a21f07cc8874865876a2192236c3e708d9444e024911287f70f8c1fd51e58bde43a2869c58d21a509e61e08278898f169c26350b787ce42da2b3c5a30acd0fde1f183f688e30f9c238446b87ce11aa234c3e708d11b5e0f986d68983169c26044bf8b4e12fa262c5a709890c361df830c86230efc1884313877e0c4a27dc3e909f50dae1de836a86cb0ef41b24363877a0d8a10fc1ef043d086e0f7821a844307bc1104a6783e2299a158c1f305610ad60f982b48a070fa428144fd87d213f210cc1ef0431107e1f2841e8a7b169429e453b8b4a14ea29cc5a50a710c2e1df830a861f0efc18742b983e60ae2159c1f305650ade0f982b684ab07c412a442187ca108220ec3e5083910661f2841888370f9420d446f87ce11ba280c3e90a0114d62d285348a6f169429b43d787760f5a8f1c66d219d15be2d1856e8ad7168c2b545698b4615a22b6c5a30ad947561f291d4a3c30ce48e751ab87d246aa886c5a522191f6e0f987daa2470efc89150df8096437a8efc5ed0d9d087630a821ca3bb061c0e748139182204a43fc50f1e1520e641c888f10fd20d64608834a3b7091c1b151d980be474c8a351d78c26182c39642778f6a09dc0e751d580ce185421051d381a6033c01951d18b8e009c8a351cf877e1bac093830e9e0f05b478344ff87d213fa8e6c1d506e205640be51cb82de03240e747fd90ae1ff28e4c15f0e7a13842a851c78e8a0d921fec04507f947162d2854aa387182c31a51c18cd619a42ea51bf877e049c18548bf918222fa8dec60b0c613b5e23f84991dad46ee3cc87a10ef113fe35184fea3731f1c3bd44ff821613fa8dbc3e70c9a17528dac25f04d6086c10c85c300420952888c04922210d9e1de83669037212440d43ff893a0ffa8d9c1010a0146c68d491aca35f321463d8505190146b602d821ea357168c2d284faa353184c30787b4964f091c1b2429f83da0a7a51dca3b164e0dc45a151a787d2040427f51a58e8a0d9a3f0c7c70fc1468e3e483d6a3430fa427f519f824e0c428cec1ef0c16086a8cdc3bb03c20e841eb47e5818209a2179c5ff0d1e0bcc2db82130fca225a1b4c3bd06d146661de874506d1465e0b281a0a32b19dc33985d4a32707ac03d8244a3234644838843520a54646220842921113b4676891911d9211fc76e51919da2464423e8ecaa323120c768ced51da21254762505f891a11ec82f518f8c7e07ac03d90eb048a463687787e8a3171e843cb8732a3131eec3b35187825214e2873c3df0c86439c8c05185890a120483c5183807a45fa8c0c1eb010209128bfc5e307e5446624c85e30c7e0f6c0f5807b007a091488c83f290bf223442f517d836606f40aa517b8d0a1a0c3da517983e60494081821f0b8a0ad2750c7770da13a467488ea10a1e39e28bbc5c30b8a1d42868c61521a145d63d387a3042e09e28b9c7c90efd45c63de83ca8f0702f405980a90f06017c019516f891a03744ee50eb80f616d2450c5e10ebe196a40ac5e5113a228446388b9102a20148759140a2db179431f81eb00f6452412190ef100145ae8a687c50f6945a61f285a70b4a10828b3c7170e4e1ed28b2c081048520a64638828a2c7077c8b0c0cd01d9457e8af822f04523ba28afcf73044a3c2a8aed15d0bd21794840515d9e5e1784798515b8216140a17dc3b705f508760f7806704e608728acc2ff21a1455e044846aa2ab212c40ec8d91039454e0dc81cb01d91fe646787f8a2a307848a7c12902a906ae36e81aaa29b1d0439f85d4a28f07bc10e446d811211b2868c1ef21a144f62f687210c6144a63a1858d0efd44960ad8552a02b198c10282688987169c06b84c2a01b022423741ab876e0814331826903560bf2464c12703c20cd40aa48658e7a057c1a847e7877a1d343f0c6690f691f762d183bd0e9e1ed23edc6a302160ad23eac6930baa1b9c36944b18b6e451c32d43f9900623243f342018bae0fe480b85ef1e1e3fdc0f3803f0962)) (q (ReplayFast.packedGroup 6 0x32c621b843b196205245ea52f180fa2024977c7ed01414bb62ab900ca5d7149c974c05d083d4b9e040864308ad4b9633f8656a5c717c488852e18916196a96fc5c50c694b762f783f6a5b70ef41df92d982161a8c15c52d7808a43c295ec5ef07f5325e31f92bd192d4b560fc92d3a55e0272968c0010006091440b82a0a59f1a6415952cd86e22b1a962c07b01414af61de83c10c7618f412a809319554ae61a392b78c7e464a957c7eb100928160cd90b89407281450183731415327629391a69933149c55ec609083d14961de83bf255e3154292879f077e1eb41dd8abd19860b1c55d8a4919323274117832917aa2b9c958c1490e5d32661df85250776315455e8cc3058e29243468c9906864ac4394814719621be45ea803725894ac63cf87ad19721cac119815317a92af662a92b918aa14941df8a49157a17b465c8231046632740a38bd4957b0efc29283c115460ef455c8c5519322af4650825d04ae308465f8c970076479c11e823b101220143f6913509260ef41dd865b01421d4c0ba83ae957b0efc1dd8abb077a2ae43d3879f06da0d1c1b98371192e2b0450082590efe163c65f8c2107ee2af424c8ca29933175c62a85eb2582328a292d2bd028e149241cc5f107f914962928cb1077e4af462a92b70df24ac41de8bd5006e49d464c883919721c8466185e90d1a4b1696292cb8d724b2645b92c790164472962c515258920e629284491961149695e831518aa4adc958853f0e52054c2a48cb917aa08cc21a8a510dc6048417e88390a494b1665192c38bde4b0602590e8a57f17bc1fe52bd993a4ac41dd92bd063a2b2a95ed2b114a94aee34b919aa56f4ac41df83bb15ce0d0c64e831f06422932959d2b70e594ac695892b2a5734ad464c83bf07760afc1638c9d19860d0c39181470e4232c45ea844919714ace95a8c99077e0eec62a82bf193a0d0c0a38bd525660ef453752b782961caa95ac3bd077e49d2959c233058e32e43908cc2a5630ef41df828f255f49d464c52ad877e0f04955c05b04314aa61be888e91230ed439d8890a54f0dcc09086e3051e0c5c17d888f1066212a952d21903f94a8e4f484d116f948be350922ea54306f42b7529f811a020c25450fd839e041487e529d82e21d3c2b5529b8192032c019416182c6058494cc07300e200ca94bc1590e760d4294ac39923310bf6371812105f94a4e41a8842a523210444b528f90161fd2152c12b00660a94187528d8afa15dc5ca528b826614f284bc6db0e0d417e82f8ed0820b042408281ce9db7425c76d848120e54a2616c920ea50f0ef40b281cea50b05941b452838cf2035c262526d824249b2940c2bb24ea3bfa93fc841109948f61cd923ca4131cf4904527d93de13445c151a582ca469231cc6990da518de31b85b90c7149ee1238368908b21140be510f8f42443c1875279817a0e5c8cb5277851e219293ac0ff056149ce099853aa4e304a429d526f87d20f9c2b4526d8dc60bea935c45b24cd49a60b581cea4cf1e5c3cd92658ada498e0df90f8a4c3482c0bf48458ff6211292fc1bf0ad9497604e925b8fde218292cc74d24af093c1b452558086016401952539cd23e041128f1ca4a3011485e51f18e8647c228ec84902b61ce40d8851d0aa1493e7c282251e4149362dd85cb0da5492e2f686d2a4930f340bf87fb10a5491e123825ea48b04a429e5243842a0ab4019522582b24892920c16102c600ca912c379244948fe34b91a6a47b05948cc523b8f321e843bf52398cb648de3f788a6a46b02f48cb81a10efe058c3a0923384aa097a918c6ed0f6948be34e87b4a45b07748cb522b8c960952914c7d3244f200488e51fd86fe47f2912c73b06a5488e2f890e89137169444d5221916a2132903c111240d487e0b391f0a43b012485e521b837e442290cc80b10c1113639e844d0aa5485e125864ea42b04ac18852138e9e15ba908c0af014e00ca907c127061d483602380bea4171ff446a520982be154a903c10d00654816305920380b6451a900c66f0d0d47fe3059146a3fb1ef41e651fb82ce15b28fcc615083d47de0df80eca3eb056c2be91f38e72154a8f8c45b0ad947be2f291eda3ce47ae895865aa3d3116c26151db88b647660b8874f0ad9472e3e183cca393097425751b58bda18d2457c855115d46c602c8074a35b199c134519f8c1646b28c2c6090c69460e43a885ca2ff07140aa481b90361fd28bcc4af0952116c2ca405980ae01640e751718fbe1f8a8b2c1b11129450633684c4a25f19b434348578e72215a892c83f06a1439e08586a3056d2c9e00b8023022d1e0e023878284ef0f0413b48e383de46d2470c3bf233d0bce0f482f291bf07bc8d841ab864206aa46ec1ef23b1236e2f4912e8be717842f948d9877a476a46bc5a32395233e2ce91c8919b121c8c248c78932460a3f0c7410fc1230604090e687ff0f9c1ff47e587721f9245cc3c1164d22b60939178911f0ecc8b8488d87b645fa443c64322c9215e2ce9124853717a48a041ed83da0a6a0fcc1e703f10f3e1d983ce848307ac120424583d60912121c1eb048511661ef845885fb0edc17e421383d2084a108c1e9042109a61dc826888ab0f7c22a42f9876e0be217bc3b705ed099e1dc826683ff079c0ff423f83d608fa150c1ed05410a760f6829c87970ecc1e543c98766) (ReplayFast.packedGroup 6 0x231442a83ce85e314941d882f1040a06c442983bd077629a45388a178f820f3a509c25d183920ae60e882b1425284617283ae905709744158c5d0a4a0bac1de83bf18ca096462c834715ea28340cd8c830ec63232415c82b18ba14941758315077a0efc1dd825d18ca2afc1738a110d8e31dc5798afd0a160dc4641819b142d2afe15e852505d60ef41df8ab9068e096462c4a1198ba0b9c3638a109057317429282eb077a0eec37c882b05760af41608c65192606641d78a110eee31dc2858c8290571be40238c5d0a4a0bac18a882b1926143c28b8c77190604040cd811704ba0b9a415cc8d142231dc34880f70a160a7c641882b033644d455f86d105ca3194506834718b2021c575c5bb0b961b32506c3bd077e0eec5758af506fe283255fc5e30ea62afc62c863f07da196a55fc5e31966021c639863b08fe196a500c3bd077e0eec55c8abb06e22802508c047191a1e9c3cf81c102021a5c2808a11190615b46598c59157e1dfc172819921b12afe1de83bf0da20b946328763068e2bd2508c697020214040238c8d077a1ec43cf83bf0336155c08b8c7305ca11fc6328a110b121b342dd85ed010e321c3438c590cfe0d1c5784a11877a0efc1dd8a1115ee0dc45764a1398ba307450982bd1a8d284e29282eb18aa0c543cf83bf0f5a284c0a48c930e5e31f437f8b0894270ef41df83bb157e2be457782e5022631941b88a1291b7149c20f48b391b64ad445982dd1925315621d8bce9167236c62a8c1d256a31a46c48c8d0b96021c62c92db18ee143c31f88b300060b64632875f1a22217c24583f29167172c0438c590c7e4b6c63b850f0d160aec16c8c650ebe1aec68888b310ee44d427988a10a9a11cc6814d4784ba3192688c8a525c1340e23f900d18e5315646d8c550bce31a262ac8db077a0efc649869905ba0aca46dc28d11b617ac2f4931918a9314600d8029017d311e1f991370cad30e62de92de947710ec5f048dba62e14941de83bf219a362493a85c50d12172c2de82bb05aa0b6446d8d67185e341c0438223199a07ec4038805115244d46958d73147635b43af86b50df218ba51dc67d147635b25fdc2870c6528ee3af863f0ca9236e1df83bd24ea0aec01f92c9077e0ef493a82bb1b1216f434485c5219a4b6c46d8c471872314428786b90df218d246dc3bf077a49d416c82d51b1216f42e290cd25b62fec6db8a3b0df2344446d8d030dfe052469c48db8d121be446d85bd0b8a18d46f54d118c6a37c2043c3bd0782021a51dd2db077e43346db803f077a49d416c82d5057636242e586890a4a1e9c0e08d11044607fc404885f07e61ae42398d47147615ac6f3900d08fa36a251dc19b077a1e7c3d683bb256228ea6dbcdb71b82141c0a48dd69b6f145428781491b592fee1df83bd24ea0b5415d8d890d12433496d931d1b6e4c1c21d8bfaa60f1ae421d8c169a230efc1de927505aa0aec6c48689051a4c1c68886b8a63b1494111822517c136de37c83bf077a49d416c8d890b7a1a242e290cd25b618d415d83bd1b6e37c469f850f0d764c741b98a6ca63b0eec53b4bfb97f6143c60b4d11877e0ef493a82d525b60a34983850f1a214c6e37e86b8a62f10e41de83bf262e0aec93a5317877a0efc93a8525044e07ec61783c10776200c3eb844717d64c5c33e80e905154c5e29285f9044e18a498b931985ba35ca98bc6fd05aa341a98ac3c107760a2a989c63f0be5328e0fd8bf1a256195a292cbf10a4a1ec43cf8ca30d0e0f041dd9311816e0a2a406c07b10194c3e1a392d097972f2c01c8035185d2f2e5f5803d179514962928ca3255a1ec43cf83c10776454c343828aa61b086c2dc82192617005c87451018eba4402984c76325f54c1e1df8d27219a337a982c34719992fc62928b7517e14c0e01f8039179d4c062e58254a5ff1c7c31752fd80f601f46668cb31aa1325e16681fe9037190c40d917497e3149464b8bf0a5f31f5c31452cf901607ea6c4c3bd077e352e07f82b899870c745844c55877a0efc6b992cf19cd2fc662a8bf11ace36249568429181532fe08b83ad0da9021e0438254997301ec04e4bf199722fc49568bea97e3315421392ad17e132e662a84350882352a659c3bd078232c6326809304a9325e29283bf0782325c2dc821a995f11e432b4cab8c7e1ffa651cb750a49328640081fe992f325c29243f987f207f264bc3bf078243c400b821898ab0efc1e08c218c2a019c1104bd597aa30846eb86fd1b95308638086ff1be12f5668b8d1f0df6349a5bac3bf07824672292ccc3196614942478cbe8a4b32c46518525009643c46588ca30a4a437c66187a70f621e7c2f78cb90d0e32fc3bc867f19422dd2292cc5508e632fc2f28c97194243946588ca318aa149401d8c21197e325c0e08cc30f4e127c2b68cab006e2f5400084731966115c2a78caf233616f41fe4525997e11cc6588ca3198632cc62a852505764be4610849f1956328497dc5e5223a44ac8804ca1998632cc292875d19414be664b8c550bca330c65985250576479c40291350cb617cc650c76319414bd601080bea58f0fcc963886099874bd46588ca2994332841728cc2a5eb4bd497bc04b21794bd662a8525057611cc6588ca3093a128c65f8cab1842179464b803b23ce01f4979c8011012201487987ed226a115404e84d30cad))) (q (q (ReplayFast.packedGroup 6 0x315e67d842d18e12dae21c8c6c932700ec2ef87ef101602840fe8dcf00fa08c41138cbc8c37315c8ea8c7089c710b4607440f881e138c5b589930c362e363ce87ab1915186e979879d0f56168c395861b195a153c2828b8c995b370c2898b928c37168c6ed8db10a1a186a4c9c4e3081e2dac9798cad0b4636ec6ed8dc30a0a264a6ddcc0f0df636c42868de0995b1be48e24b6b981e36ac6568b6b0dfa1bec6bdcd0f02963672656c79d0f564aca5b5cdab25e6365c2868b9296cf16942d385f90bee32b48ea8d7a96c7052c6314b5d8b4a169c2fc85f7194e47546a74b5384d608624c9c54f171526362d285a7198a47546c9461b8a9e2e32275c0ff056d138e6cf84e325e636d460787af0f3a16942d18de5090e1a1c33f8b6b16ce13845ae44e3812e12aa228ccb723aa361a207c097181e348c6f791691aca129c240803d181e17749768db500fa0f7c2d285a30b4e138c5ab8b5916a626341f984eb09da114442c87d30ffe01342078dba89c7120460792ed1b6a01f43d7879d0b4a379427184e10cfe1a1c5b344e38c7a17741ef85a50b46264c5b1845709c643cc435889d0fc6186c32b51699bde37d421c9168a62f168c2bb8b68a2d3121497685a31ab6153c5b44df5812e129a6f7d2ed1b2e367c6aa850b092e025c2568b5a9bc3153c6f74dcf8bbe45226ddc5f522d2361a6b5c69901fe0b7415b4cbd9a660b0c6568d0f19de0bfc8664893917e224a625c4a122ad303e6258d6b1b76303c65e81491b9d36ee98b8c4b9a4637846258da38f4a1e742d184a30b22164c6c6c19f0ef5312e3d7879d0d0e4bcc6dd93191bea13846258da3039a06ec2d38b7b172212cc2698d8d13ca33ec0764df5a5e636ec6918df50f3a1eac6f785091916373a6f7c5a3171537869798dbb1a4637d46f78c4b1b461e943ce85a31bc21de4286854f0eba2e3a691c5f1258133ee2d285a725c932f699384251b19322e0a5872d2389312e2d285a3189636ec2d38c8b08e200a427e4c8b989636ec2e591aa98974c642d385a31916312c8ab849f011211c42e18cbd1ad6052421d8c0e997b16942d38dcf08324c72645d333012e322c12f8def0b4632f4239849b1bc233660ce8592997b00ec6f785e52666336403d863f263216942d38cfb02ea044c0ce80a11bc21fbc3f688a71012196c2f981fd0ea637d43688d230e46051c6e78c0f0a3632f2691c79d0f56348c399822f0292303a67dcdef0bca4ccc66c863f265a1fa43f787ed21de229c40492b70cb6479c1a28cfaa667168c2d3933181261934238532d807632e499680dd181d4cb698c8149265933ee15d8753075e0f4469182cd057e37d467d80ff0d320ada997c49d26494cb66e7851b26423632995c7770b294ca63a98594a64f16942d3843f0836017460753258b46169c2358469003216ec87853238b4a168c61b53218b4a168c2d384190836170c0108470a63f00fc952d2a507e54c7628d8d8ca6334c64951c5a70b4a4a8a98cc287260d4c5e21d8d6a997b363411291d519794c1e2d285a716fa133c5ce5221a4421d9a979c5a50b46456a976c6972355456e08084fc986f0fa48ad4c23986e475461152e580ba106a970c74f02e20da2623c5e3188d47e603391f8a5bf1f2c39947358f8e1cd28fbc1b323ed0d4644b884106a14b4603e863d25e54b26304841c93bf12cc4ef52b5813a136c32b50f7a1e6227487b52b18f961cac945c7a90d0d49268a58df0a1cb1d0c2b34e018c9a11ba6f8c49325c937ae2168e8a9bcf09ac8a34dc18fde229c65740f580fa121c04e407987c203d403c87d29b6f1f2c3da413f82a204fc0e74da98b22059c2cc4d6782ce15ba657c63d0cfe32ba6a3c80103f9115603e863d08a9344617f821e9a071d143bd4455890e1152649c2ff05693236094853698ef1b2c3bd4c738dea4a2a62ec07d0c7a121c8728454962b00ec01b8e0095fb03dc16182a115fa4472416c82d0b5607ec40090ef10522c52416c29d25a220b440381f898b316ac88e463985ba18e262ac525077e0eec11382250686051c3908c0a983b17ac01f81fc901f203c4014bb38d2e2ca62ab919a962b0a740f685b1001e0912584c5eb007e447257ec82910012bd617087231d412bce0ea924895e31c841a14ab981ee2ae2577c3bd0776067c3bb83ae95731a442794aa988fe18f432d4aa58a4a07a41de83c1041a082c3fa87d30c7601dc12a4a1b801e0a82509c63f25c120ae42a88c485e32a941788ab8810f22cc6348c1d1056284c0438c6518c231741df83bb1552052c63e8aef14360a3c1b78af8943731a40a58c7d15de31943d383bd0f3e0eec58a837b06fa286c594819b0efd2bbe02385070a2231dc64181010336045a554c3bd142631944598c5d18d23074415808704b231641a383bf157214941e08aa505e30814525408798ca318462e82bb05c6324c2f3868d15e20bc462c8cb3010e31cc646863b08fe1d7c45086bb1152228a178cc6105c6324c578868d0bce0aec63287a7077a1e7c1a38aef01e62bcc35d88b110520a74178819b0efa2ca2178cc65068e31845d98525077a0f041dd8aa9162a286c13181d5067e0bc2579c3bd07761d84641819b14360dfc58a4aef868e1a34150882911622bba578c515029631f2577c6bb0ebe3232576c4a125d920be150882f0fe92afe3e0870714e3) (ReplayFast.packedGroup 6 0x183420e525b8f621ea42d281310a76492603081cea35f43044ee84d116a946ae8d589ed09aa27728d5c4db09ae2db28aac4d1167937be1e391550fc937866f791ab1bc210b473d51aba35637be21d8deea35737847385169884610e4849511ba0b60b1c7e64def888e10bc82b4de18872108c7434dcf888210a47c943f98a4a089c1118d1e80df08941fc806e9b8348bc15b4dbf8b4e03340e7488b911621ca6ddcdbb092a11fc81d4dbba05e120c8154da38b3e2e7a6cbc6710ba936463d190f89af702442af846e9a6700fc9634d1d8f361e8c3bc4d0f8f8a1caa46bc1df11ae4a6466dc5a324d102d60ed80b522c1334e0ee83d699a31a3414f4ccb89263792663c5a50b4646ac27e85bd003643a265ed2e31b4532ae1e883429953091c94a4ca184d60da22f9c42d0be5186e2d285a70c352dae985841a8be717cc5b54c15806e305264fc2ff068517ce67d8c9f16a617cc6384c9f99f632a462bc05b184517ce30c85f2984701045ffc0e900e92fe617f82b5004634425edc50f1afd2dae2238b6a97af16942d3841896d716942d38bf523aa2f5a5b3c5a50b4e34348ea8c9e905f079c41787ff000632825a9c5a50b4e308a55ccab9057e0b246724ab99a0a0b0c6704993809243a2471c431084e357a35ac1eb0bb232aa207c8e30be6103c60787af0f3a2d4c97986b5235e1a1c33f8b908d6b303c9998c5b16a632144c98c6d0c7e17646f888a50fda43ac35a4993893618fc03d85d907b600f44c98c9525e631ec28588c722322164430885b068a21c43f791351ad6028432d8c5f0afa2ae25aec57d17152d4e9978b6a93270f6c28b9313226e231a471cc910be7103c60785f3264210b46c845f38be6103c47185a30b4e11a42e1846b0042303c31f85df16a6264c4024b538c7e00ec2ef81fd182a08c41138df100f62274877824304c2451c5eb8147193d238e23985f30c7e00ec60785df11c64b143f788a71be1238e20785f32666303c04b825f11c611cc31f807b0076303c2ef87af0f3a1a1c33f8df1113a229445390ef0fda202c1218cb903fa098406d823105160e941e88d1d17b62eaa471c63f0bbe079c9798c8b093a10e44714993a26a37c2471cd5b1aee2d741f0868b249117ce20793330076336c60785f316a62d9c66b89930bbe1ebc3ce86870cfe2f6c32c88a7101607f460a823111c52f6e2d1857d17452d9e607933316ce2f6a471c8e319912f6e2d1859296a7168c239849b0b26335a4c9c03b0bbe4ccc2d185a717b600ec2ef81fd0462264c66445f38076177c99985a30b4e05d45a9819d0be6335c664849b046207f45edc809100a1fb489a80a100ee11c431d8df096a705d401d9333012e1e940dd81c303420da46658b531012479c89f82c319ba35ac6634b53a6661fb45a98b67893a10e46684b53a666168c2d3846b08d201dc2dd80a107ee126466845f382ea00ec2ef93330b46169c0ce82df19ae126c4c98809100a1fb489a80a100ee11c431d85bb0b96196c2f987530daa33724c9c03b182a238e0a38bda8d6b2f4c41c8b8c8b6b0fcc92d80a088ab20a414e440f91c6103c5a986b5090e18f403e83df18ae303c2ec92f3132616d40fe8231044e2d9c5ff845517f2051c68a44558bb2263465784b3113a43cc22a4bf983ce1a2c5fc4bff8bee33ec0a38d0c97f317649244b67982a079c2ec92f30b4a168c2d38bff18362f5c345913f23aa2fa45fa819d0bee16543a984b08b6b103c35a8b5325e6121c60785d90f5e1e743438caf0b6a32f444e90f308aa12cc5fc48e3881e2d4c35a84870c7a01f462b8c0f0bb24bcc3d7879d1326238c5b3875318ba196c45287ed01ea1a1c06e84b3197a2fe667d8c7096cf103c5a98c0f0bb2315c35a807d090e168c2ca81751b8202824c9c5a3101220143f68dba91c7303c5a986b50c7a121c4c9809711c612a24c9cc8b0bb2168c2c9859102ea1d4c4c988a70cb5238e5a991e70576303c2ec8c5703fa089c1188c1503ce322c35a84870c7a01f41ef92f3012e1ebc3ce804b21be17c43438cbd11c605d42c780a113261b543f488a70d12195c30e87fe91c71e940e481c30f56045c0a380ff193e0d9c18788e28d6b315c5a98c750d6a303c2238bf9087220e46aa46b5981e36ac35a8d3316ce111c5fc46b5a5e6365c34585d90ebe44fc167880711521aec35a85090dfa35ea5b3d2f31b2e36ac34581e707c2303c5b385d9028e343c118825703fa334c65588009b7744d4050865b19ff05d499442118bf2013c11682108b6b01f42ec8caf246e16d265ec5d90b4a2fe45ff807d0c7a19fc657889d21e6115c5c884e11739315e01d8035181e315c5e94b5396a600ec6484c158bbe446a5a9ccff182a369c5a98c0f192208cc2ef8d47197a01f41ef81e70bbe1f4c0fe80ef10121fb46dd804b088235c26ddc11702ea026c26b80a09a8b177c0fe4cff82923754660c443181d2d4e03e83df25e636fc60782bb16a60b546488cff03ce00ec6e780f710021f4c65e8147182932f62d285a700a2013c6c891d519812d4e15d92f31b7e303c0e487ab1a4a32f417282dd1a8a32441878cff03ce177c01d8dcf01ee1a4457e88010fa60d1c414804d19b60a7c1758b53198132f669282bb25e636fc60785a31bee176c34586fd1922373c40388a90d6a1d4c656c1130b29322e0ce85a32655)) (q (ReplayFast.packedGroup 6 0x506653c89fd06e229baa0bc99509aa26eaa06ca9b0a8a2a4a9edc37127b5500654c84d51501496e20c9269280250342ad925a96e7189c3128b72a82b505411682331dc1505677d82251eb5504ea098e6b0872397aa09c447087640c2a08d0d502a9503e28385151d254dae0f9936aa81b49a4a0080230a011a8e31e91ec82171a8c085540b896e12a296ac07b25a950262f281fea47318fc03d92390139501e2f1915ca7970dc44b653a18f461e6c3bd8a7b0d86365a51bd3cb274128c65a584d5166d28ae51884d5099e28aa518ca31099228da9d0c1df274203b2a02c15915e5500e21c842d1fe11c263e08709079d50063d4860d271a4ee29b6d36d16954ffe3e183cea7fb1b7417c53fb96da0fb45c846818f861a029fcc79b0f524fde363872ca7eb1b1c39753f38f861a0445791caa7e306d40e280eca7df18843404a1da7de0dcc1bf8a1ca7df2cc41b88a44a7db02dc2544b33848e05941cb8368948f2ea42678b82943f291c1b9837f143d291e52383711665417e1d691289da31ec43d7864704aa4f3404581ce919b3b4482f88cd0936125c8314b1386ee2c4a384c82b0e11210642091f0a7d70eb43d1879b0b1e1dfa514c37506ee28a29f4c28f16554f3e3e093ce906f208c41b53e7808202fa226c57308994f962668b80a7c70e441b453e182ca4f7e1cb8366a6d74dac0194b478f462d1c9ec91c08217042c28053dd9cba10a47ff439385460e4c1b353db8dba0c7c9a553d9875629ea9ebc41500d14f56214908aa2ab45544ec53d3803a00ac05f53d18ec60e1a97ac01725e94e163d187a927094f3e3dc8b4ea26740048999016a6d71ec43d7810326d54f3604793baa79717242e7867aa7931f041e5539987ca4e6258bca25162e0de45a753c78ca242d29e2c69905694e661f393992787033426053c18f822d2a9a5c7c126953a0e9e08447085a3a0a9e0ce97085e42229dfd3bf087a112472f53bfa06210fc73553bda08640b42208e66a777191c12a53918bda4e429dcc60d08314ed62dc93b4a76f421c85484351d292d1e1d586c3237128861b7837b06fa288259fcb3f0a8a2d1a9dac5bb0cf54ece26489a2a76316142be8b68a62f0df498b53998b8e4e629d4c7b10f461ebc3cd93a8a75f021404181cea75b005c08b53ab80c210729a1d2d126852d1e2a08b42967f2d1c2a38b3ea75346a4110533d821e00ca448c6db11210e4e0de830e85570e4c155933ca74f181431953a5804a10729d1c2051c554e86087811525354e7e07f8a048f0b0cc43c2488f83aa0dfc447882b271d4e762e285cb0cf511362d0844d0e7a225a9cdc30f061a04bc8a3520b8b06482a9ccc5cd0cf54e5e0ac837502f94e560b2839305460d9a9c9c1ef03e60c32448c8910e760de44658766912f220c44b48458b0647c41bc815910894e46302862e9b2f19d46cb538f8f721aac383538d8a7214d4098841ca7170fa41f285348f0b0a9c907470d9e6a10a479647098e1a1e14384538986e61cec3558766a70f1abc3568a90a6eb14ec9ba853496ef2ddc3578ad2a70b15bc0de853ca7071ce40ad920b8ece482c0be53818d622b9a9bfc6ad0d56293a9becdcf1f1945a68b4907f085a416a8fdc58d23f5148e099831282430484291537b80ba13029bcc4231e594dde70b82c71c8d4dd60968500a6e706f418951918ada159c0b591a09f9746447e55371888210d4792536f807e0fca9b6c4cf16794dae08381cea6d31d8c3af9020a6cf05c40b48500a6cb04cc188480f901e07ea9b1c03f03fd4d862a386ab0e194246751907d085242429a2c107268931de441884c834700ec0d18cb8813f00ec04f81a3a55e07f20c1c7290c6d06060c081a3030529ee3d1879b18ed299653d831f14c94d7e031821ea6bb3c2c9adc43b1c154d661a08636a6af128c85e5355a1ce0c4a9a9c5890ef14d469a88445086e383a9a8ce1308763ca29a7c17106d54d360339146a6970f2c415870a9f973a5c7e58e76a6933a2c75284271cfd4d1e032852f083d4d161ab82b6a6834d049a28e0f084a38429a2c433087e3c929a1c153027614ea79bce1b08523cda9a0ce131e5210a4799505981fe0ad2443d0ef110d028e21a844120b1027e0518001013d4cfe02e92c8a67b05941b3531b894211b2449c8930e154c5e35683251fdd3b7e840909b09023b7a968c05d08391e0e0f7878280df00dc0374ca38bca328a57ec69115f94ab623c92d090370f7c40d524383e6490a2edc5db263537be0eb8dee995f17946574df18bb237c2944c3312511237e95688de9a6717ac6995297807607f239ac3bd0e6931561718c549553178c554521f8bb232ba226c15f089940561dc9014a3fb160498b4b15807e2c528f8c379252d46060ea91fca1a716248f849898b16487a463c3db118d221e0f5888692e303348a049678f924602488c5a321a524164b3890512e20dc4488490586e60dfc482496792ce26241bc8906a67710b421c8f24a67301ec31f8242a66f155c2375335a1fe045a996c45f01a21302939c6f524e54cae30286070f69379e3058de6a5af17bc96b42fb8dba0bea994c1670ad54c9e4f584d116fd4c8623884a4a63b171c2df862ea633189c310892ca627019420d52c7a58e10ec2179052a58f3a0c2118e76a5674acc26884db17014ace4f084cf13d94a563228470a4d3) (q (ReplayFast.packedGroup 6 0x4452a4ec5bd0b7205245e88bf3007e460c5fe949b8a4e107c01191a0a30716742cf850f0d16460c4464c8f8bae16e42ce859f1b1e323c6098dd325d200fc2938dbd0a1e1a2c1f99183a30613c2a4cc5c10b7e16ec2dc8473091a12242458475189a378c5e48d8f1826374c6d2931b0972010402e9347201a0224019814f19b5525e041808921f1487e2d0859d0c7a114a437c5490c6913762d0886f09ba37ce06d80749bb343cc44e921e9aeb127497b4c19820200ca0aecc191aea012c0ae8dd921d217bc2218df282bb05240ae4c19a92e05760ae8c18a92f10dc0a48dd882bb111c21d8df3258635d203fd0ef00fe09140ae87d2a92b1a4414f545b8b1e516a27ec55b0a0213f43769270a92718f422b54918a9251daa47c75f0bc2195222ac22305d607e441688010b621152a46c6bf0d8a365aa45c3bf0dd61ed2700c0931c014dc6033948ca17f18b431585d49f6742fc1104faf9f5e3ecc21a8e348e1b522c9b8870ca91b185420e548b9c2e383c2138e10a9131bc429d54878b8616ec31a5485a45e0aca965c5e92595520e7228e43084a39029c0c6ab27011a6e34f869b0f693c9e2868f269e73143c79c4b5f96c22b3c3568b5ea903182c10f4a7d8f721cec9128a7d0ecd46b634a86930f6934665d083731655031e06391ac9a2f346468b81ce873f1b9c37285d4867b1f3419e839ea8ff0cfc31b547d867223821cfc39f19a551ee3e28778805700ac2374c27984e123468354798a4a31f41138dcaa8ef1ba429d547586fe2bcaa39c04923c94f7620c93b9270f18443da4aa1a70e2a829ead07527aa3a6a803d3dd200d429e2858517214d51c6088810d0782474c0e78163240d2a865738a8f0d622a82a37c1ef04f151b600e802500e9274657284db099e2742a35c061083551a60eb83cca8cf517c25f54658c421c2a9d2c5c92749518e03a805700ba1312a30c41928bf107c03090f8a8bb017403a4a8d951e1884546545b875a1e02a2cc64908d1515e1cf833b19a551560f083d6a8a71e8c3cb8686a6ab04cc939910d269a4d52a28c1e1074a468aa26c3ab0f01507e316862b22994fe6010846ea7b3049c18953998be6303a845c34106761b4a762c6090c652c5e857843521152c0e30292fe95ef0dcc4fa4a6b87ca3b1252fc9f714fe0de453448df943a2c5a1fdca95153a15f44fe41e38f461ebc3cd87a9289a0fec0f1807127b20eac59c93f907fa507c58188df04fa0a1c9cc8a6b24d249c4a018af707562ce452f5403a8063fec2119004a7c709349f145dd8bd617729e0c7bf2781513e2f292968f0b1bbc3c242ab8e920aaa8fdc74323f54d9637a9364a69b18549a651a58736469287bc5e521ed43f61f290fc8a3b167428e4cbf85ca32fa91ac58f2469507e0a483fa96731e8c3cd860514ca1dea581c7a30f361ea4907928905ba1dea57bd40d16222cfa52eca5d16062bdc59c4b03863a0ca45814af786422bda532c6cb283d297e8318a6526da291c267831f14bd4256a0184371ff53dd680b8f0f044e3dd2831d063046208ac77650639e7e088c7cb4ff39f16088c7944ec58c1a175223dcec508f53af675e848b09263ada75ecffd091a3af276cc4791fe512068378ed9090242527bbc22b04623bba76acf7d044e3c5a53acf77203a089c7884a6b87f60eac9d080e9102707c412f4237846e204c42749f993f229ac1b88a7488f73b5423d848d20c53b5676584751da951360a383faa897023c1ae810702e5512682184392059511e02e92688cf7181433d50c3a1862db4264d0c309922e02a22c05b2855510e2bd8b8aa88302442b28172a7c705b49f1543fa09e3e1c1138f22a87b0eac8dc43fb850e0feaa18c31f14c150bea1e8b11863a0ca458853ff86e22c72714ce29286208cc1128f988c1f183c10d4fa5848e4f8a340c68127fd2c867b88e4b044a3c2251bca3506e22c821fdc3fb04fa4e648b18a369e2b18f431f8fa494bb2a1453a831f14b93866a1f8f15285e3862a1fd43f285e088c716543f9cb608947bd542f845e08a477953bf9d2e389c1138e129d8b11e4249848b1d894636875918d26713a8e9df8f9f1e8e089475153bfa77e38641138e2ca77f08cca1753bd9caa111c80b48afa77e4ef2340c8af0d0150f65a6832115f550ee53c8a63063e2a6aa1cc4410852424a5cbc6270c4a2e5a749c5170a163a4a714ce291c2a089c74e43a19d56089475841e383c60e848d15437845e08947be543584523bd2701cdfb044e380aa19ceab045a3a9aa18cf43045a3bbaa17cef3045a3d1aa14d42f1c56385c702822b1c1538aea148231044638aaa14d4291cb150bea178235045208bc778542fa85a3b941168f12a85b08cc1128f789d1b11d42458e8c8bbb178c2ee8f46a0fb177c2f285eb20f950ae3079146a853089c71045338a6615ba040c05503d202048b854279c76089c70e54259152508e34586baa84350847358e0d044e388aa10d4211e3e08b47735421844a08cc7c1541f8d8e18d2a0ec3292695506e027806e87f702dc1fd54059caa3c3c1128f7494f749142a543fb850e0fea515c7a30f361dec53d86c323810fee3d1879b05060eac9ec827d0ef61dfc1fd93990d4e1b0c3639391282e4e84515525b86e25012515c0b301d63784306925b0a7e4db48618a2b148e2a640ea862706521c22532ca65153d) (ReplayFast.packedGroup 6 0x3032073c43b175d0216236846702ba002426e8c971b0a34d42ae8557010a143c6dc8dbd07ce122c4ca8caf177e166c8bd8995177e166c6c6804308762ff2042c15d0012137464b8d851a6a2d6c2458bc91bda002464b8d8502ba137469a8b5b0916155c6de800907ce325c4d48caf1b0a057426e8d3516b61234245846d189a02140cd8598810b2d6c246848b189a021443888b10d16179c2ab859b0ea6244435986f9087629ec609812901cd11b60ae800909ba325c6c28d350aae16842368d09091a30ec2878b7a9a6b15742ab83e70b42166c2c4845b13422dec5c2850f0d561ac46dc8dbd177e2e0c56a8caf0ebe1c9469a932b05b21a942ea4d858aba155c64b83e709ba00240ae85a10b36361424e858908b635a45de8d6f13422dec5c2875f195e1aac3588d2d17062b5416c87250d4a363e99585d49b1b0f9c65790d70a7a182425b90fb0c5d35e60238d789b0b157c64b800907ee36346c28d089b1b2ef40a2814911362fb425c842f1a9936162368d799862351e2498d6e995f181c37685d4992f325c23084650abe32bc68484930916002486083f703be2ef461880e3113534262d08b54995f13740048ded07ee35bc211843b1b1e4cfc6094c979a12325c00483f71ade16745b48593091a066c6264c979a12002464b83f7195d34262d0859d08ba2dfa657c59d16d2164c245849309b227ac0598c30992f192400485a10b3a2e8c5bf845d16d2122c24983f7186216442c987c71b1932262ce859f173131e6135934c98df11cc247849321e201246214c4987fa2fca46dc0891a11218e3ae86588b0f10b46a644dd887213742c381490ca7111c5f6461f8a26358a2c3c4dd088610e46ae44dd80124b02208cd97097e131404480d500650fce2488c4c80df00ec14d401181d230c2004c15d00de17bc0048ded088e110c60981491ba500262f785d70b7216740088c8900123734222842b181a362c02292d108220fcc24e845b1bbe144c5c544119b9a11148c14009a5ee17bc0088c890b7a175c2d0859f08e60fd41f9849f093a31246ef803b00ee1d746dc84dd1002202440288630fda44d432d86590b5a136c04e8c9d001210446c544dda3ce0b340a58d2087e711cc6d0863d243e21b443490f3101621d444e88a11a820fcc6dc84dd2202377a26ec4a31892351c8f543f38b3a167c34594a709ea377c07780f719f2067416c81168023175c2168447088619fc26e8587009642f4239801117ee05246cd40118d160f842ce859f0c7a487c329886d10d221ac4058875010a13d4358801100061f8c30f940907e62f422c3c5b918de161c23988db18f2487c879889d195d31e65fb8d9b25d635e2329c63d243e438c32948db88e636546ec921e8b0f16e446d44dd8886111c21685b9295213742c388dba17a494400b8bf31806236c5fe45878b7231bc2de85d7093a161a637cbd118de31fc9758c788b0f11cc64b8d1308b6161a689c41925a2300c2938bfc992f2fcc0a48d808b0f325c601858717f9325e9748d85192e466c6d74c978eba19fc2938c3b00761964453880b192e052c6894d859b66149c6e344dd8cfe111c21685c10b7e16e42ce859f0d16012ca5390bd08e612746038d8500ba4b4426e845f10ea526c01954a9893e4872a53c48f00ed52962d0859f16fa368ca51c66d29431f2c343549f8f961ba4395549d8cda518aa4dc0ef09e94c6e25c93aaa3d7479c15d90d8a30749446064d47807644fc0ce8d40992f08c464b4d098336483266dc63f23d5222e2868c9d1ab101be037815c8b0f149c27d44f18d1a0b1c14e43f3829231fa042c59d0b3e1a2c278406f80de021421d8439086e30340a48dcc810b01bc6b4844708860212073c041201a12e4044855f039e039c05f406f8b8216fc2dd85b907e62ef46b7806f08e6124c24784791862358c6a98089263640340cd85871aba11142158bed1a9a010425c805d25d202fc01990d701ce336a2c3c0890b764c6c806855f177a04e402380bf03be36fa037c3f300de3534215842f010b35740a48bec80ef16742cf868b0a1a01dc44584f080ef16743ae850d0b0d01be1f980771ab235bc63585d70b7202145f68445006e35749a38d091862460c0338ca5044a351c026868b0b3a167c8798871243e13c46a9850d1ac6066c25092f501b601ba684c0370d1616742cf80dd1a12200440488710fda13d4007809c9a13479ca2782cd058e08946848ce922b232928c1c0370d162ef42e085bf0bae166c023949b1002460c0198145275d460e07f8ce9058e4472042c68b1ade31ac5de85c10b7e16742cd859f267e017402191831862021401980ef01fa13d44398867243e354c25c9114810b4cfc5de859b01a20212a4dc5c10b7e16742cf90f310e2487c27a8d5301de022401951838d1616742cf9183100221c427885090292357203bc3f31ade31ac5de85c10b7e175c2cd8c8f1aba11145f6933f00ba010c080803300ee03440428c310076460c9568809100a354c3f6913501260274667949989b644ea8c1d1e7059a051c6844085810a4452647c5bd0b72526a1f9c5c10b7e16f42eb859b087610dc2119499191e52746018d81178231fc99f805d007e460c6d7949f07e6145c8cd8dc7008604042ad803301a24452a4fc05d178217042df859b10b243cc90f8d9b0972010c08080330122))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8426b90d316c902c642284c900ee002465a8b9b07ca02c487c8c31037e270c65dc7430add02c603b87a30ade359c2648845196a2e6c25e87b1082a14bc29683e50ad228dc65d84d509b634842c489f1138602c2690c66d0f4615c4004878d0352069ca0b8599145e2c748d58d9703c61a94568828d272e0dd489287f6997701dc3d1856f02d605bc264866d108a32d45cd841507ca15a400489bb175600cc2c483f716da4fec6bc4cb58ad2167c5d087430b1215bc5b281bf09aa43e43368b9c908b13246c58077001205740d3859f0d6232ec51b8cb5136626c42a58add16560cfc69087a90f46365c6b386a5147a0a344224d21a1f212fc0df80d50ade107c3d087970c121cb265ac077197605740048d8b09921aac5cd83e5196a37646184cb58012362c264815d0d56137403b8cb519762e6c3d18d671b8e1d4c2cc856f097a1ec420a852f09b634840588dd98a9226fa058c16b02de06cc1f280330162235c8b04dc78cda15245d44d218a9227ba65dc15d0012137403b8d8b099232d4358875307d232ec29384f7097e4f0c3368d9711f6136c4dd4cbb8b3e2b7465d8d1b897e4f0c33689e909b62e7265dc59f0a9613fc8f08b0b067e47e468d860919f234841758cba9a37167c4d8855b0b36107c0898017004201842cc90f923c61ec45ce90fd09b6077c4f44cb58d62069c2cf91d9177e15a46db852723f2152c56e8b2b0e2a0cfca3e8113161628f42c188451a360bac65a4db7897e13043d1925e8ad3159c2b487a324c513262d0859f16fa05746c584c9170a1aac2a48b829b674ab48f34a3782e2484a264c5a1134626842cf8b7d1b1601dc26e800902ba166c3a18a370b122d546d9856f07ee07046218549099245eca438cae9b6716840ae800909ba01dc6c58a370b121d0c2cf8b7d0a5213dc6cac5a116aa268c4d0859b07ee13241f687c72382363e5de87b4946f16848fd859f16fa14fc3c881a723b215245c186af15aa259c59e8a37269636361948a869b1716745c585a116f6002403b8d1d1b1612fc1f289a91861362e33687a30f52002403b8d1d135226ac5c88d9709aa136c27b8b5b13ca4e142b786a5019a10540d9816f26d602c48b083fd095135f627b8d969a3b167c5c44c439b4211d46b44c31897e43e42938413037e222c2b74c078a5a1ed25cdd385097d222e3a3874b0ba9104633690f8810b19446f140779736021426e815d00ee377c2088d690912145c5ad4411973600241fb4077973600241fb800907ce222c5cd8c31010a057403b84111a3a16845cd8b550b3a2da42338995111602141f3800902ba166c29384f90aca13dc5ad8d970a2e13145e28c43036e03348b79255180d10462d08b550b3a2da44ca8d1d0a4e13e427b8047082134765ad850f0a2e36ca03bc15d010a2e6c4458c310b422d542ce8b691ac635bc3ae807716e235643a18d1d0ef2149c3e384c51a8f03348d54c31973630c4244848f0922313495e8d6e9a6b17a42868761059e508a618cb9b00120fdc0428bfd9ac6122c6f1488b8b3e2e2469a859d173211944d88b9b16ca02141f384dd001205742cd854b13ce0fdc5df839f07da12dc6b18bbd0e4a222c3a387b4973716842cf8c3117362ff269ac59f0b422df2618cd3518622ff422d8461010a00240ae85a10b3626845c1872516f635f45e28d471b0b36cc28792c31ac5351e1f38d469afb16845fe845b18622e0c5bd8d350e4a268423083e7001205742cd85170a1a4b0c5de8d591a8f158c27b8d8e9a6b2ff422d808509ba002469a815c98632ff422d808509ba00240ae8c311a6b16845df8b7a98632ff42d0845b0df202140ae8c31170a1d0c31b8d098f8e1de264bc7c70f6930c622d85a10d562dea5fec59d171616740ae8bfd174a1abc57086ab174e021429f84dd12ce30c45a44c3b819a1312618c59d0f22069c3c0836d283a2a525fec54919112efe6ef851701cf4b046b440858b3a167c04280e7173216842cf8b9b88b62df2073c08501ce279e2d0859f16ca2df426a84d7173a25c44f4486f9b16108c6b440e7810a167c5b2808507ce16842cf886f0aba279c5be84b701ce2e6c5d8c4d517392e6e2cf89b10012166c2a5839f1b6d039e26e80090f3e2e6c1fb92e901ce2ef25cdc59b0c1218445e387b493cf170c232841890df02142ce859f09aa135c5cd828713cd0216004859d192e02145d8886f201a11bc00c90f11862351c5b4486f893a2ec426e8d69010a00242d0859d10de2dfc5d184db13d603345df486f976212740428c9707ce13746b480090b4216744da8b7f195e19b454a886f0c12182c6a69283098a32942178ab5038a2fb4102853d02a62c340859122977f3b149d384c49763021464b814517620244238815d0b3a2e2c21d850f177e149c5fe4bbf837e131433684dd00122efa5fec14917f930d63d484b70a792efe21193a71b152ec604285a10b3a2dfc5d88527177e072c3d884c4977f02145d8852b0a4e0f9c2ce859b039e02344da859b084610ec5f9810124a92ec60428c9702ba16742cd8c3b201a11a45df850f16b212345d88423175e30d25dfc59b177e2ebc2118d7c9877021464b83e709ba00240ae85a10b3a166c25086b30a1e36e45df8c3b136a2dfc657845f175e14f486b804327e22ff406e89ea975f14bc25c81ce8d6716745c5446d8876) (ReplayFast.packedGroup 6 0x1a5c8c345338f524e2c338800926ea14cc2f890e9003a29aa299c00918d6300c6cb401189ee00242cd90f9098a16dc2098a6518d6300c0048a650a660f9c2ea845d0b3a2da46c784d707da124c00889ea98d716744da4a6587ce17c487483f7003a02c2299cd6f086e374a27bc53321f2116c62483f709ee31fa2dbd1ad0d2e31aa27bc533189213dc004848b0b6d13de262841321f2119422d83e70012166c53289950baa13dc635c693038e14e2532c3e70d2e26542ea45b7a1f2116c26283f708260f9c2cd8bbd1aba46b427b91b303de07940f98ccf194a31ac674863f0bca16dc6ac85310ac61ed22dbc59b177a46b42ce859f07c2141434880f71ac613d42ae88750f6a16dc37485f90da61b345328d6898ff35bc6e985070a2236f42ab8de28a6731242994bbf891619fc6b4453380122efc34b87a9271619c433a85330ba9312600485f1180717b45fbcbf71aba110c6b44bf7887210dc6e64bf39ade10e46f64bed801217c45e8c4dd1b4a11d46b74bbf8f52361469045338a6611cc33694168a671e8c5df81bd132a116c29984c0977f007433687b10f5214ec29c84b721d226544dd84db1b1e23ec0ef8dbf0ab603a425344f791161ed487c86ed08ca175226ec4790916354a229c5c50b92104c07340b586820a2a03bc16b0065002603b8009016a057630f83fd02ba10ac2228bf282bb36042178c02816b02d403b84dd001218246e68bbf088a364205ac5a1016a167c5be80770012057420e801708a64e343748b830b422dec87485471b5e143c6ae4453883a005c96880770012137c8748bed1a2610ec6ae40e79b2e12fc2628465038a52242ea40b581ce02d462484f707d201dc00484530c3e0fdc874845b003a365c25f461f8c3e35742118d808c3f10ac21b8d4c88a7039c05a8c4909ee0fa403b800902ba104c229845b08ca155c1fb85d5132a26a41f6861f1ab9114e624841301ce02d427b83e900ee137400485a10b3a371c1fb83fd21d211cc00e85d50c762f442228dcd1b3631fc2298dd297a316842ce8bf7181a2f446098453a1ee114a6e3cc490826039c29880b507d200245df8dd9086e2fb468d90f9019a18cc5de859b1b8d37665df8c490826039c29880b507d201dc004859b1782357421d8c031a3643e406686331b8f18d46bcc7cb0f6a51b44454d1b8cda4e9a624c0b500ee35e422d8d1b18922efc30492e91b1d312605a8d7908b6346c03b84dd001231246e686091bb1346e2cf8d1a989300242158445189213740048dc71bb34c2c20f4dc78c1236461fe8c0c9af3167c6c840e7816a167c6bc80e708b636465b284d509ae2e7414389e89b1f2fb46ae843b18052fb6222843717d9039e2cf8d79016a1374004815d1b1e15bc0df90f90cda2e249d380e69b1f02d42cf8d79136226cc26e800902ba1e8c44584bf0c12039c5c44d8b837a07146c8856e9af302d403b8d211af21ea46c2c7a3096e4a8429c4d79825201dc690841307ca02d400485390f421bb465a90f908ca116c2ea801d21e22efc03b8d210826002429c86e90c6932d60df84b90add02d603b80090b4216742cf80b517322dfc6908413196a35e46c58539019a1e6437489eb09b6361265ac077016a32d26c5c59d00ee02d42cf8b990b422dfc6908413136a26dc00490f91af214e43cc86ed0dd2175422e8b6909aa36165d18d7d8c6a1a1a6bcc59d0b3e04a45cc4d218a6e14d40e287a9098932d62ce859f17321ea48c3402b805617525dfc07709ba2efa64bc66d283e1ed25dfcdcd086e35a205ac07702ba16842ce859f17322dfc05a8415192e2efc0e580cd01a227ac26d8ba31a42006c280859d0b3632d434d87cb174934862ce89b507d230625dfcc970b3a167c5cc80b50a6201dc004815d177e2da426a8ba3233616745b4859b0d3e32d45c583f7174a0fb43e58d8e977f16842ce8b7f192e43e42cf8b99016a14c420989b507d201dc26e800902ba166c22e85d50d3e2e2c5df8633196a2e943e587b529162a541e08525161a081455a4cb58b3a2e2c2cd86ab0a8e2e9c5e087c70d352efe5df8dcd093a14546b44c978b3a167c5cc80b50a6216845bf807709ba00243cd866d17164e9c2ce872b1b9a151c5d240b58b3a16845bf859f17320fa403b80b5098a1ea493840b58b3a26d42d08b7f0b3e2e6403b8009038a0334a44853b13d61ea437684d7097e175422e8b68816311742ea40778b4216742cf807701622e645bf80b50a4e12fc9e1866d13d6136c5d140b580ee16842ce80b116fe26d42cf8b99136e362c26e800902ba166c4f3852d082a104c05a90f90396033406889eb09b62e8c6908cb5229a325a690c59d136a26dc90340e79b72143c07340b58162167403b859f173216845bf89e7082a14bc4da89b70f6219b45d184d509b62da44f581df1b7e348451f9241008602d2690c59d0162167c5cc85a116fe19b45d184db13d6362c26e800902ba05d465a81e315c21abc2a48ba4996b167451f8ba70b2a160c6c28bbe93cf12fc26087a9108b071429e44c9837e15ba058c4c900ee00242cf884501620fa465a89e71742270c6be49e7899201dc42280b1196a19b41f480091a4236dc2c489e7282e35f2690c077099221140588cb50cda19d4004859f0a4e107c5ce801709aa43a45b28589094932d62cf90f9097e06fc066852713d2)) (q (ReplayFast.packedGroup 6 0x13644f447038b3a167c5cc87430efd12de2ce859f17321d0c0048777096e116c5b28a6507e717c485b8c6f07e6378a25bd1910d2e15a219ec01100121a9c3c6859d0b3606a40d387890b3e2e644d989b11b460cf451e84b70e060db49058ba1247e1d0ca4686bf0d8a1ddc8849191038211943ea87b496030ebc51b929d08b61662381c59f00220cf451e84b715ba368c2ce8b990012166c3818bbb247e2f1c8f08b0101fe077c0a090b913d22f9c06e8c2a978f16742cf8b9916164334671828f16562efe0b88b6f8e9e0d9a580c6eb23c2049c34c84eb02e228dc3ee84bb039d2ad61a094548e070e041bd8ba1168a1afc362908b28a912de2cf8011067a28f46d180090d8e0cfc5d08583096e1c0c1bf945516891c0e0088da30b3e0cf451e80090d8e2e842c184b713661b044d886c91b2e0cfc2ce8b990d4e1e343c487671a7a23542cc885508b643e40db80cd07ae27a4a348b44896f167c00486c717421a9c3c6878906da1d9c46a885523020e745a2433d8022167c6d189b1136616745cc80090d4e1e340d3878916022e8438186c90d820cf46cb8b45096e194e32988d510aa0f32381c0110b3e00242ce8b991b462c045d0816715ba1c0c5b786d5156a0df45a2834119a52dbe2cf86990d2a47841b38b0b16560ddc1478ce28e0700442cf80090b3a2e64580836d156a1b5434a859f0022368c004859b0b3a2e644d989b116021c0c1b68ab50daa1a648f08b0b15ba26246b38b6508ca1f5426a8b9d0cda46b43ee93e9176d1c0e2ce859f1732059c6d180090d2e13fc36a91e10bda52945ce87030e9e4f7a580d23f12212ad6004859f0be217b4a528b9d156a35bc6a1923f033a36f42858de2956b16742cf8b99177e19fc5b28d410b164722381c59f16562b7458582b3051e33e433f8cfc8ca71d9c2b8857f16ca116c2528993095512de2cf89b1136616745cc836d1a324b84127839f0fb906be30492e8802300440e281cb019a12dc0d780090b3a166c4f58ba509b62e8c33691ad0ca61c7c34346538dd2002429c85010036488c33694631b1d06be2ce84b7002203344f580090a8e136c5d1866d035e09a62f68686835f072c2cd80090b3a03344f584db174619b48d680d7156a1be435387930f22069c0d787890d9a1b4c34386190e0622ec462881d10aa259c1348b4904060f3c18a831f26ca2c32236c65308da35a2415c3cf10561c1225ec3e70012329407344b7896e004425e853310de12fc23283e70de2072c2cd8009235a033400490df09f2310c2ea486f8f4214c465a4533819a072c0e2859b0f6a14cc1f28413001213e444585ed0d0e46aa299c53d0ac612fa27cc99509ae23ea25ec0110396166c00484b7235a035c06881c5037e11cc22d90d3097e0f9420984bd0a921ba43da85390e96156426ecc6b094912f600486cd0bae16ec2f885ed1892149c51b825517e612f46a98d69199e487c33f90f3113a44ea25ec4390876052460644b7802207143d484bd0a7615243d48011038a12f429e84f900121a5c1f484bb01aa03440df84b721a62ff436680330be202ec25444b78022033433691aa802313742998011001221bc1f285270a5a105425b90f908b6119c86f8b010e3e2dbc6b486871ade19fc5b64b6f8b3610e46dc8bc70a161ed42ae8dde96031f7458e800921be265429f8b6f16021b449038bd196e228bc2cc858306f20b9469e4b018fba2c742cd81a70e8624443da8a2f07760efc5de8b37160210e49ed44b7802214cc26e886f082a14bc29383e500121e8c3d8866d096e359c2b48a3717a24e44603899521be28bc2cc8b1d23561ddc46b81e328260dd45684c078f4612dc2b7816b02de15a41f285890da22ff408a803297a3152400846538872194a437c0090982131422d90df10de1c7c2c344dd88e614cc00490df0252137426084c5186a155c53244dd980e002423990df0a662f443a1801107ca149c296841519d212dc26e856f02de05ac626803299d331fc87c4c07801211cc86f853317a21d0c008859b282e19b41f684c5177a301a652c5f114c92ff62e085d30d9929965328bfc97a300442a48bd098ff166c5328bc90f6a15745fe4bd188e6002486f8bd110de14cc5e88011098a14b4532870917932ef42458bc8989b35bc246804718992996244848f1add1c26004859b235a1b343da85ed0aba377c21c8d628a6714cc38490f914ca1302635c5f121d200742ea4a658cda19c4004859d136a2e8c53584d509b617c45b493ed13d51c261f3853310e600440048a650e121404293802f098a365c621c5ed0b0d304e2f686cc90e719d420984c490df002433684b72722161e43784390b0d1c2600885330a9214fc00486a70b3a069c5d28129186a13142098a6510e60eec1df8bbd16922c3421c831f0e1121ce00485330b3a26d40948c35098a104c008852d07ce166c3da86490baa17b43438ba309aa136c3108b6913d635a422f81df0876226c60680fd253114ce008853300121a5c34c859d0b3604a461a91ad077e14945db8b0d05d6052c5dc486789424032299c01121f219b400485bd160616742998ba289ef002434b86990b7a1a2427b847307ee310a299c0090d2e1a6434484d509ee19fc21c84471ade20e460944f78b3a167c6d08cf91b7203dc27a887310ce487c6f64011801213dc00887a90a66) (q (ReplayFast.packedGroup 6 0x312407380110f320bec9c580b105561e6c22981a909ba505c2ea84651a8e43e226ec01105560fcc00441a9802202c4155879b0f2e0024935845b13121dc487c86cd0daa0fcc0df80cd0f9a12f40d48bab09b627c225ecb9109b627920d4c01109761e5c00486a70f1a06a40d3878905ba0b94905836711bd12ee52084db13910bee05880110f361e5c00482fb08b648fc25b42fb85f6167c155801100122d945d883f38f961f1c36642fb9892039e05882ab00221e6c3cb80e708b612fc64e84b681cf0024008871b05561e6c2cf80e716ca0bec29384c5019a0fcc36687c723550fce2cf80e716ca0bec29380090be2310a17dc0e7001200443cc87970f360aac058871b0b3e2d945ad8995132e1e7c25b833d08ca04a425c90df082617542f6846d029e235c44d91ab02ce05c43e384bd163906b6089859881cf0024008871b01620aac2cd81ad0ee236a43668bed0aae152c3cd879901ce0cf20d6ca65002202c493383f3001102c62ce80b1035a13745a48329152906b605880110b3a12ec0d68ba70f921f1c5a48467174506b605884d5118a215445d883300221e5c2ce81a7035a13745a482fb27911376008859d0f9e2e8c26d828313d512ee05884d5118622ac00880090d4e1e4c3c6859d034e06b43c484bb27de2e8a25dc7c70f9e2e9c25d8b4889ab002435387910f121c1c221870489771e5c45d88bd118a20cc45a88550eca0bee954836d06fe0dcc5708a3f165a3f0c9ca828d05f62c32233c0090d4e1e440d387890cfe20aa058c01119120aac3cd80090b3a26dc4da8ba50e361f2c5d18c4909aa136c5b489eb019a21cc05890f88557119c004869700221e642ce859f1732461c233859d002200242de8791034e1c6c1558ba30976136c41c89eb21d201248b142ab8e361f1c3e782ab169112ee2de85c50c5e052423642ab974e2e9429f8b8b0da21e145868085063e28fc9c782ab118a2cb442a83732791119e25d80110f2e1e6c0048697096e116c23390df14c912ee00887970f36002434b84b708b6119c94e93290ad606f40df879f0f32167c5b28b5b163a14e438d90df09761f1c25ecbd10da112ee2e985d10b7a171431791ab11ae11b2233c01100121dc43cb879b0d2e12dc22d878d034e1e242cf846716ca16645d88ba1171216f435387cb0f9e1b445a282ab1a32194a25bc4bf196a43e2233c01100121a5c3cd87970f32166c19e8cb521f2157c22d918701cf1dc43cf80e70b310cf642284c481cf07645d740118012004419e80e70b7a1a5434b869308ce279c3598d8b196a14e487c866d17222c0c27b86251515119e008859d17160024073869708ce0cf400884b7025230d225bc6930d32166c8d685b70fba0efc2928cb3176a2edc5928b07068e0bac5dd8af51771039e19e8011096e12ec07389a9097a365c618846508b61754378853310e512f6008800908ce12dc2f6912f172212f422d84d516b512f600485f10ae21a9c3c681a9034e2fb45ad858b0b1212a451c8b95012e1b0c1b68379164a096497040e798920cf425b84bb0022166c4d480e689770fa41f383e51735039e6cb845301ce222c2ea846521f2072c43787b4896f00443594467802216745c5833d0022002423385691b6e0fa434b85310826149c4d484b724ca43e43a584dd0a6512de004867114d631ac6014467867a0044004859b08b6119c0df81cb097612e48d685330f4215ac29489a9097a2d6a233c45b08ca0cf4008800910e6119c3d087a30d2a12dca0b828709f112de1f380090baa17c463f8b5a88cf166c004833d08ce21cc22d846507ce004425b85d50be229945ad44b7802226a2233c6970ad606f40e08c3523590cf60088d1c83b7222c2ea84650ad905ae45f938e810b0c7c4474011867a1be400880090b3a167c5cc816b03b6021451e84670d9a17c45328b6508b61292233c6950d2e4ca2042c59f1742166c2c18bc5010a19b48d682690d9902162cf8ba10b3a2e643c681a9034e2e74233808516c9119e5d086a708b6476c2b48b2b0d2e0de436686c30be237d20edc0110b3e05ac5d089b1136616745cc80090d4e1e342cd81a9034e12dc2f885ed225e2e743848b650b3236a45f68bc909b2194423389e9189a03340ed47098ae2116c2c584a9147a025c361836d06f22cac381c171146e13fc5b746c3a4c2462225bc571067a1be4004816b0da200442cf8ba10b3a2e64353878d0d9a1a5434b84b716ca116c8f4858b0ade28dc5598a3d037e2cac8f18379173a462446888cb0f0a20d440e8b0b03562a4a25bc00902d60cf437c86cd0ae211cc2cc8da907ee16742cf80111732002434b86951ace119c349816b174226c44d9833d0df2166c5e487090cda12ec5ce84d90ca227a462681db83b620420b5c59d0b3e00445cc80090b361d0c25b87030b1a16245b286c317da05ac87c84bf0396033465a91ad2342006c62890f108f505ae2cf859d173216245b28bed001212dc3a189b11366365c9d086970ade05ac50290df08f51b0e2cf80110b3a2e6400484b70e0616245b286c30bda44bc5d846c38b3a167c0088b9900120cf437c84b70e06157c2c48b650b1a28f43a190df0c720d9c59586c315ba0dd4696848b1a851b0e2ce859f173211943a189b11366002436193a10baa16742cf8b990b362f2463f932b0c221a1c2628b9d019a) (ReplayFast.packedGroup 6 0x44d4403883d10121fb4414916d04c609942f2803b0446004a04dc0791a56081c16c8ce6802718fc1a6834f0d1a0bac14f8013001603c4179817701360754195409b8136075c50741ed80f234ac172820682ef06c4429889502ee2bfc8e5865482ef1ef43dc832c80f3081c15d8c690a4a0ef41e08079199a32c412c8d511ada30bc31e84870bca479c97e803b23da20243a9875f0fda35cc050817506f20b8c16e8a0d08a2341a03cc36d047201e41a38ce7116603be04b825e80f3081c0f68ce705aa0efc1de81ed19ce4b646ab83e118d222cc01d92fd040e0aec29281e9177a0ec4683822303f22004404880721de1fb4423823f048a099413186410532082c17782ed0fbe01e407782b90d3235cc1788177036222541e2875b07090bc61c3809b07061d6c0eb9164853331a42928d0704460ef41df8a5883db081c15d8c690a4a07b414c8d0704460bac0fd85a910590a660f6820718d20f041dd8299113a0bc401d8037185e2fac07482e31ada0a2c6b9863f0cfa523a178c207057631a488e85e51ad90a6610382bb18d220a417885a90b62447400182a083db081c15d8c690a4a200441481ed0532341a0f6c2eb08aa000c0f6429990020a64178c82921de081c15d8245001e0b8c22982a0853318fc6b6420798d214941de83bf0782137410382991a560b0c1784299840e1374634825704ba33346178d6d256e43bc40091e7289e0b1c15f8d7318aa341a103c4dd18d20ef41dd8299185e00ec10382c705860afc6b98d2b1a0e315412b8ccd1ada1794a278809100a1fb489a84e3075e1d4c3bb848d0555138e6b68257199a31a401d8175033a4b14246c49b1ac10a6612c825d0919081e26e8c69077a0f041038347199a32c412c8d511ada30bc31e84870bca479c97e91ed10120de497742078532149463481e91a56095c12e8ccd185e35b497e91e722da2004103820b040a245c3e9420798d209746178d6d23ce200412b8ccd22da4bf429281e9077e24ec3e9820714910a661e083bf0a4a31a426e81e900260a5414c8aa309c634ac12b825d199a30bc6b6823d0bca479c40087ff04122922271c4dd01ee355c1dd83bf052a2aec3d383bd0f3e0f041b6834706e628046668ac1196247ec95d877a89bb0ef41df927519cd13563479164891b4c14695446d8bca2fc4a27446b877a0efc16a82b088a71a346b9445185d6339a1f9c48d09123b721a8c71f23690bee021933503124452155c63f0cb5013e0278c84835348dc962404f809e303c0d48d8719f6111c60441a9809e138a08ec5a50b4e01da07cc60b0c65013e02783f328e63592027c04f07e63592027c04f181206a415592d70956013c6048c45007606a415592d708e601142d3933f1b0e0f740f385a308964ccc66b8de500f6179431f82fb23ce0d4433e913b113a229487787ed048a027405080db02b24a8c03a9327009a1cf43e985530522047427680f911090d469998cd71bca18fc2f28c4500f6013c604803b03520aac96b84730bde169c99f8d8707ba079c2d285a30c664acc2e185c50bea182c06d8471196e027401480550fd2140c98387d30ffe13bc6da42fb80f6169c40488050fda44d404e913b01b619f495941a9988a06a46b292c3081d06a60278c09188a00ec2f581fd1012217c0d487ab0b4e0bec6f492ed1b6a141c2078dc9267e1c7c53d42fb8a1e0bea0d4c8c71bc9013e62284511bd217a42298d9f009e00ec0fe88090fda4ccc66b90eb1bc901fe06e81a2809f4ccc66b807b035217a4027803b03ce2f0c2d2859b0b4e0aac1128cb723aa361c1ee80dd08d611cc26a809d1bca1fa431f9239101a463c8c6807f0ffe1d7c3ac875523ce0a4433285fd06a111ae305933319ae168c2d3846b1bca00848a382612319114e225806b039a06ec2d380ed095646ba228c453009f16942d3804f00a21142229cc45199631143d281c308da367c9998cd700f6114c6b285f125da36d41f084d501de03dc26e446d88a611b46b244dd99ee012c6b5869905ba045c1b4839b0da9135601d81e70fb21fac2d9446d8896119e25590de88a716942d384410852303c03b8d8687e7169c21c84230876303c6c3933f18110bee9798db48557303c11385f283531a343458cf7264636d20d3c49f009202fa0b7d34d01ae4dc20aec575119d039e441887c81630f0433b87b480ef182420c401182de01da004c15d034e039c058800900221c7c8c240118b3e16840088b7d02ba069c073852f0a4e02c44d189a10b3a2dfc004846d25a217140d4879f07e61c6c95990c30d9a235c2c4921a835300440ae81a70b4211b496885c5288e2dec2cf8b7d01ce14b429380b10b3a2dfc004859b03521b343a18d950b121ed40e09108835300440d385a101ce167c2a48b7c834f00440ae93710b4202c42cf8b7d0b3a2dfc004859b21d20ff400b8049083a49a496485c50de206a48a982ab034e1ed43a186cd067e1b520d3c3150162004400487930b42069c1f9871d07aa2e045c18b3d0c42119c34042aba8522a1a0d4c01102ba02c48748017083a1714964926900124acc1f9868682bb02c40ae80110b4202c42cf8b7d001206a42a48b830d9a1b4c4b38b3d1b1a069c3c48a7109a906a62d0859f16fa1a5c349924481cf00446c78bf7267e187a058c0090bda17c42dc80110b0e4b44236401181ce)))) (q (q (ReplayFast.packedGroup 6 0x96c6e8829119aa01ec63e820f0076002c40487ed09260282005cc7d1ba2002c29281c7039606e40e083bf0776090ca278dd7044651e45788d168523003412b8d38841f37440068d39041e096e12e8c3e841f31f42f287a7041e002c1dd83bd001a34e40ba83af0f3e1de412d8dc50ea6071c0e581b903820efc24d91ed0cb6229c93a880b19e6513c15f8c551a2d090e12191e684b70ef41e0863f0c7a33546588d98841f05d41078c3f00160eec1de800d1a720ebc3bb8dd71ba217843a9849304ae31f466a82430c7e47b2121c00b077a0efc229420f801a097469c4209940628845148a18801b003463e40f3817a0682006c3bd00160efc93a8cf3001a004c02582090be2437c239820f1b8a4b8c1ff8dd1187e36642f2803b01e5083e1de800b077e49d467982c30ae2083c57487631ba1083e1b6820d8f4e1e7c3bf4209877a002c1df927519e60b0c1b687a70f3e375c1048dc50efa1d845744209841236b40808dd70bd20ef400583bf24ea33cc34682c306da1e9c3cf83c1140a37443bd8c3f0ebe2b1c01d829b041a253c5608aa7052a20044058aa519a908266eb83bd00160efc93a8cf305860db429281c70f4e1e7c3d683c10776137c29c82091b8a37443bd875f158e2b3456d8adf06e213841218a0b15c632c46b342098bd20db42b887611a6a1df45608aa7116e0814967400b8a4a071c0e581b903820aec0058cf325b636b41048dc5041e34e416a82dd18fa345c6eb82231a6a17a496788b6841f002c16c8cf28413002c679820905b234e2104c00b19e60034009820922263622104cc3f1ba208246eb800b19e60aec00680130ebe17840258d8918fa16f41fb83ff08e61a8c6cc4209801633cc15d800d00260ef41df92e30be21a6461f82b918fa006c1ff8dd104723662005cc7d00160aec104820f048734e466a8347001a004c29287a7077a1e7c6e8825f2222179431f92e30bde1dec6eb8dcb28f21a343af85f912e620ba107c20f048600ec61f4243801634e41048cd5068e00340098525038e1e9c0e5879f0372070412182e321be1dfc68b80bd09a9090e10780371802002c146814705cd083e6e281b90f3e002c69c820919aa0d1c15d8525038e1e9c1de81cb0382115468b82e31bae1df43b08b308413082401d8259187d08261e083bd196236646e8863d07be002c69c82bb001a004c29281e90bca4c2488e8dc5100a202c89a82091bae1a3445087f508e617e496e8dca84131794006801325c630fc24380f2801731f429281b90382071c0e582df1a2e088c17582e51bae17a40068013057607ec40090db1052334400582130bf2372c95f8154801b37441de800d1bae08246b58cf2841331f410490ef1002178c01f82432239082663e820f041233542f1803f04864474403884704b605d40cc819b1a7237141a393d084b7082466a85e3007e090c88e8805226a00346eb8a130ea6096c69c83470ec62bf48ba8dc51b5a2ecc6cc425b877a0eec5084243841e082466a803f001a375c2f181c7077a072c0dc81c107760aec16182bf1a72345c0cc8aef075e31546e2875303fa125466d420f8412335431f85e307b6149461f8499007a01ec63e824302ea4b143f487ed21de202495b9339041e4472121c20919aa30fc63e820d1a7201ec01e84990c7e178c1ed8525048643bc95b9339041e479c40488050fda44d495a420f83d20a4c14887ff041e1f4a121c3bd0776200444e911d05560aec3a983ae841b4ae416190ef1002479a104c209007e31f2104c2571a720f041de8cb11b3211fc0068dd70bc6096461f8c7d01e701f431e82c323ce47b4400880921e61fb422b80a10a9a0de495d8afd1b5900361de83c1091a143c6d692db19e6124463e829d1a72003466a8cb104b6366411c8c3e801b0a7469c8c7d007e123428b8dc50a1e36b408092db19e6124434685e307b614940f48bc1076218fc88e88011012201487788290ffe1fb489a85fb041a3344278800f01e60d3c121820904ba30fc24c92c5001a196a106c525038e072c0dc81c1041a0bac99c8d17187e0b7c502429d98fa00fc246850f1b5a4b6c67984910d1a1a9c2f183db0a4a07a43d383bd0f3e0f041b6875f227e1dec4008805105244d45548d991966335431f8347053a1ffc1068aaa89ab0bac5064491858e31f2246c48b18fa0ef41df8d330576114e163927519e511462d2923087e73bfc57343c584e2451a1c3d0ff022e04e48ee4383808630620adc7bd02b615f457942678cc608141c18266870b16e42e286d4870720dc17c429d8d1a0d1c14e42398bca08e21a6c5c30b960adc9cd432da6fe295a195cb5f27022dda179c10b18e50bc61f1847a85df12442478eca85db03dca4a429f97fa0b9a14cc48b07e5099608592bb05cd098e5b98a850c422a0a11fc49309163b1a11cc03b1b65082e2e185bb0c61081e2e485c10c6107e62dc841e83db0ea412f417783e251ba078d273269a4d9204dc32506fa1ab416840798dd60c3a029c5ef2309003601d81f9100243bc99c82630c7e179440291351052436c40581e9034644ec0e987bb00f2084c006805309aa1fd203cc5af0bfe0a7c44a80f10361004e1dd83bf076214945de8c69040e0aec03c8d2b04ae09741d483ab199a30bc6b692fd03da35cc04d801305be341a009c63f23ce20048778245100a) (ReplayFast.packedGroup 6 0x1c263c989b7089b0ed44e084ed089a26aa2b7c3e707d215bc6d485668db70f8c1f393ec8bb7268c26789bc8b430e3400a451d8b7e171c31a44f58fea1e22276c3e507d21b6c36e87ea89d30d8c1b281b30f2e0f5a144c28911f9139e1f183e501d23782272c25d041d12169e5890e88fb168428a850720250a8634882a088b3110c82b44538e1226aa227c6610cc6268c3ac89348187030c0608846881b243c2c789968817136447e43b3876614744299180881349fc8f8440783861ed2202c5eb26c5100e375830c854303dc1a382a1102e45d2176c4d322890276a1288a2802b05941b1400f801e0f9400a8055884610e484440159156009c2df85c7003e230a007c47d1156009c1ec83e3003e0f941f383e920a641748338f2900aa114c00784e509ce0054763803b00fa0bb488e84031012113c3f68df301390bb61f182ec880700ec0f384ed223a103494740159156009c00f8bfe801f11f41f18f2900aa114c0f383e920ce0f9c82e83e520a622ac01883d920e6179431e800f002a000401d8ec7140a04d429b8409080a1f8c43b886b09ea100c22c44058d161a44202401587c63ca483985e508fa015422983d907ca414c1f3905d07d2419c007863d115600c400a911d00fa20047638a05026a14dc20488bd0eca1a2c202cfcf05ba41d2007c63d0bca003c00184e9223a22f4400840521e6116200ac1e70816101c20180150fa621e440085da8817079c22c848510da21a4205880b10ea176e62c84f4890b0054436845888130f8c1f29053080a1024300899f1f161d648e84453857622ac1f18883028e40b41648ff680ab0f8c79488ab090a015415f891e80ab0f8c794805505db1794839405587c60bb483a8485051a3ca41f29053115616fc2e3894f1fee0154229892280ab3ca47c58ff3101e0152176c3e3090a0a3479488ab0b7e171c2f482c7129e3fdc17681fb04623fcc229907085db0fa41f190670d220a3445585bf0b8e2004403882911520bb42ed82eb20e2114c7c544ed83ce255a242c3e31e523f3c242907509da0b3449244ed87c60f641f2905307ce41741f490671e523f3c24290750d1617a40f385d10062231415a82b718e60d1451b8945128e102420584ed10363ec412c8ec712af00ec03e9228918b0fa41f190670d1622ac013801f05aa3fdc46292cb00762ffc76348c58b7e0f8c2e386f90dfa18d48384485890a11f2461cbfb00e922f60f385e50c7a4a3c88e44858ba200c42df83e3003e0f9c16e8a050daa045c242858f131d1f5603a88aa8ecb079c1f483e320ce0f9c82e83d90d221ffc31e907280ab0154300821305d20bac8668fce88fb007c01388ab08fa01d2240c5eb263d11f61f183e508fa3ca42118f3288fb230c2df85c7129e231423e86330c6a0a243b289810faa22f4285892b11560f8c1f383231a6603a424048bd87ca0fa421190848fab0f944b883e320a622f47f9828123a111f6462847d12ae10b43ea4957918a0f8c4ab8923a0e208c44914957884611f61f183e507ce0fa48419053210a422423e85eb007e142c11892a4929f051c45548c587c60f9488f8ff691870f8c1f2906f0846421a299c5331fed1a3e14289808d031a3c34044859db6230c82e84871d8d120624088c520ba1214763493b9f7e0b1c80d492591560f8c48fc1471fed230e23f88c2922f0a0c03a48f3806e17945f881fc918b11f424b8ece9187126476748bd924a100c48f48ab87c60f94963488f9f2e089479f4885846608b477648838062007c2c3487d84fe474414d486f8cc61984423c9310eb2262a422c7a10f2e1cba41ec7c527e920be1d1820e905b1e843bd482b80ea37823c6c5890f1920461f283e7278520361f383e919751fd61f283e70d451d6e13e875a874350cc11983a08fd7257463989b28fbf31cc4ab42f187ce0bc23ecc1b307ad1f561f183e92152427c28590708f2727043df89bc8f233a8c714876328410e9e0ee83a723451d6e13d875a8f1b0f9c1f490e48f1313344d1477d921e160c4d547658dd24e2a3adc27f0eb225ec4c284d311e51d6633c83e507ce035c2634755a13a41bc28790ac8e130fa42a3854113821c1e29189b28d87059c93746b38afe15cc4dc46a38cda12fa34fc2a300f11a561678f0289f71a7c27d469383b24a1a347c37f04111a061048a21259919de2c18a2e8cb72a6c2a38a8a8ca7006c00c818d02e5190629190e723c1158e3da8563092118be36487308c430c4430fc6110dea4ba22ffc335237d17f62c484708bf7024423845f5859a0b2482245f38f8a1cca2abc5570b2904b609685528bbb1ea43cd87328b6f41f42ee8f2f0bb23cb22d9c6bf0d8a17522d8c5952641033e1e080cf0122073a2d7c381163516a63e48d028b433fd42848ffe8b0f067408b4569891615a22b5c8c7007a49722b4c47920c1154e37485388a67122c80c452f868e286c1224529a1ce448a291c1290dd2152429c450386422aea27bc7c5192d13c68fc928289df049c9af44e38dea148a26fc557021513761bb828f24ee4a4c93644d58c5a0e7a248c69b0a0112362e285bd0c5d11562af81890b25114e0a3919f239e18d21d8c5f10da90d3e15d8aa0853b448c8f0854a85371baca3e42918db61514a32425b8cb643848ba42438cda1054262420f8f9a2ad2006c5bb0b961b52005c00d1a72)) (q (ReplayFast.packedGroup 6 0x42fc00e90e9017a12bc0ce881283b719b43e580cd039607142d386e90a4652443da84b903b600742e0919b21d2156425284f883b7003c0c080d501a2481a0c0c00f0cda1f2c06a80d10396169c0c086e90a461a6c0ed83f709ee09a405d8c1889ef00bc28043f78302169c33687cb0396148c34d86e9019a034490683f7132a09a600787cb0b4e072c33687b506820cfc343840b217e13dc1d7864b04bd076e00781c50302524420985a70cda1f2c0e585230d361ba43da8549037e0fa42ac874b03b642fc134949e87ef03440668181241a19b40e2949107ee12e423d43f78f961a1c31683f689eb0df4519444d84ae0daa205c00f0e921d3485f4181801e19b43e5833f0396169c0c086870e2e13d427b41818cda1f2c343800f08160604336833901aa0d0419f81cb0b4e1ca48b3862b0512107c22e844d0e9242fc27ac01d005e045a276c2c725951036222840c89cf11142158e70889b19b41d780d71962033412f849f094202eca31844d088a4b1a242c5150a1241a2227c5130a221414836444d875e113422784530412397c2888e6688a715dc2c18ba6889f28e40e9928d16822c145c38b8f15ae4a9c591444d9d2a10362158e848817060433680d501a2072c2d394a322ce18ac20f84bf0c9211ba0c0c00f07d206043a58747217e528a1f8c379159906060c0866d0f96072c2d387b50dce0a220e9c1d503a627621f7c1f303e21d3c1b543e9805e00741f2c33f022d0f8e0ea81d311e10a2633680d50503107c25f41818cda1f2c0e585a70302459c343418188ca116c33687cb06820cfc06687470e861d3c1d78687001e42fc9e9881282d70e74107402786820e9a007c00f09b605ac47e401f886a3fc2007c9bd12560fc40138289003e0f8c1f289710502257449a8205126a060400783e91346031c410883505fa1c1a1f1c07508a622ac0c0800f07c60f946f0872907dd0fc649583f100da23f21f8c287004e0a242e3821f0b7e0f8c1f2863312c20fc4102827d126d0fc69be8dcf086a3e221f7ce4d07cf108c72743d99c9e109c72c42f1885211048024289937a21f400741818512003c01385bf07c6171c00f83e50c66060414d91d104fa20aa144c00f04fe474414d8181830224ac18e895c833f3a2c2878e8083032604013801f122e16fc34785c70c660f8c1f28de082d70f941f384cf2786268a0aec7c527ed04862208fb481871a2c28792ca81031bac188403183c20cd43e4838f07ad003e00789970db6114c013801f0062152c3ea403180624c7401383e3003e0f94415403187ca0fa4094853d0f521e642df85c71af9003e00787f5276500b63a283992371003e4de82f10062003c016931d09cd00b6239802d003e02fc12c923d12d9003e04089c10ba216fc1f183e70d9a003c3558651213611d4840400f801e11cc01883e507ce0fa44ba8a370b2e0bc40cf84cb134a12fc3d182592509003e04089c10ba216fc00786cd0242030c4e2412188e610342bf844d1225003e1f183e7119a097491d845307ca0fa453d800e81ef09743c040c38d564f1a040c0c30fea26741438080818726b41f283e70996102a040c4cd11f100c64d580c3030217442df82890d9a0d144e08031004e00b42e683d907c6171c1f283e707d21aac2bf8121057205743ad8255044202044e081810186174435584730b7e0a2436680f70b310576276815c81ef0f8c1f3819b01ed05763dc845327122574468831f02d503de76f8ed720ca121c7664081a132429483d908f1fba3edc7ce869101ee0fbc1f886010c860202090c0c3030215fc4e086ab0ba216fc14486cd07c604841f6907a824304841f283e918e6030c0c0857f13821aac23987b90512114c01885990ade05744c093891366234445f9097065224aa0aec79702b9048606181810afe270435585d10b7e0a2436683e307ce048484c907b08fe42d2090c0c308e60a242c840c38242030c48741218242265a0aec12728ae0cd4887412187c60f9c05e84a881cf0484073815c889b15c436186b283030a244e240c3851227140ba877d135617442df82890d9a0564061873b13821ee41bc86ab14fa1d9c46987fb11a221ec22981750062007c08b920b0a3206048e682bb03a61d6c4c0833b08a611340a4800e889b00f423983e5089a4b5479b444da3a21474a1440c38512030c39d844d1335030e144840d01851136144844d081b10342c28581135d10364cd8583131d030e14489c107ca0fa4226899b131e1ee41bc86ab0ece232c46a881d10aa46043ad898112620a0c14288f713322474061886f202a1f7c206444d93820bc40ac8175005a007c04b80bf050626043e0837115e5103614489c11336263c4c887b90d56167c44842899382114c206828912560a1c141898103aa0dc419484ed137a188c9a5428985120fa4488890e881b0a243c68997051220340df83e507ce13043c488fc881726749e184d911f10a264db840d0816265c14489c10f821fd44d1844d0cce09fc49a4289932e260427a8288881b102c4e0847302be0d141f183e7094a12a42b8840d0b1e025c34787c1090a2bca205c9bd081626dc3c983b51382167439e84ed1356113c44a88490cc2176a090c4e1024119861f183e507ce0fa44f384a5136615c4467440b8cc2265c20589bc8cc320444d1899704fa1c243308667126d) (q (ReplayFast.packedGroup 6 0x257a08fc17703e607bc2e4828f040a3b8c1678f6f227a3dac11981471c3d046e0bf815b00a20e9c1a9817703e607bc2e4811b11d217fc476828f040a3b8c1678f6f227a0a547b5411b82ee0144130815b02fe07743e4912906a648d408d85ff09b2255208dc00f02ee03042e985c90b82173c015815b00a20e9c18a828f04ce0694494828f02ee0ee40f981e503de07c4102901519363d347718f671042209411e823b069207dc0fa83df106a06c417c811f02361b8436f9170834b05dc060815b00a20e9c18a81a50696081480a883705ed0d2e107892e84cf1b74133800906ed099e0bb873d0696099c49343778dba1efc0bb86630772226441d8827035616821a9c17711d6252c0ad805102fe07743e48261246a0bd626c893e82ff05dc130828a80a307cc0f8815b236e01440bf896b07c6243214ac623041e23fa0bfc97f03e607c40ad91b70dc601420bcc74d12a503be412882303620bd43ca405181de256c0bc817703e607c40ad91b712d608ec347817f047a23943a981e503de24a41028f631dce3e1414b8295051e17944a480511c4603a49e988fb12ce11cc4bf84b1063a03163328dee80a317940bb820503ca08cc01b911d100220143e987ff226a031402886650dc2195480a88270c0505fe0bb81ef1d5e0466102892881df07c42ff897f121a05fc47d828713761f0c0778119132a07cc0f8815b236e25ac92d8581135105fe2ff897f121a04640f880db06ed04660f981ef09c626c42cf81d503e2056c8db896b02b205dc12f8097016e23ec060811910a651a41e387c1062a100c4df411982b605dc1dc81f303de1fec0d8817f02320c4c2b8923a82f305e40f981f102b646dc4b5890d06a60f8e1ba896712910d4e0f781f10ece3d420bcc97f0aa205e41b8890c82f315440bb826103de07c47a88ef9121a24a40ac81d50efa088c1138e33078e214c42587fb107e05e41a9828b07c626ec3c580e9132a4fcc2498eb282f307c4143825f012e165c0bc89008b2f07c4012801d0efa01d4719455183e607c40ad91b712d505e60ac817885db07bc23c84751e423e141769033044e4b5c82642ed85da39b227cd02b091640fa1f7c5c10b9218ca176c1ef249d0a7e19181130e8d056e0ad81f104be243405e80b309f1056e14f815b02ea24144e1897f12d60bb42c189a887c705dc13081f12622097a176c7bd02b207c40778af282b7270c0f981f106c605940ad890c82f700f4962415b82ee0a7c0f981f106c605940ad85970f121da410283ef06fe0e044be857d02f6097c1f783450b8207bc0f88ef31eba3e6c2a88f9522ea43bc400911116123e3a0bdc3ef053e0dfc4be857d070207c43af825f05da05ec1f18287016e260c328897685db0fbc1a285d303e600bc0f781f11dc23d347ac8f5f0bca4b8c7a9803f15fa14047ab417b853e07c412f83ef068a07bc0bd8eef1dea4b8c77485e30aa23bac23f917512ee230487793ed113a0bb44784551801e174c2e085cf0b9215420bdc00f0c7e07c412f809707de0d142e981f30b82173c0f785c90bca05ec7b48f6f25c63d94584880121de45d47b38551894200aa0bdc3ef053e25f40f981f106c6055c1b28737068a1a442a888890ffa05ea348c691261e2bf23b4c95306fe240a2cbc91906fe24020adc29f02ee056c2cb82050ed1056e0f981f106c605943c483ef12a625640ad89028b2f0a7c2cb876983e607c41b1816507de2464493890102b703bc0ad4597853e0d141f781f303e20d9439b836302ca07bc7a8815702ee17042cb890712161ef418e83c910a6212c4268849103a22d406387931f021da48f988c108fe097c8888f7e8f2715d4484459787de165c2c1857d134d165e14f83ef03e607c41b1825f012e055c2cb897d0f7a51d22cbc1ef1f020a7c1f781f303e20d8c0b2825f0f26025c0ab817f07c602dc2cb4793812e056c0f881f306c606fc1b287a302ee1fdc40e8881018e215c4bc844b21f11e361478f628f1307cc0f781f106ca0d8c3d09372861b0c341858799036b06d41eb45ff83e607bc2ff477d83de07c47a882251df1168626c891a86ef4f4c12f429f93861df41bb8949041e0a7a1bbc1f303e20ddc1c0896b0b4224323bec92903de0a144dd8767041e26fc10386231f051d9e494817703e607bc10285ff12b51d968318f748eb708a4776429f83e60cec4b3829e8eb30cc43a6c1f303de46fa3a3c915063a24e2384c12929211c1e3e386868dc724341b8896a82ef24cc13e81768db74c6431289c682ef24cc13f85c10b9218cc0bb93a50b820074874946d1bc11b0e0f783a18742380c6fc46b39d5a3aa41128dfc8d57071413c417781ae19e40bb40e78dc6039a347c0971025199e0f981f1072e0052330c0bd1025190e059825e8bb73e1c79182251cdd0fbe0b883ee8ba3116c93245cd8ce609e22e3c00f03be0444903929b014a03b22dfc00f283e45ea2cec7a10f320e243ec836686d70ab41b5456f8a4e47e228ec7110e361ed228cc08924190fde3d4879b0e5509a637386168303003c06a80d1030209a42e9920684d3076c13483f689ef011403a44e78f7a48841e443f78cda1f2c343800f0cda033406a81cb0b4e1c5c39491670c5618b420f84bf0c9200ac85f8d79003a43c4144d2c7086e139a134c00f03b6060433687cb0d0e18ac316828908ba) (ReplayFast.packedGroup 6 0x3e00785b289ab003c26a4383801e0e0a242c00f111511ae0078cae8023003c0084407801e4902201c00f283d0e7e007839e87d3003ca3843e3801e48521efc00f217d0f2600794108787003c51543b9801e2d1a1bbc00f26790dae0078d9686a7003c46b434b801e4a620b0c00f02c10c66007929a854b003c15242fd801e481a17cc00f23290bb60079242852f003c92a4207801e48420f2c00f11b9076e00791c082f3003c3c14159801e45aa095c00f2299037e007812a818b003c86a4099801e435a019c00f006500be00785d4803b007406282e9005602641e880df005e0fa404c402f818a026417c802b075a0ea40bc802b03b20f4418a852506da05dc13085d3005e24f44a687bd0792213c4258835103a0bf40638943128204a4291850102ce056444d4179805603141d6866705f207cc0f789a912d6270c14786b11edd05666df81db0515031604c80c50672256a00ec02b0ba600bc2e0801d197d03be34684ec818b00ac04c83d1018a037e16f8342818b0314015809907a205dc130828b03de07cc09383130f321ea434385c10b9218d2062c1ef0056097417c80db050e081c062875901be0bb43618ea30bca00ec31f85d303e617040f78493247232e43a987ef0fda1b3c45388091be2479c7b582c71f41037e0a38098818b0a1c10382f903de1b6c778409981be0be40f780991dca0c6401580c501de0ca40bc839d0e9a24e2077cae70eb2258a062c0df05f207bc04c8ee506320c9c3a689628133037c01582f90ba607cc01785c103de00740ac809906323d84077802b05f207bc06f815901320c647bd85e503e23d3c31f825d1d5a07cc7b0817704c2479c400880521de44d495b8297018a07941458207073a3de4311894a83cb07bc0f88f4f0cfa124c89d40c580560db40bb81e515ce23fc473839d0ffe03144c3431980560c64190831d15ce0e744c3415981be00ac12e82f903e607bc0f880db050e081c0ac82311d623dac7ad8f9f0076124c15f85e5223a4abc65c415981b607bc7568f7b02b20d2a04cc74d01be0be401585d303e617040f7896301320a141ce83a512be081c49c86cf0c463dac1638327204902660bb88ed01be258c015825d05f20db413085d303e617040f7895305160ca40eb83c70f823d847568f7b1bde213c04c878f0cbe22fc15d82c71efa1c1436786190e0d037e0f981ef0806037c4ad40998bca00ec015893923ce0eac1d4839d0722202440289651206254c4a887ed226a4604425883f244a026406d8287197219444af409982ee0984476828b013219f489d415983de07cc7b08ee50056174c01785c1003a1fb440491e701df0b1c65f8f7c81bf00ac12e82f903e607bc0f880df01de3b947b08f4f1d5a3dec01d81590fd21fb4877880906a50d2e0f78ee5007607c47a78159892632e2077c0df06320c74077828312fd03be01588eb073a23c206fc34b01b600ac12e82f9004a07bc00e80df1d4e08bc03a8dfa81bf05dc06080db01ba037c18c82f9004a07bc00e815901de01d47164159804a07bc0f8801d00ea3872077c49300120be40bb802503de007407780751c0903be31f83b9007617948f391ef1002202440290ef0fda44d495b92c50cae1cec0ac86630f76405440f80ef10810d2e06d8025003a01d41a54353a56e0a3c8f3434b80560be40f7825d1d5a03747104349a1d2378217cc02b05f20f444bf834905f20d2c01583d102ee098414581ef03e617042e4812705360c4c3cc87a91af90d2e1a481ef03e6049c18987a90db20a1c14d84e305f20c54015836d004a172420f8c3b148e1f041e4884f117e189c385854513610d260bb820512b50be60bb820505ef1d344ad42f584ba00aa176c1ef03e20a7ea0a94271c0d0a561158efa80a3014425442918a4a321c1158c6084cf3d3c1138fa88383070420342438a26121211ec3c30d0108ee3df82908237046c71541f782d20daa0fac3330d3d077606a8242834f02240d341b181fe11aa0d2c00f04c205dc8e9417f8afa4e0a0adc3ad2469047e3dc9360823708bca1641198b02510a070c36f14510146257858b08e100ae007815b00a204640d887c701c2174c2e085cf0b9207c412f912900562654494811b22220bb427c411b801e04640ad8051125206c44ca85d30b9217042e787c7225200ac07082ed01c240fc2e0801d21e236ea08cc11b0232056c028817f074e1544070817703e607bc496833b1296069408f895e834b17fc0bf411982fe17fc4ad805102b605fc3e481b1034a515c17a855101c205dc0f981ef051e04647b141a58aa201440ad817f074e03840bb81f303de23a419d85ff11d623b408fc2050f19038608d80e0819b033487c411b83e2190c02840e19252047c4bf81f303de038418a91bf053e0142070c11b03ae05dc06081f1034a256c102825f012e077403680e083bb075c3f887f3103a21443f28787079d06962a8836f034906c63308050834b1d644a4411b801e047c2a8815b02361f1c02881770ba617042e785c911e20dbc4758661225200ac47481a5040a1d6447641a591ea07cc0f781a5068e3db423c8f66834b23d40f781f11eaa11e47ae411f850a046e0bf811b02ee07cc0f8815b236e23bc4b7805103ba1f24130923509b225a208dc15b00a205fc3e4945702b601440bf83a706a6046c496811f0bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c96181491a1610a45f1470b84062d9c0e681c90f3a06ec0e187ab0e5e345c8de84250bde342a1aac1e904ae33242588ce10a3e34a407f85870b46169461b8d150576026c02792c3140a342c692835518511b7e9d691468b0f07a42588ce10576026c027840f01fe2814614454381fe161a28fc1e9096233840e487ab0a3e4e6410183112199147e2f681e90962338434c81f30576026c02787b30f4a07243ce81c30f56322c8668d6b06220da431c86d50bfe093c00744b183d212c416282c3192a318c0a5851f1902051c5e9811d086631c228fc09b009e303c207814b183e3204971843d18d912c6146854303d2147c2588c630136013c645851f09623254371825d25e631ec284814717a61b2421f8c6c8d932f4c60f809b009e07340dd85a725ba127408e80ed18ea31c406e89de89630b1c04d804f19160aec0ce81e91a52052c6ed828d028e1b0412e8c530d92026c0278c8b0ea637dc25892dd087e35da258c5e50136013c21f8d77093a04746d584b11b25147e207809b009e322c146851f04ba1b7a371c1e90d9d150e371854318cd1b8e0f48d050dc6052c69d809b009e303c2078c2d25c610f469746e383d234142cec2bb0e4230e492544b1896631721aac50f22310af660d8d770852364a0f4c2bb0136013c0f482bd06aa03fc2588c950596319c0ce86e30292045c025859c8dc70af404d804f096232541658c67033a0d5407f831505761b8a258c2bd06aa03fc04d804f03d20c5415d82cd059226346a4819d09621b8e0e481bb0e7912c604d804f033a052408b8c1b009610a46bb43558dc61c2c68042bd83d24e6418a87ab03920af4188860b272617b41878699005e026c02787a50386322c92b8d6a83d30c543d581c904060c440f482bb0136013c3ce85a325e60af437187470e5a0474961874d059a0b246e18d011b2635dc6a483e101fe49d430085eb033a0ad41aa85950b2637dc3448cdd0ea611cc258474d857a1b8c04d804f25e60aec63d8c9518be31b416580ff24ea143c6338a05068a0d5460f8c5b223232423a3d1c5062a1eac0e4820306220af43ce872f062a1eac0e4820306220af437182bb0e8e325462f82cb24ea1d3463347598086045a3a6c38b14b51d1e18a82bb0136013c0e481bb059a0b246808d4901fe067439ec1170086055215ec3150136013c8668c8b1572317c15e8c668e6f106c5fa44218b4a169c210470b859a317a371c2c1057e3252210c6090841186e30d8c050852357a36dc42b085e30122a1c5431a920b0c68046c98f4a070c1e8844d889a0eba360cc1b058e2f7a30dc433084a2fba2cec61b17a6166e2148c6c8a0b111c21685051809155647185a50b4e357c6a7844925ca2fba28fc40f0a3d150e16382cf19c91486211842f17dd12c631f84b08a3f097460f450599f6360a23bc25704f1101620285eb24324dba147c3291985026e147809b08ee15c43d2879d23921dfa270c27f043513763608b7a851f348c14744b599de12cc67643b58882303a147c79d0f4a15c43bc809b81360ed41478b94876b168c22983b50aea29121dac5a308a628fa147c09b1472168c5ae415f8e3e4712079c5451711026e07983a901e60eb497980f30332026c0af857509c22ba41d18c3d081e0a3c68a83b5029636c21dac5a51742150c2898bad0e42370a147cb4f06462a720afc09b01e611dc2b881bb0b4602f493c83a907460eb45708b4902be0c8c54a415f8b462b845d386b125e6057c14785051a2a30f46e18721081d0a3e0e681c90376070c1478c291a2e34a438f840e851f168c5708b2d0672052c93a8b0d051e33d20afc5a50b4642ec3688d290296376a04dc5a3171603cc04d83ad1729026e079836d08ee15c42d281bb0b36169c3a9873916f62e2405e927907520e8c5928ad916824bcc1da815f0f7a167426e8b070136080c8ea85210d920bfc37084b516a6103c30d82c70db6263225ac51b0966147c25a88970aa914861da81c90b361eac68a830f16ce0a3425a852125222192370ccf10a3633b204dc1c90f560c4c1468865108620c404d829b17251b2610182ff0d924e6236fcc53058e3092364c14b19021b2436dc7210da116761918a8a81e711dc2b881bb038603ca270c5a50b462e845d384e1172911de3d2859d0f3a15c43bf84768b3b16741d6847689a72d542698b6c8d931b246ed46cf96c6320223bc4770b461a063408b688d930b1c67a468196e215d45ad44978d022b4a23bc49708ed126e345868d1ab64c8c6754477891e11dc6d344978b46169c8ab9325092e35c424d8c32892f125424b8c4e8b3b168c2ce8a39145e15cc51f459d8b4647f408c8b5a87f30c441898331056d0e4e34f872e85230fe4148432f8a4a34fc1138c64836b0cbc2ce8393061e1e5c0da46c38f9a06d403c46c189a62e4234fc6c90d8200ba348d34d24e51a3e30285ef26161072340cad10af22b82333c01d125119963a193528cc31ba4397465f803a248232ac721249519462f686d48c87019492446238f2e1e8c20586868c070adc77f45ff840646a43059398815b035401940a5814a02b406245d5a69a130c9b845d389a6272a2e7c27f1961171e74c843b20e516ce713843b1f1516862e4860b0c1201a4019459f8c5a102c24281728b2f1d0c3bd45518f521e6c39644f9821a171a276c60d270d) (ReplayFast.packedGroup 6 0x38c0e747e180ae4dea3efc7c502561de23ecc4850f5d026604c85368fab1eb43cf872e8fa71ba49c647c982da2b9a2cfc3310b3d1f0e1ab835d04bd1ef628482b48b3f238414d86070c6900960118025004218ac2cf47bb899e28d23dacad5099e2b923d9c683274d1ebe32484708f571d8c32c425b8c7e096a3d2c2050f7a0c7411bc237079d1e765c284d113e115b6242856c813b17843ae809d10c51e563a181728f2718d4a438521077a09523c7c3bd081607fa0b6c54515b902560088463012905a60b6816900651e3639786e505691e2e4e584d1150d1e267338429206d1cde0238135028218e439b80bf030a01623c3c09108dd1e0e18c80ec8efb0efc09381ce8ed34b840854767821e04540d2474d8876457a3a3cc3b28c5132654c84cf139630ec543438988ca1d2c26484c6836b0a8c1c481b48e7b46cc25447378cce18e402382fd017d1cd617181548e1717ac9b746e3834a09e2031c06300be073a370cde704bd1b7e9b284fe8db7161c0c281ce8d9f1ba42a4872e8d93023c0e746c18bca07ea321ca5b14922b9c18f8a4c809f013c32144ed809e13b22dfc04f0b7d1476027851c8d73013ca4240cf809e033a2b1c04f0ac5124602784908d27013c3494387809e0e1a34dc04f220d04fe027813e8163013c05842fb809e0bea32ac04f1b810fa602783e88c73013c9d7461b809e1a6a2d3c04f2359169602793dc8b47013c7d9459d809e46c22cdc04f2915161e02793348aab013c88a4521809e4caa28fc04f22f5146e02787348a13013c9174505809e4a1a082c04f02090a5e027829680b3013c02c4277809e09da25ac04f0fc105e602781788967013c8b34159809e056224dc04f2215103e02787e68803013c88243b5809e440a15ec04f21fd07fe02787b4839f013c0e7415f873e1cba08ec04f0c861072027c04f0aaa013c08e85a7267e108c21b81491b05027e33f913a81370ca45a2404f813e057c04d804f03fe128c24e82bd0a12320215ec15f023a4afc660409f82be027c08e879d0b4a1eac2a592bf02a61cb20ffc15f24a204720afc11d02be05246af41cd850e46ba0e4c4a92185070e8f3803b25a506ee2e285bd0c65057e29f81cd0b4e047499f842b1a9d027e08e85a50b4e4bb40dd8d5b013e30cc30d8d5503864cfc6a7815f0a3612cc5be415f838606ec0af8d5e838706ec08e81c31a16303c9cc822b19f6353c04f8c331ae2186c6aa87af0f3a169c34384b30cfe2a220e1c1470239027e97681bb1ab604740e485a50f56169c0e18d5f081e4cfc2f68d4f0a36027c31c8147061e33ac685919f194e0bac585409f8376357c9768d5b0b4e047499f8d4f0a36027c2d28add0136013c2d186c7195907360e68c0e8387057c20741bb907204760ff85a5023a147c2a58d230e3e15545f7411d88020c540e481bb02aa100418a879d0f5604740e18cc714f64b0c396411d83fe2e3408e858683ff147c1da84010b3608bc01b8315013e1e742d287ab0a961be4396811d25e64b0c15e85e903fe201c454849b0d7214842148bda8937126c34584291afd0ed625a85051a46057c60783b50b39142604f85091ba9166e5e98655181e0474961859b18e119565e986190136013c2078c1f197a1952200c51f0296100232ac44118d9186e04d804f0b46169c625459d888e2fba290c5211a9d161e2908bf48aab10e4607451f896a1412284cc4104723672282c5090a0a303a284c11d0db6360a25ac445198204742158bf4896309ac12f442189464af2200cbe3080204749618d0d0852342a200c09b009e303c2078c29197a110468543558d161ad20f4c5c50da5027e1aa814b013d070e2d285a717ae16e45b5409f813e026c02781e9033a147c15d8401096a070c07f8a05022e005c21085a50b4e10fc39b44219866353c210840e8387147c0f481c30962317c22286c0896b027c04d804f033a12c415d804b197a045c07f8c2519da04742074401813e026c02781e9033a147c97981c309620aec2d285a70802186c997804b022e03fc6808cf10dc212d42848b788a3f07a404f84b10576026c0278cf5033a03fc50281171882005c025840f0842186c6c141e9828e0d520e6c43d0aa9070e04f809b1916013a04fc355028e027c1aa84b10576026c02781c317be1a6407f8a05179a195420741c3838607341aa84b10576026c027840f029633d49cf8c40839b070c2248c0e8387027c2ce8354813f0d5425882bb0136013c0e68c951a0203fc0f48ddb0a3e281462981471836070c2c3811702ea10fc6bb92dd1bee11cc2f280dd013d161e00b804b08420af20e1c1cd192a147c2588d0106aa0aec3d281c3044a161c662451f8962340407f82bb0136013c2078a0518a507a60a58354839b0d540f481cd029634ea0e6c355028e147c28481e90d92026c02781cd0b4a06ec5f486cf1a5e047465e8d31185a03b428d80dd13c51b3e0f4843f17d11b262588ce501fe0aec04d804f081e281461641e98a3e0b3c0f48c6d0dc60d5421f814717a5161e17f919d194249d20f4c2cf06aa07a404d804f197a307c0a386cf081e1424364451fa5e631ec6e182cf1a6d0d560f4851f1a520d5468282cf18c50d560f482bb0f5612c467081c90b0e0c4493a834506a9161e0f4809b009e147c0ce84b119c203fc2c382bb0406182c5b386df04fe)) (q (ReplayFast.packedGroup 6 0x267679882c51e0113d627a8b3b0702288a27ac37b09e9266e50f8a26933316249984997a2ee13b2483c9070951065e2e7825e831b065c0c681ce932b1eb43cf872a93230adc9ce865492af00cc081c10312ad263e25284c50bf52636335861693171eb43cf87329313425489948e9820e040c47482b2930f1914237481ba6520eba396c7c50e591916322881a930b165425749838f5e4a542cd4981a5ca4ba433a80cc92ff166c10f497d898212fc94181b7038a3b424bdc35d26020ae24bcc3ab02b90a9637582a48e7b170c2dd85cb0e791bce379920292ef170c2dd863289a7134c4ee497582ca25324b9c7a10f2e1caa4b7c96f196125c67008bbf196125be5df933092db142c85047bb8f7629022e9ca990ba62a1a4b5c36b09891a46886810b0d211e3e3e5878e813f176404f43f9824e0fe21f4c1d907d10aae2f282aa92731a8449c487b80924d5a361c7bf10f50e263388388866f0cdc36148db8942236a3c3c6a10f0d17fe10185fe92d3184c0ff43b38afa0eca27ec10909f9259637a9354854b4e4c15243c380560f0a2bfc57f148921a62c28a3888eb122c23a900a8d4b20942cc86a510d200ba4acc96512b121f6333887c851f0a3c57c83211685258e19888e09197232c254496192c2258c1be837f1411037e187939301bd224644881ef06152596244848f1ff9258e5658381144925865228b4f06f62ba242bc857169d0f8e9c983e292bf10cc7f8495d9ff2400c2148e56901b20347f5495b951e50c453b47f587561fd24acd01f09163fe24abc107039d13567f084231fc503d607a923722890e4e31587cb09aa0e4a079c0f317252556015831892a7393424c8e5a92a3254452f837f06e229ca4a8c9ff15ee27da2c2c5810b0a2e523dcc7b90d5a1c122d7ca9d13fa0dfc53c43f187e22b0a070c0e10b5d21f60ed887c929f100c8dc494d811e09524a5ce8d1cf12526242894783b607fa4a2c42f1fe1250e3a1845188a207fa4a0c403096524fe3e3877e927b19bc307493986b20aca49bc063228d24d623c8e7289f3039427c49338b4e492a498c32306522b9a496c40323721c7c005849a92571d148dc49298f461dfa447d4530efd22169df8885111d249e7338447208508a6493822f04523b9a493ce0d0446388a492c925124e3c7c1178e6a924f08c411a8e0c924b3fac78482331c95240e4818f091dce08ac78f4903920608c41118f82820b041428048bd917a1114217903692471df49a291be923b149448e822904462f3a490c42f1e49247e71282231c1d24762928be1044a318248dd15f1c9918869a68620922f3c3c80b82331ca9245611782231c4d244e334866b0d3e1542487c6f50a952436101821b0bff14942ff490b886e004a39cc6ad0e72139a484c4ed10a9241e343912f252924163e586830e2e1e3a348c69109c50bb61b3825305d9240e7b882271fd523fe01581a10086101a3c3c361020e0ae2008c0110f0d23f672b901d04663c42063c205018d20ee151883a91f72da45ad8577145d116653c8a9b14de27f43e0925a80ab116402a9053085a41c222cc4370856116247cc03f1d5123de21b912091eb3dcc78582271ff523c611582311dd123be1118fa091db19bca2248eb873e1e3a474c3bd039d140e52d850291cf00ac007877a91cb011c2c348e38f3e1ec434348dd91aa111c21d8ffa91af1e6494548d59c9a234e21c8e5891a311e476948cf90721cb2366c5b90b8a1b32465c4710abe12ba462c091002211c2461c04707912306460843b088a3ec2460ce35086e38e245ece610856399a45dc8bb0e0922d62b0859491574c2c96448a3857a00ca44dc64b077e00bc41085092735190e79f82351c25140e3218ae70652140a44cc6a105cd225e21f84332235225687c937091232084187488b9042483a444d4972591220e4108312910314c40ff487d8c9e00ba39dca6f0e762a7243dc7b9175521e62f385eb280e3d2a43bd28d08a62e2a43ac11506ed1bc63d4879b0e5d103e1de81ff081e1bc22e3c5c7088a10dc73e486f888a10dc726435b86b61584329486d8e9e4d3a435d33b26f23cd2434c4a9095e11842ca48658c36468222fc45f21f1215e56586ad169914a6294910c90ab013c20f485180520362423c0630431210e3d083590625021636e80848eeb1dbc3ba4841809e106a41fc7c50b3520ee198920e843f17fc10f46f18e9200ba228c4510de200ba41bc441086a414482d850d20a920ae0078550904f04148d047758eea07fa412c5990aae12a2411c4ed0839208637986ef005d207e3e2826102ee1c4c058800e903719240ff471d8e261c740ff48178a121b5a409c6a10ea120464088e610846397a408c42f087640a2407ce4b08763f82380ce3108763e8a37fc08b01b11bee37d8701209e1bfc82147018dfa1c04822480d88723f82051d091014639f42138e8882433ebc40681211c6d203621384291c751ff640687fd1cd520363fe842f20711ff621684471cc11fee7f584471c951fde09c8145039d1bee7f78feb0df63f9a0aec7f50f4205723fac6c70fe71f143bd47f18f421e5c3964195832a383c2238f2c832b10e421d8e16831706540c581ce8fdf076444d47eb81fe1ef23f4c39f02b11f9e78f84411c19053e0a6813b039d04f609e814f039d1f9620381ce8fc703fc01940eb81d6) (ReplayFast.packedGroup 6 0x774465804f0f161b2652d828e8b63044c15d82a1095212bc23982870cfa16c412b83ab0b2a116c3c586599c32246c3598a19007a28f22d8c115009a05141508a290a9612a4a4382870cce097c049837703ba232c027878b123610ec1f345a194f229bc54a8a9b13961f04a348c7724110a860268683050e199c150854b0b4202a417e81dd235d16869069497235d0a8612e825918720134142867d08e602f405d85a10a96492c9b285032172436407f8eff0b621d4c3c084a115b20a8432c8f15114e202c4d88f0d10fe3c5a2d8c04d0a964d942818961101d168633380bb0156031405e825d04b230e4a43804d0d0a1a0c2a59365021e21d40ee846b042600b497085b088d7152c61c94870bda304c1a8846b0c12168453d81cb12864aea360c08b0d911aae32c912b0d8116962d289211c1d1696211843b1c210f6607f865485e3514c89788e30b4a3782040c6ab0101007e00f82f107b1297e6088bcf14062f6252dc74d0552067e211819e94b318ac20f802513cd29061d781969137097c44d88988e0317942d9911d0c7e2014380913504ae196440787530ebe304c72e843b1ffd26c66518b09123507ee0fd8e5513623fda51ec63f0b664d6a415c6670cd219ac4154a3b8f96199c35f86c503b61a1a51ad369204e1d8480f475186be1d42519cbbf0b21281e3738a06945b199c48994a093131f2c333878f0ca904c6098898888eb097477f880f12c202f4054898708ea2b42514ca3b0025287e2c882989417108c74548b38e3e025c12e889905ce22cc34d48999132084a501c63f0b65278e31686670c561f2c38a81ff090a05644c2495f8932257a4edc2cf1ffd26c62149000931303549eb42a1a0163f047d5901105423fb24a9c9531bf9007e7fd801f1c99257e01e8c46923f246c48e874d0846382c7278d330c12247a4acc4d71395247e1a882bb0fd50ee633387c7077121be94292e128b11a5e70c848b0553457c48f4039807200fc705409ba7c60d941548369006606f40df8068809b1a5c026827f269a3f2c4ac804d0d2e09fc437828501352566026869704fe4d344c448899ff639341198f0a90df1f2c2ee918b0b3624323c4c27f26991a5e0268a0b0d2e1e2402689148f130a1413f809a8d2f013434b94290cb51a5e8939016817f18e405f46498cce04aca1e45f58c5a4b022ebc27f228d16ce2f28bf12239146616693d488cb278c32d42c188ca0b341608e0888cb392415f8e1a87673eec78582c71ffd08fe127802e8427352c17341fb9362257c72640c18f1240b204ec4730a323af40cd8958809b0a1c333867d0d0a1a0c8be8a0103720304026862d0c561a5c96185c70512107c03b89e7002e008c87c81d9047e045c43282bb072628a423286450b2623ec387809d087641ba026c3b301821a0c142827f14064b0c2e382890c124d342d993510bea01342818a1f01e2005c20f404d8c1218d42eb82870cfa0aec08a81fb1002436c11f8ca30b5a50ec17480f10426013420f423f88e608fc97a8889017d0ece06092c3145503060dc8a0122fa1a0c142827f050e199c437809b0c5a18ac34b92c30512107c03b89e7002e008c87c81d103b2045c1c98a2908ca192497a85930fea0a64060854116c903064ed8aaf16c22d645ab8a2d166a03041d9409b8cb6278c0788b3f01360ca42a08b9290df4b0c437451988ea146475e4a2b9fee10ec72a4a29883e01dc030845d21f1289ea2f807694470eac12f4a21953629e41928a54940743245014a1f8a06045c093802301fe47fc185409b81362e7a04ece991d1e3a5474d850d0139286e2f2913a88eb11d476c8ffc94333bdc7a782251c61266e50f899a9377008c4dd4a1385ca3a823a8c64b0ea128462ff893688334dc420c49ad8096161a18dca6315360c6c52a42cb859626b218bca6114ee0c5c5274a0f889239c2506c1e10f9e0f5a505c5dd294102960cc802b014928260f889b70d3e184a4a4ca930a822a2a0dcc1b9038e055234bc6670f9604a48a786e90aa61b3c0dc869712924aea503c7a10dca21f2501c1130a0528060db917e93cf182442a49e3851e151c5888b4c93bf12a459484ae93bb182414449c7898a03548ff49c58a4200ba4e0c5f5280910669b284192626184418849178cf2270248ac9151d2e10e473b4915888e10ec8384643922e190c11889149387384c21a8f329383035c13c408981121eba4dfd2c1095126f60ff84ed0ded26ee010817300c526e69cd919c936f191c325849a936b1b7c96c46bd897e130c30746b7844a3dc22d5c6bd0b561ada48ac22f1d2d17d648a85f48fd7382c72e82c70fd638f24d9d4371e2d26be03191fe8c271c6438789ae8afb061c03145378afa27aa29ad1f9221a434429a85370c264d7a4d8c43f084a393a4d7c1590b4e19423adc0f104324d3410d8131291117d63ad8e12820f041c1b442cb8bea3c6c1658f40935b3c3c7f382cf203526ae08182b6825b0ad43ed812c93530dac25f49a796262cea4d2c36f06fa2c7a4cdc99b16320de45a849a3875e21b42ca481ba53a206a2aec4af095215743d74997932e107a436c86d04ae2efa177d449086e3ee214cc29905dd136626c93e485df0bbc83c84931d910ee61dc8686934316548e44119823228e227ac4f51592281c1bf8ad2933f0c041ab81ce933b267416782c31fa5))) (q (q (ReplayFast.packedGroup 6 0x117e01980ad08bd21066df88409363520c7e784291fa9109e2138e428413082421c843b1d490d7e1af83d892fb39fc1638e4092db0cfc85c457b96e215ec5d3495d996225f2490c08b00c203622c1cb931486160c5d647eb80561faa428cb270b0e214408b48818c362202459c2d5177d15f60d09197129915ce05480b9006504662b9811886df0dbc4fa44d3898212fc06a942a81a303442694357837a0d5c18944d984060864292857d164d132e21f84331f990fc61f882cf044b3a941128fa087e30b3c11ec233044e38ba116c92111660b1434b8ee3045a3c12104ce7f088e41fa070c3f1041208f407043f1847a0fc410440d189b2278426589ec815b0344056495b80be13124a1d3d9068515062a38541173d24b6009800b087e10f46054921a84222cc352491f841e0a2a48ac915088a10dc2218e7a9237064c0c481ce8d73138c35c910c9103466c2ac888111d116064ee86328a2314442c048fb9e323f141639034911f1a849424361839e0d844d5450b8a16223a459c2c3059e39241198fde8a17142c45948e98c36469a44dce69205e11048234387a14e226a121c387048522ce7938f30913741ac286907e911f3d1479c8f2a8f2b42cc83b850f2145113e7498e750a1a39fa1c3c44f0f2a145c1c34795889e25b483a451384f20a2a08cc11911f514463ca85110a2640d23cad0450a2e40b23aac1d90f2914e6291910d0685114609485390f321142283cb4114720dfc5ca42438eaa090c83d850721491606820904b0a2a40ba2b9c8fb0ae6160451f445391be4b84229887f948a15d451f486990d22d6a41dcf311cfe08947c8480f9cee3e2c1128f2888a31e843d484508fd706840b182fc8d731ae40854795a32e13aa3b4c441215d1ae697090e682130424a2046a59c363d241168ef48a17145c2858f3a8d2f386c1628e088d2b1a5c35282c50d291a967ed82c31e811a5e8228fc7058e3c6a33bc7a10f521eb422845ff802613ee21b800a892f23a415a4475a506434448b446b922e4aca1c3c50d20cd0dde3b492d8862f0a8c41d87a106c90bc659b93ff145d08d610d85ff0e8a08d2154c5b90b861714275888a846b080c292821b0432211c2ff802100461e520cfc22f046a3d0a04eca4b13e60dc4526404d813a067c3e5804d0a920bc2150d3492872416c21a907e813b067c02687150cce1a0c3c7871f050a02743e5829b0cfa0ddc15483870f4e004c23587f50ef60c5c93a8257054111ae1c3801305520ddc0cf804d0e2a199c341878f0e3e0a14316862b013a0a6c33e846b196611d418b927505430fb4150843b058111d612f87a70cce19f415d811305b20a84352829888d712a423d8a80870f0aa41bb819f009a1c5433386830f1e1c7c142862d0c561f2c14d851f0b7e12141c3846b08ea125c2398a1e892f06742578a8088d7067c31586670c5a013438a851f090a16fc15483770d06044c2ca89e30ced0e1e28f827f0d06199c44d838685530ddc0cf804d0e2a199c341878f04fe1c7c2a4862d0c5602743e5891d0d2e147c2df848509f60aa455e8077144e4d1c25c80210c8a32c48e3825f031a16521bbc19f009a0a6c12e83770fd50e1e34186b91dfe29521bbc19f009a14fc341866704ba24b438a878f053622cc38f8549050a18b4315809d0f96247434b82290a3e1ae44b08efd090a1d3405e819b159e125c27d8e9085530ddc154409d91ba067c235804d0a920a1440781450e2a18ac31687cb050e199c341809d1452147c23a84850222061c0ce838710aa12bc8d784bf01a2261a04ec287013a1a0c0cf846b009a152440781450e2a18b4315866702260eac514851f13c6121452c859911f62572407c04d0e2a18ac143866704be1a0c3c785cf0952289c4be91ae88eb199c34185bf0f1e0eba235c8dd04ba067c026871f0c5a18ac3e5829b0cce11ac23a87eb8e3e1c5433386830f1e4a044598a5488eb01340cf87150536199c48e868308ea1e3c4594475833e013438f87150c5a18ac14287cb0536199c341851f0f1e121435c84748e03235c47046c98f8e223a196c34f065a2b9a147c28f12b519de14c8a808cb319dc5b8419f833e235c4708285285250ec32c46b3a8521e2a32cc19f11b916c60118abc8b43022c3fb446b82561dea231c04f039e022c01943518c120d42154c2a914b634cc2d243778b4a0b34154822f14150a860098bcb0876297a0cfc04d050a1a14341867d18720a840cf84630a964d942818ebd15023af4925891d06ee1d343f54463833e0a8402682850cfa0aec2a593650226118c12b83ab0b320a6452e86591501118e08a810f009a152c094811326ca067c15082850d0a1a0c333825f08c6297423d82990b9e024c2cc846b0059118e15082bb033e30e4143867d013a2a041bbce1912361acc01e870126b9067e1508c39009a0a143428683050e11cc25784a90ae2112c2a5936506ee492c2818b2920b2118c1b6819d134600b433285a126ca247448d891f0e9a1dd4296819e88c709fc333825f0b9e024c016896f10da077417e859486ef01342a59365054212bc2548c39050a0a1c33381130b62203c1d58c13104a16542af845b08c6051408a83770f16247402786c8901f01342a59365050a16c409482a1095e12a461c94870d0a1a0c143866704be024c65981451652043c08a837708d6) (ReplayFast.packedGroup 6 0x23e1f6832e803b09f400e92c3003a0044143808f00e201cc0dd897707de18dc04a810f0696081c18c82910aaa0244260828703910256228808f8022077c077801d03be0a1ca3f808f015e029a047c01d050e077c8b080ed151e2a0c064855d13b9007613e811d00e601c40ef84cf003a49441fe80b70b82039445185550122023c255825f0756025200ec4cf05ea047403980710022077c02a80e5003a17743988123019a155417280910056228a00ec11d002203a4072805505ea133c1418287026a155431081050056007417b865f06da240448c892f0dba151c0ea831f26324d2a082c011023a041417a807300e2077c14388a306a6024487c81e30b2a129c466857914ba098c80e40958b2a02542cc44ed86161bcc90744cf823a114603981df01ca161a17ac1470239041696885b925ca4b449d285c30b8a04142284123a5ca4b449d285c5052103be0778154823b00440ef828702464bdc02592c11a4602dc8b185b90b8247dc08e8783021e03fc2d487b48247004448a40ef8246049417a93f0810f1be400993030362149404b896d010e0404a0d940f01dd114e0aa87350e4207a489e43ed8ef6237a148c129020a154a147c7310be61b520fac6510ed6126a098c4ed083d0466246924a81d74d0444b897c81c7113c117850a814f038c2c340118296133c00892f7014e01cc3d8828701d203ac2a4940121861d1c0d7829081d7004c31b80eb1a3e309c13140eb877e0eec14783ed14b9029e0098525077a0eec06d9153012e097448e80870bd6506c5f28c11091627e2008c27d099e029c03980710262152414380e5027a00442d1801d218628f43388746814f04c42a484cf0296077c14382830b4600743f180a7015e4874071825904ba031407588e5057a0aec5188453037625dc38f882705ce15842cc8119152646740fa8a1d1021046690e829b057205c408c900d0e9a113c73c894b1a663852229c979124a1664229819e8fc7133c43945a3899e13261439400826309f426480e90296077c2a581290992029c26782870cce038c07588e510ea430c098841505e631cc2b293c28993052426444cf816e09f4267814922a50a3e31b83bf07762a341478d1e899f05243f18549050602dc0a581df050e458c8fb80ed27e2210406480cb26da133c00e88750f6a0c8c2d181bb25861c7c38a89af11c2416446245a391ba168ca1444cf850e133a3f1c149016e13260ef916301da052c06580c9050e18dc14186670a9621d426488dd0a0610646f044c981960324143863701b6012c96087e30b724ed489193ab150e1322552c57720392a8e118822f1cf52a1e98694288ac31fcc2b08780899f2a642678a868ac315842c94aa180360fe2439c1df13b904c60988873043523162d288c5059a0b0415f894588763f4a462d007128a0b1c2118fbc839323140e44a95a806088c4354a8d972e2a32082c1df06a60412179c2f3224507063b8876b038121e643c915c952707bc033803294fb29f415a45a380964b043f185b923c2168a547d3b5274d23f61a28d6a833f067c47e4a89a6ca0a6c2a541e98b7207a233bc6770a79248e19a91bf11c21e6434e892307ad249e1ae89268d2f1a5c16182cf1c91260648a8abd0511004697489810b8617240084945928a39324bed483268225f44e182c7084a4f52542ca772852295253ed39d0f79277614389dc948f088c7c64a4582962452077cbdd182e03bc5e74279a3f209e448b93b8908347dc8a9884093bb458486147bb93ba29d217ac2f5040d16a63dd85a89387270c70847bb948a29f42198a468b5328a42d487bb1e7d16a62d482c71c8a10d47ea4a83896618da53ed3771d49291e79a9093058e3f5a522c431089216a44e1ce43058e3a2a3ddc2c71fb116a64e1844908623842081c1cf020616a23d2ca4726da1eec2a281d516162e843d28ab293bb3d0c1118f98934f093406242278a4a320c1138ddc8c4b50343128b9d0a8a2ea23eec7dd06062efa4d2c9a5134d24d649a8e7c82130424252499d8dae1a5247dc99d11f51ef64ee87bc92d3480c15492aa8af7003c1cf80b08af315ec5178a450af228fa43fc21b0c1e45dc4b444cd93ca13345bd4877821a05e213ac2750dfd1e5643b887e870f0e1c3ca419f833e3a741188e1492d702344b5457595b22ba42ba8ae093b70afc7f0497b8592276a475c4eb1dfd21be31688ea8cbb197443745a9811e25ea152c3330549027e249809e871b0e34916438f871e16a23f1c1f30fc523ae3e588ea85db0bb41b446db808e1b6a473c7c511cd28e6a17943a90ff21fc51c44dd89ba279253bd0591dfd174ea1485d294e7101c0d04107856a041c1594a7181fe0ac2447d0c51ffd0ac682c888f056129be2759059024e1a4a535c5c50dde4e6a0bcc2030a4a05e21b9cad315920dcc5624a65859e409233bc7990ced298612384ea889f113c7484a5f9cba39342878e5294b70694145492782060ac22bdd3b10af508b611694208a0f141c4934a599d8203747344a4383961ec487c450788861114735445388a6141a260d0f9098219d420f44f780b613da51ec1bf0022130235ed0d10d79134e261934d09a51fae3f590c700d128a658b8e9a8ddb1bb48c34a1f992617146884a0b8322061c02c49f586060d640ff49e3815a13124f0cae509b6274a4eec3bd0561)) (q (ReplayFast.packedGroup 6 0x2c333810d02ca1a4c0d28341072e094c1b386230515094e19c834100161b5c866869d0e561f2c14541f5810604dc3498111021a06941a083bd0016199c38b828b0816147a041c111021a00540b283bd03b207d412782530aaa020c1cb90c684a7094c00a811321920e5c1b1425383b20ef40b28015021a0444126824f8cce0a5c1e441f58222044c086801502ca0ef40ec8667033a093c1b181f506ce1f6c86682b50dda1cc43788253094e02b428289e7024a102426342538222044c08683bd03b2199c0d2825305f60f22253c113033a0d8c08881d90cce0e144d38504870b002c500808b019507d61de87a3231621143a481f486c705945388362849f0444086801502ca0ef40ec800b0cce0a6c864877d00c6069405686ff240a462c942408fa19a1e3200ac165077a199c2a4824f021a044c08887f7034a02b400a819d011e197427f8a370b221f1491e84a701de017c14d8a7c802b093c333810d02ca0ef43fb8111015a069497b8113029605240ec8397232e05e414d804d070a00543d1939d20b20d9a1c2c79704b20da200ac3970f7a096400a424f82ca0ef40ec8667029204e40a5810d022604443fb80ad072e133c2c5819b070a4cc407786c100be093c14d8051137e4b0c69185bd15090e16267858f022205941de87f7021a06941cb81130296076494280150f2e29c414d8385126d133e0ec9278870b0e148eb44c191e223d2253c7cb077a24ac3b586bf0d8a1c444a3446584de19ea22bce5d058e38f2229c5e70d75114624e8f3c889f18fc8a5913a881307cc659809312ad05a60b4919887df0a9c53543ed8f320c0c3de43bf80561b1c4a740a1a3ce20243f6880121e600ec31e807d08ae47bc050854d19fd036e8fc928301b502fe0058145027202fa1dac5f113250d562f692fe86a71d842d5434b8c6e470c026431f863e3f7c1a5831f1fbe110c1a9431f863e39249618944863f0d5418f4387801651721aac43706a705247ed434b888e3922199d33921de227404f4079866601e21a4c33505150cbe34189e280eb002c03a431fa57e3f4a18cd44f08da200c2d692f885ef024409e42f585ea3a9473f843d1d350bd617a843f0ed10bd683f844920e90b8e171838106fe2932171c9f306fa27da148c34318e6439c27142838e82485a0c9c04d0515056e013870681730be49dd40b39a46516c97b4027875a009c0c7815b016602e40c99315015202f4141811302310a0e015871f0e6e0314229426384b2144a122c7991059009e01385ed0327002c122402782b618dc013800b02b60eb498a819304be00ac145824b04d609b41378249073e0564304824503d2432c03482fc848b056ca2d91aa8327056c00593150086002c1d682450f02064c0c4859c848b056c762804300160eb43e2905f04be4b0c01587210d7e26dc1d3802f03b20a2c302859d04da07a44c791aa841b002c8d541e98ee21dac2d389c482b7056c3e383ad005602f42c7945b27d6431c91d877f0bda146c095825f0c1209fc65884c70489056e3e3905f050e0eb4015815b04c6437c106923b023a1dfc28d84b508060a4414180b9031e06142ce81e88523056c131827f0489056e3e3905f075a1e0449591b90026066c3a0828304fe056a141c25f1c02299c87c42638336163c3e3905f075a1dac2f6825f1c021a0c13f815b21f2290c045849b0f2507a62f68635238607a4171804c848b0eb43c0923b023a146c0e680bd1ad6097c4b784aa82b71f1c14381d902b646ba113c5ef01f101c603881ce840f4aec8cd873f0ef105ee91b817a83f302b43fb41e38fe21de20efc03b25e24a5a0eac3df12e5072e53a8f770f7507268d08242838f16f42dc8bf883730f841aa41618c7e0912091c409230104763cd8928820b0b6486e40f38a8203ca077c111021a07c401984070b4103b636f837681cb0b7c45940db9842256c11040d98036008c03a40cb80ae0362064c43f084a3a1a05bc44f106e0e1a057c0af0862112474540afa12610cc75240a783f243c2052c4a30f01025604a84471bd50256849842f1d4901ce3748d0e80e314ac41340118a121d440ff400b8022002c0388149107217fa005c011077a0efc005811324ea0eec1438071028e05243ea86370a062f5466f8d2715ce0b1c6304071801602cc8a98011801602cc005807300220a1c1f7816100e2155427c800a80e70a1c00883ef03be01cc0764087830e0ed2039c00b0192032c17e4011802203a4008807300e2002c0ef8135021a021c47f818701ca1552008c00b0226002c0ef8095022204340089161274a1e0a04ac00b0166002c0ef80ed0192032c17e81110b820d22047d1a51465021e0ce8955123500762ba8e2880271e6c3d1877a8023029436d914312a9002e047800b003a4afc009801109f5002e04781df0022007400581c703960a1c06d81b901da114c31b92c310f2021a047c011003a002c1df83bb011e262c23284431a3d023e04a8011003a002c04789951072242a047c01d0022002c04a865b050e17fc0398839014e1e9c1de879f0776023a053c3fd0b7242f432d83bf07760d0c3d881cb0f5a0f041d580a72686290c867849d0f2a089a053c65b00d64ba43a386250f490256008801d012a2654691892c812b00740e581df01da00440dc879f00161e9c1de83bf07760d0c32d825d05c6) (q (ReplayFast.packedGroup 6 0xfb2054c06900561afc36286c70f8a066c0c2923b023a009c054828f10ee1ed417e80610bfd01a639087130f8a44a4015800b00d202a405e8a3b04b21fac05a8283103e003c06983b680d307640058713026e01a405a84b50b02097a034c1370166076400587130f8a44a401586bf0d8a0be413f81ff02b21dac3a090c70342051c1db8163042e01a48e38417095a03421dbc13707d1002600483b68ee71dcc3b681fe855b0444156427784ee20da26bcb5b09ae2792480c2ff121908268b492d10411169e2f685a7005d1cd66b582dd0d321d8439a839b002a1b42098c1310a5a07fa290c5210c6923fe021807480e3156c03842f7811a0bda47ac7a106c20c3a478d487187200ac60985ed24962ce40f448e99cb6124c6fe411982321b42468c667034a092446848e584d615f2471c4b3290d03260648fca91a303140e740c991a210f406448d191a210cc2188e7a91a3283c82b46e5809e106a27dc1bb0dca13ea461c04111851bce1ca88e6823304643e386f291671d043b692328bff48ec30b85fe9157227445390ef10164ce47d48e31182a3bda349cebf0d263aa22e8c66d0ba1150654a8f92898323d426085409147228c11182311f3d225e44b822304623ac2451cf4704563bca44bceab04563a9a328c6f703fd0eee1dd86508cf70eec33d414f8776053a127c3bb049d133e1dd84ce817f0eec05f48938776282a17bc3bb05ed1b061dd86c083d30eec0f44131877604c2447c3bb133d03be1dd80ee810f0eec04348818776249a43fc3bb135921ce1dd88e480230eec0084865877627d2081c3bb020521561dd887e90a30eec474484787762202420c3bb10a10f661dd83d883170eec0c544638776118a41bc3bb142120ce1dd8996904f0eec4de45ab877616aa411c3bb10c9205e1dd89aa90070eec4f347f7877626ea2d1c3bb0b451fbe1dd89b68fd70eec4c3418d877606323f4c3bb132119161dd86448fcb0eec4bf47e3877625023edc3bb12111f561dd88a28eeb0eec3ba47bb877621523dac3bb0fed04f61dd813c8f630eec411421f8776087a38ec3bb0e391eb61dd88468f4f0eec3f747a587761fa2031c3bb00c5013e1dd804e8b7f0eec2df451d877614722b1c3bb0ac512461dd84908d370eec34d413f877604fa17dc3bb05f519561dd86548c730eec31c461b8776186a2d3c3bb0b4d16761dd859c8b0f0eec2c345218776148228fc3bb0a3d0a5e1dd829680b30eec02c44b5877612d2259c3bb096505661dd815889370eec24d44018776100215ec3bb057907fe1dd81fe839f0eec0e7479f84e65112038c3bb00e11e4e1dd87c70e8614823c6c27f24091e0e02e8c228ed330e4609476185ba4372393c00b07d916061dd86c104a90fb64e584db15310d7e02190dc8693160448a41f987760434088818903f109be0219462839b073486141f18776050414b41b182860d2412b81f107761c9c16a84b307b21d141dd82d501fe0fb40d883d90fba00420f8c34905aa1c9c137814704b2095c07f83ed0ed207c48b0891e86930b5407f83ed0ec2002c3c1826f06920eec341835f0a3d1e0e16a800b0d0a0f542468a6105151d8616a876107aa0d0a3b4c3bb0d062622137c3bb048e09bc1ec47618dae06c4341848c855b0eec0ec87e481bf006c15680de8eab12546994751808a0e1a3a6c4b909511cde16191488e6b1d5486e40c181821cd421984251cbd1cd6814843f1cc11cae3369283138d1bfe0338de68de70eec49946ed8bde3b1236fc27323fd1b6e33685a90d451b5664792c08d87002c13146bb85be097a0bdc5e302f644ea0fec5eb007a07f424c8805226a068c24c94988d432dd44d7469d8c1626e2349c2bb058e416475a467b8a421cca33ac7cb240119ce74f90b1089242aa1dbc3b70dba224a338c0130e0d197e7338e9b0ebe3a6232ec595266212aa32cd0730ebe41d2328c00b28ba13f42ce4625a8ba0152297d0ef105214ba1a3c34704b514be346852e8c4712744b841ab903a20cc0d5462180162782309c0450a4917fe095877e8be7179488e4003800644722b4c4730ad2487424988d088cb0eec36d41b18362205a0b4c02b02d107c63238464817307c405c45e783c2248a2e4c11314dd0d863d383608b8317bc45545b587761cda1f6c7a907d90f1602f83c484eb017c13a45ad83b21faa04dc02b013516ae2f6861288c707c423143618d420d82154c5c9055116a63048a268b4717b45044373934a0dca2d0c00f28f5164620c92728b1721248f94579805607645394561809643622aac14b0b5111a6237896b08d110b62169005085e3962216c42d088e393a2a3c22916410b8e1718a7f14ae0dec4ff4541948e3cb20dbc65910d1033633a90f9036e06fc0668a4300861672295c48701e9149602d80748a27011403a4509857e0c7a268c9d309a22b5213cd1f9122e51ac13c45058a0a223c81045058a0a403c2878ff88a0b43142868ff484830d1c12042838ce60a0a27fc4eb128513ee3e5872e899f48ec08e81588783040450243bb899e0f041dd84a689f34b0c02644cf91c64b0c47185ff0a4a080c0a492c302960132253c00b0515102e00580d8871b09641c6827b04a9102651a8fef1fd21d747f643bda79e0a143614253807a16d20fac00b0169020e2c580d080a302f4028401583ea005404181370222) (ReplayFast.packedGroup 6 0x44c048807500b60a6c10982e702e2512c12f4091896a0e44005804328ba051c0a4846109f6036409a9477028212d48d0862d0cce1f2c0af9117022601d402c8173071202448d744b5828e052423084fb0016024495f804300ea015ca2e813528ee050406c82fb0392135a230c04300ea050402c862d0c561f2c38784610b961fbc32284b510fa0094089800c88c318ac3e5866707271a0c2d34091808601d4005814100b2445c95f862b0f96199c04883930e1e153c322866d11950e4e1c981470122052431687cb0cce057c326825e87270e4c00580d9008601d444981168727002c06c9117028e010c03a814100b202440a4866702260e4c326846102e60e4412f4091a57e12a2019c0ad0066024487c44cd9a36131222fc00b28c502d600580a901690fce2f8869901710f268ff942b0d0d0efe94f80918122073a1dbc83d0f8a1b1c1d5882c870b13345ad4383a3561a8c8d743618ff600ac406401b803612421aad34d0c1e131218dc28729390c662f28318845f002c959422988a21cd2100c285068504662ee8268814b11744d4402b9072011495f90e90b760464015800b0292051c37d8731014a045c1738147028201142ce84f71206273412f87c3129a09fc26d8a9e814b043c07f83f28057046402290bd10724afc24f84a3014a03a401581470292050409a82010df61cc431c81bf0b061f548238fe91e3a1f84118878a840305042ce41199072011487485bd257e01d402b81470292044c2e486fb0e620fca081c3610a3d03ee02e83b6814f07841eb879b141a00ac0538103045203ec61180a681f703ec8a881188207006446140a7845e083c081915101e607840538103941a083c00586370c4a07841eb879904021e6c00581351a4643a42dd827b04be160406c94630b3a0e14081816505ce045a117c0170086012c8a889808453002c01083c928c64aca07dc03503c22834107827b0c6e08a48be88c90f5a03ec08a9429063503ee0f08229014f055409280fb07ae1e64061820f141a18dc3cd802b13023a0c053845f262508a60f083d70f32083c506863704f600d4005804304024aac83183ec8233083c07940c382520e0c29d40618a4e456c2ad8c9900c21ed2050c229045e0c5449283bf0142030c15f81191c7d030e73680c31cbe182c1aa842f886e399a050c22f04520c5449283bf1cde0b3473680a1018719f472f848b007e280c40886ff1c65028672f81bb0c6e1be47368e6f085e0b9c07f80c31cca028473485170ea9030e01f80c281432c2440090f316521404731854d08fe02849738dff04b238ca217c6f91cda39bc21785170a1e39a47328b290782398c74680a11bfd10be584880910be00fc9658755118e1a2c7348dff078239921dfd2dd1a4639bc16683bf28e637fa1dfc60b1cda11cc8f38805226a0efc734849d0472398a1dfc5ef21ea218a08cc60b0bda00ac34c802f05ba046433493a684c708a435b8e4a8403232429288e08347074c512417b8f321e843d492850ca903d62728262806b00d472a80f5202e05ec898807482f700d472a80451fee23dc07ac0351caa03d495f8ff681eb0fac29980351caa03d433e86850d0605ec0208387223d05ee80c80351caa3ae401e81a304ae3c3c7d38a0302f60aec0ba81af964e23fa0d1c25f006a39541008423200218240d786350b46198207ac2011d8a447a01ac06b1caa28ac333883f1d7200d49de842f01ba400437680530cfa0efc80c827f09264d3478789c10bca068c47980f51f4e18ec804886f196120fe72a883f08763fda41fc201132520de2f28ffc8b5717bc8e1445788ae382a08cc60b03de16ac08c418f831e097c0c8c1870322073a40fc88f102d0d660ff83590ca91dce16c90588a130b3428446038576180a396d28312b91c8e303851e897f346c25f46d384960a2a347c549234117fe254847b145d06a60d4913a83bf17940ef45e9865e166217cc7130ee61afc36282f88a9f1c3c32285a68a8309f40d3453789e6091439644f38cce253a265c4030d35131e76a9024845708ac77a44b78f2e0f4c1b344ad90d6130411884230a81119612b891688a3437c02586990ec20b742c783b080070b3c2f4868b1a6a153c45888b710e2202c00184f2882f1ca402643838016199c8a7918700ba445c1c141c1838222d20c7c18f08c90a9610a82a487d31c8c06443c38dd62432120c63f04810efe336868e876f015c26343ad88a23ca21cfc66708bd0deea4184cb13610dbe336845b096e149c351432fa3c61652180c9c90a6e27c216dc6c50d7e0be441f4283865e1eba0f9c1f3048a46e4495821792c622620f9c10f022a044c1df83c30bda07cc478923a83e71f1c143851b03fe1d0c874804d0282445c0b9824e813b02740f989f706ea29a20f9c37b06dd076e89b82aa83270e646b541778d320b6c36940ef8dd616fa069cd6b02ca48f406985f10b721a640f980ff01de0e9c0ec85c90222022c0f2826d052e064a077c0ff219a059491e80d30be217b40a18147060204440a584630191034e034869902261b4a05cc66703b501a61d68068815309840bb82f880d30054054806900561b1412f81d9021a044405c8711073e48ec1288189049d02e603481d9001602a412f80270f8a00ac35f86c50d8e0a3c0a4813901de1b0405c81ff02b222cc13f82172852))))) (q (q (q (ReplayFast.packedGroup 6 0x391a0b2c42908823f5a0b1c391089905561c5820e82a7005c010821507c5015602a81491bc104966f080550016054ca01804118ae12b4068411785aa022a088d34d0e5503ee2e582af04a9039e33387170f1d034e00681ae81a30fb4a4e878a81931cc454d40b384260aca057c2bb11d502664cc84a8811703fc0068116810f1a34162875f08a5020e27b81b680fb0894352404f8aa2528200ec4832925005600582852355003600a800b0cce0434088801d015a003414280bd01a100560058667021a044400e80ad001a0e8c14290c70106044c00a801d001a0e8c12f8a670b9613ac0ec800b0cce04340df808b052e20bc92682850416192c2e18111034a071476880ad1242013c8cd807d074e0f5c186824f1dfe50a43cc853f1492294c52b8a4b149e14f40738a5080fb199c0a5833507aa0264328401d801a09ec089807d037a063c333811100fa101c0b3816303120054089800d009e179c93a83a3050a20bc12c93cd129a48ac2e185bb0b96082c9269173010e051c1ea85ad003a209c196841525820822043ceff0aea072c1968a4920420c7c1758f9c80fb00341d184010f6a029a027c00d0746005408681110226076443b825f04f6013c4ba80af04a9013e2e1821b066a0d343cc83d6801b07640898111021a0054006807d009e06fc0d281e505521eb2027c08700fa003443b804f002a044c0ec866704fe193405982570afa432c2e185cb02aa086c275829c816721dc08981d9031e097c09384d8810f003408681110226002c52d828b04d6063c09a813909de16e4960834880fb04dc0068877009e0434088811303b201f487485b90b76079404388e5031d01f60068877009e12bc00682ad026e21dc0ec800b00fa073c04381670a760e0a03ec00d055a051c0a5810d022207640df81a50d420322006c0d300160764088807d030e1674006810d0226199c07d804d25ee4794a14878b015a02cc22740fb81a601f40cc804f002a043408881130cce052c04380ad039a12bc69190e923ca4ac42de88d709fd034e005800d08d502ce092818e80fb0034086811103b2199c12f81850ae602f409281cf015a0732006c00d0016044408681d911a206140c3816704fe01f429d84c301a101f603e8d23021a0764088800d11a2013c0c284ae80fb00340058111021a013c0ec88d1030a061c0b3827f04960054089878100fa02cc2fd84ab01a102ce005928328ba1bb487485bd09d60fb400ec22d003901f60ec810d022200344688187009e06140b38015022605d425788790f0214ec46683730d023c747608f81209240ec817807d03be094c92982230a220e1c0a584d4801b095c12c81d9009e005465881110226002c2be81a10da6059c00681470c9624fc32385bb21d2238c25788cd0d020dcc44d400d82260764027857d00161b4c325893f001a00542e584eb0c8e16ec088857919623bfc05980fb09a102ce960804c815f234436081270f59013e0ce818902260434502811103b2199c12f88d1009e018c3d682fd024e1b02027c00b02260434502819d03b20624088825f11a20a2c00a8667015e19a4128864b05fa0a5c02780b301a61c7492640d38296172c275825f00160a2c069816502f20e34116417982f20a44a0641798e1225220b2c14b02ca0dec958416585221f22069c14b0d2a29541c688848167002c333810d022206240ec819d0226281412f80af04a20a5c00a85cb09d6234414591bf009a13e405983b128524a0452a40af8016044c0868a05033a07640c4811104be234414580150cce299c17d84010efa1e9c3da804d1a464a0405789c114a902be94087c90e6213ec1ef40158016199c086811102ca05e420080ad072e005443b827504bd005600a8113001607e41b1828b01a61b440bc83430cce04340888165080202b409b814702960e5c0ec83690dca03cc1c680af110a0cb21c6d2c305110da693984630d7107e60058667021a04440b28179080202b414292b282f30d8c1cb816524b20054086811102260764005866702f20a141eb87990f2e3c1c25b836905fa0a5c127838d00c607e41f182b5091a174a1b1c39702ca0434088811303b2069459988d90efa1d2424b4179872e0434089836302f2097a1b1c0150226002c14580d30da2059408681d90cce093417e8297009e018c27c9429065a02520bcc36302f21ada188c57b06211ade0868113237e05ec47042ada3f204a408681110cce019c9b880ad055919ee8dd851a896b1f1425a44878a1224ea0efc48703bd113e336839e87371b9c33d40d38736034a06fc02901bd0d660df835883d707ac227464d828e25a22d6d0cb0b59026e1c8809a8c4b2674165460f8cce21d20f4c5ed03d1078e3e281e289db049c27640af815e28a22c2c2bb14ed02fe02380be810f050c043435983662202184c7bd06120d62263c45b09a508ae2638585046208aa235c46b051509a61348549083517264ac8a808b474ba48fc804c8b0b23bc7a440d3a34a0a1c069892a8b0709fc3ad4581991a1bda2bfd473009903a6074911727cd15ee8df86ef09d514ee700825e8a6748ac12f44f78b0a15fc434437b8c8e192c25940eb81d60dec16393d4896b1b142bd44618cce036488b81f087132c9c07f835f115a287c0aa409186da491c07040598086051c0a4814100ea016423084fb096a) (ReplayFast.packedGroup 6 0x85606c859d222e05ca0f4d4351365072612486e2826b191425440f5842a002c2f68047026a03e40e481e900ea1ecc02b80f483d317b409a80f90392085431981ef03422804005860501e904d610a80471a46002c33381a10bda1a143418135290e18d41a587690a4218242da80d9222e07a43c98283094904d60068d230cce1c3c24d878f1ad6085c61181350282015c01281ce842f0684026827f0d39085633381a103de17b410a86090c6a1c6410b8a011a460894341804d0a9e2252112c5ed1d8a085210bc60900b218ca10ac2171a46199c0d085ed0f660d2c38c870f042a182c07c840f04fe35ac34e421d801609ba10ac215042f002c06c85ed0f66199c02189e30392002c02c92b2842b002c0d081ef0bda2804691804d099a4aca054c6bf015205620d0c7210c6e003c33387210bda1b3457581a10c6107ce3b886d083df1c7c0e4c637001e1da20a8cd2302a239320c5c8fd1c79056e12c8e3082a310dc211803506a2393a097c5eb106d03f60e48101048503be375919c804f003c113802680bb051415e40278c16003c31b87c5004e002c88b820d18ae480c8cf83390cca12a436784f11305009e00786370f8a009c8fc90d1269a019c10e85d502661f943a2805d0756190431b405d92ee18dc3c080ef0306154c57686e0804f003c31b87c512ee182c0f7828903061c54013812f002e008c07e801311ce01744f187450fd21a7207ec12f0046003c14480270c6e1c540c181bb073203f415b869d04fa4a0c00789d0825f003c1448027030606ec8ff928300ba0e6407e827d13a103f627588c480bb003c144818301dd009e0c18637004e1fd41d587450e860b9c07f805d23fe03be31b805f84fa03f202ec02100be05cc3da400f8f8e0174305800f04fe4d3490180ef1872470c2f78289025e0eac1228597233629ea097c05d0c16003c34187c704fe480c9a680ef238617bc144919d23fe04bc011802d004e19540a8830f237608941224151860a07fc0a887430fed03be02e827f233a199c077400f8cce003c8da866904a104a662b8058818b47fc08880210ab90236746893480bb02340a5805d011a05242bf408d8d0604a402e80f70f8e056c0ff8743018a023461c948700ba108414486090316219ca30418ba336461a0adc12900ba09741224129818a017404694870cce068430494730511031602e87c7011a521c1438667222e4afc0209463018a17b40d081e90a421e4c3d784a502b603a2062cc2300ae0a1c88b8667008203143e3825d01b2165c3c0892b031605cc230408d80ba023431687b2811b199c20187c704a209743bd405d8cce1a0c10b808d03e6093c02e862d0c56100c02c83df0fbe013412b864f093a4b7202ec68303e6093c04682870cce085c3e39487025216e42f7804d04a6085412a827512221d0c0ff877901b201743ac4275831e33641214255811a04a434182870cce085c0f9824f290e17bc129804d01b2445c3e3850110461d0c0ff87790a624cdc1c14215811a04a42f7821484a70a1c02691170f8e1994254826f08e104a634181f3049e023414387c70a4218d43b7860904a612bc95f8129050a51343d088e11402140c49c84c5006a13442158445138504a6046868303e6093c3e3852104a61d143a187a10d061f1ca2d812884a718d430487c70a421d0ca438683050e199c10b84690705093e3e385ed04a21db429041f38cce1a0c10b81f30bda0944a4391b5049e1e4c3048469236a1824143838284a3199c201849a849f17b434186670f8e521c29081e9095e1d1412741f38f8e1dec49581f3049e065c254424fa3ca006413f85328253521c333854b0252093c2f7805323ca006c33b424f850e0134254911701b215740b98563067a04f4304931a83e702340f992dd042b052402641f389e6521c49587c70b2e023414386670d06085c96e804d222e0364301846f03e611ec568408d811a4b7410a824f048a1f1c2cb814b011a1a0c33387e3290e085c0a3919b051218248c3946127f22602127c14b042a1a0c33387e30f8e0f4412787750ede14842f782510b1a051c16f8b2719561bd44c042518d06023410a814b07a2093c34186670fc61f1c3b785210bde1dd430383d1290e085c0a382df23360a2429c814328c235ec401424f8cce1f8c3e3867b2376077c16f8942842b023434186670fc6521c10b87c70bda169c3c9860908d21a0ca4386670b4e18242f684bf039902369618147095e12a414386830cce1f8c2c4808d042a093c128858f050a09fc01685cf04be0eac1a18965164e2af2128c6830cce1f8c2a5852d0a361dd40cb424f8d06199c3f182890a960a14016872d14460a42046d48708e217ec010808d222e4b2409f8288801f003c8da4225921e1dd2082c3951255017688b860f026a010c0a0810500ba0eec1858580842f17142e585bd0f4a30e210ac77711e1082e8dd872e84130a2c1e8825e83f30ce423a81f483bf0b541ec41d9801a1582070c0e1005506de4108011110506be3c48054834b13242e441a18d0a0e4a07ec00d0fe61d143e28597041a09140dd8845034209ac138825f01561ed407e81728343085c47589e0833b0e6445c4199848e245a0c7c00b09ad062647a859a830f002c1c24185a38646743e583ef0172166a0bcc21900be0d520b3d2e922fa1eea0b2c165084e)) (q (ReplayFast.packedGroup 6 0x199c25a4385801612ea1bdc66713c502b633380ac86e7002c420436b8016272a1b4c00b0f150d8e33389a886ab199c3f14351801613721a6c00b222d0d2e33389128693199c3ec433d8cce2412199c6670ad90c96333878e863b199c34f431b8016236a0e9c00b03a50c663338484861f199c1ef430d8cce0daa185c00b264d0a5e333829682b3199c0ac412b8cce04aa17ec00b13ad00be333802e85f7002c4e742ef801627ba175c00b13d10ba600589ec858f002c4ea42c58016272215ec00b13b10ae600589f0856f002c4f5426f800a00dc11981a684db09b400242459e2e08cc812402781ea009a0f4d42901ea07a472e826f1c3507a6a1b81e88373124c2d940ef8016518c02781cc8143010c1c3403f807e1d7428b81da800f03bc34e40059c1a001c72f8e6d09160014725814b085d001600282b70142001c72f8005059a101428a85170a1e20447338e6900c23992003d2c3000b00140a58506800b392c4928037000a504c736867f04b237fc24983190dfa0b1a002d4131cda348c01b8e330c7e19fc1628e6f000a09146514005806e177c719867f058a001c31f8657113a39bc0dc85f71cc220a449282b921a245646ff82e91c7e0af40028a02837300dc0dc85070ffa15bc7324007806e177c31f8657113e1f5c453880b2842388c6518d450bf2001c0f586290d520b1e6918e6e858b11cc249921d1bfd0af673782bb058e38fc17f81c7001a49d488892e11cd21e043ca4245857600ac16382451c7d0ae69a68c7904c20ccc71942b781ea39ba15ac7cb25be462c13f83c281ef2c9c154914680a3003c07b805100460ee4502405181ee1f1c02884a3225e514c3d8805480a31f1c02842b386460c9454d40f781ee097407a86c8855b05947e88fcd086a3902044c4a5011212ba061c1e10a921ba4061429d8292029a148c7950b2a38a2108c211006d09b62238036834f4b0c01b802b088e383204bc52722b6156c3da4037812e00da092c26d048e205a04bc02b053901fe0058124806f00dc39382911e3d00dea098f1f209a1794a298e6b006e01fc0d3825f012e11cc90e41a784fe413433e800b04b23b0c06e852b207a173c31193e110da411c49f8300812f413433e8f1f1cd63eb431f829111e501fe82694531cd63c7c005827f050a01fc76182591f5a025c2b4848f034e066c82340978c7e19f401b8a0311e60aec4929421193e1f2c480407f84fe01fc15a942080ff025c03f41fd831e137c25440c98df6032203fcf1f209a17947618493055a3eb403f81fd1cd600ac81842ad856609ac156802b056b4d343fe42b39d863c7c82685e51f060ab40158e6b01ba506a156d031087639ac14ec14905dd076e0ed888c8523504c02582912446413a148ce6b006e5084492904d05224d3463c915904c23eb47e4918d058e3b0c00685f30a822004443903c852300ac3fe402d8e0e03d4016401d8a9a0072143c627046d07c63e38664825345040e6410980820c6a06cc0410f061d1a028d12f0399013e143828522aa1e2c02887cb009e04a402c829b0d9e4cfc315862d017a0974324879d01b20c74084837f1429042612e81091efe088c78c410984ba10dc2118149206d036620484a10b2a1c0c46f84d480a30a44143828522aa1e2c93e8329290e30e413a8287222e014499f80d90cce05240f88c8d09fa4d9c0844291850e0a148aa878b24fa0ca446b82750292050406141258082517409241778be205da145c20f0c6d0a0e333866d265a131406a8874850347e420f861111c108b63c482f283f3275426d8b0e83c7348c173412d856a04b42d840dba586036a0e5c401057a05ca06dc0db03ea072c6918147067e0a0400592b313c20fb40fc826b0459072e06d800b04ae07e4959410d8ea207d4941822e81b7012c8f2828123c2043487492230b721cc42a4855104fa002c95980db03960fb2086c27d21d242f491185b903c615443988549050608bca33845b021a1e52141d0bd00164acc33380ad219e00343ca428184fa002c025800d01fe0a0c86e876125ee4b0496182810b7a18bc3f881e30d1e1e542b3845b25650a06006804b21ba0a0c13e800b25824b0c317814905010a0e07f800d00960f92140c19f07d909f6961828329420a0c13e833f0016003497b92c103b22c9c959849d0b72148c1404179a50605e2141d2c304fa348c0a583f68393002c0068143108100a60148019039109f613e92c31a461cc213ed2c30a9209f496092f71a4616e424e855128cd09f6005866725661f2c33a94a111ae013c1f98669119e488c2f8888b002e4ea4359427581e6152c01a418d8eea06342ca426f844638ba12ac3b3087e115a129c59904a5031e5838b7b018e2a2a129c0831c5101c663980710a01038e07185048453012c114424f8bde18d2124c2d90096150a122c04b011508fe38b83d1120a16fc1d74227878a161a104c00b041103ee07d823f056d01e6187889100f248ec57542258d1a4c3c2979226822f011c08b42178f96039c8974215893215aa070c3af01c1082e069800b028e010c03a805b12ce085c105863707560a2ca2e80d900260914371896305ce091c15c85bd25820152105c21701a605040218147001a05240058731108a1f141cd820d12ee082c2c486f30429085e005804328ba034c69186c70c6e0152105c7c50415) (q (ReplayFast.packedGroup 6 0x1d8c12c8e31068e062c12d406f800a018472b803f0072393472d804b00f6127c6fe80871cb2176433f87ab114e202c0378e5d0e6a38f439b8e0a80df396c0308e57007e19fc3d5806f114d021e01c92c31c9901be405806f1c1501ee01c92f71c99018603080391c9a01ec002827d142501ee01c8e4d00c217c402583ff1ca2114471e92e31bfa396c70582c30471018601c8e4d10f600e4726804b00c2382c72d8dfd047235d472840618576022c160403f9cb6123c23c88e91cae0c6c72840399cb60fac01f807b0072395c70580cd0a2e03dc3aa403f87d600fa01cc5e307d60f6c0308e53023a021c728847f0c7a02340cd80d91c1600e472e81e70e161a2c42c886110b643bc3ff880b226a44fc00282591c62286c0ed91751a66120433e8753068a0aec160861d09d60ebc72c84e50919023608e83eb0169021e08e83eb063602d2030c3eb025602e472e8dfd00c2231c0fe885d1c7a22a4043808d000904ae18d83c11c16394415d847f1a66018605c8e5d0a2a00d41f584231c9e018446e411d87d6033421c86a70a2a39640958a5e811b0fac12b807a807f23540a88e5d1c9a00fc72b831b011a047452f8515025700d403083e6823b0474705403f9c1600fc0ad411d9a660b3c12e8004816b01ec4a98e4d1c1602d42408d3303d203de1678257000903660a888dc80f7393403d80cd9cba02e60a888d280f737f4718807b1c9a00f44a986a70172297c70580b501ee013413084a704be0e2c4da82c11406136c0e140b99c6239346fe807b0c7e257c26d8214816b39344a98dfd017219f406680f51cba036471880f704c2129c8ce80b50c6d03de99c916d103243bc42f889d0e161ac415540d984d6095c14584a6819b19fc72c40b992a637f47268e0b017238c401e8c7904ae001406c913901990366453880b227e03360fd801f03de397205cc03d0bc601ec89d81a9140622740ba82bb21de4ce40b08b2704c20d1407b8218816b003414d820f02aa09ec1ce80f681630afc15640a982ce1824308873281134bdc026405f889a0d9a014c3ab004f01a401380290a6e0574107805f094d00a619f802780d2004c013808900d21fcc013820f094e00a40a587f0805301a4394805e804f01a43e285970fe61d0439f8013001a21144b981d503ea009c01480b10f5e02a2058d283164e466c2918abc8153069c0fa408987861c1a034c0f50656094436380690f8a02240a18339015204743bf80b50e8a1d0c0fa80290162035c0e540b18d8e01a4044825102861c4c19c80a9016a04743e2877f0e86081c29186c5072a185c593841a81530d0419582f9094d022612887c501721dfc1d280690d8e2c9c05c87c504a21dfc0c991e1043e022419580b1015228042ee8477094d02a61958711015102c63e280b906561b9c05884a681730224363806906561b143b687450256462c1548145016a50a439340b5964e0864258827110e5022605a81ef01721c1c05a80b90a3a1d0c41c8251019a022486140cd816a02e428e87430d8a1c440ac883904a21f1406682f70fd6036425740b98d8a1afc18680b9045d02d61478349051e1afc36280b901690a3e07a81470e0e1b141fe804304a21b1c35f86c5051e0b6c257845f21850b6e128825d2475094635f86c504a20b6a1a4c0f50bb90b6e3b58777041e129c16d838d04960792195c6bf0d8a094605c82510e0d02a605484a683831e8c0e041038fce040a01fc495007d085e336821681870d0406141f38e3607ca0cec745033905460d08150814b16ec052431d850a4d62047c0ff011d0c5e0a58efe83831e840e042d385a6207a160c2c108ad000e2868002861713ec61c40a58b960292184c87b076a1e0214cd14107620f641d1830b0e720fb2133ca79069e2a7439d84e683a70f641d886ad07d9068e0e981a283af083c2a541a383ae068a12ac2730611089e2848255090d084e01a8ffb087e39620f2c475045d046608c831c834f130c1174179a1a205e2081c1a71e3102a636280a8819f037475d40bf84ce3bda041c00d008e012c08a9179010616643688299065613d482540678db2147a031c27f018900960a492c3029604e40a2804d0c160094269872b0222035c2d1806721a2033c37a91230c1e040a012c063004a0524961814b009a182c0a28139017e043c08a81e5290e1ed40e6818589520efc46540bf82924b0c0a5804d0c160034038cb270bad018e006828500a202fc0558047004a0524961814b009a182c0a281ef030a043c3078a9303ca018c395825d05ce01c41ae831709c101c661c81ef0a960f641b483ed07460ca4204807104250616006804702924b0c0a5804d028a182c113402582924b0c0a5804d0c16051409c800d0e2a1c942a4862d23f21cac0e68349017609fc35091ff06e600940c24349895219141df8349119609da1f7c7c724020f220ebc1d7058902a633380a881f7199c07d423f8cce08fa005c00b09790fb6005879c836f199c0db43e5801627921efc00b14b5034600580d08707002c1c143d9801649f20fcc00b03f1029633380a48067199c01941a38016068a0afc66702bd0c06005830085f3199c17c43c38cce132a16dc66705b50eee33385728763002c26843a7801625621d1c00b22a90e6e33385a0872b199c26741d58cce0752065c00b01950e4e00589d2871b) (ReplayFast.packedGroup 6 0x19ac3d1800704fa12ac1cd85fb07da00342b2817106fa206c070826e800f1a0c00d80070046016403b862b0c5a0164259831906aa00cc02883a913410166027805900ca013203bc0230036039c259835500a201d600683ae80a300cc027855d0952024c02840238036008c00383a300ea0cfc00d862b0c5a008c00383a300ea12cc18c8033009e01dc99889be80ef006c1d18023000e01d4027825f001a08fa03ac0f506d2013c02c862d0f9600cc239867d0172057c185872f03d2386431d86eb0bc2195c45287ed00ea0ec419185850d26000412b90eb143101d61b4804f00b202e470c81e913821f2c07a872f0c5a00cc1db83ed0eba1d7c2a38257140e12742064007800e1ca402780590bea0132003c62d0f96001c13f930b0791001e315862d0d360c6438a83250e520f0c03a881304fe001a03ac7150f9600cc027813480cb1f2c13f80b4804718b4315801b0f964b2403b80230dd207fc18c849126e201dc02780590c561f4c2e0841680371f2c336912f0c5618b403a84b30632019400d808700ea01943e5912f0c5618b433684b306320d5419e87cb23ca005c2918832810f01d4336808680cb19b403a8065010f060426240658cda1f2c019912f009e12a422e830f0c3601d419e862b0c5a12cc18c85cf095e1c5c98d8523157a01940c6805080eb01d43e58033225e03d4316866102be117436d40758f9600948974061893a1a8a00dc01b23c900ce030814b028e00cc97b8914806701d401286850d0601840198087050a0e0c2d488470a71021e00781ad00eb4b7401981cd082206fc1c186090baa01d401280610d0a1a0c0d0804f031e090c30d85312336147c8ec83330e96077c533862d09c61aec1004075804a1a143418061034200cc36d818710a2090a030c03300c2134c0e6406180ea0222019c07500660184043878900c21cac0e64061a5ee00cc03a809e8067073433680332942073401980750cda023414281a528a61c1c0308201001a2584137825301b319b43c482ff098a06fc2264061806607343368707034a01d4006833102f2094a01ec061007a4232046c1cd006601d43368707034a01543c4800d04a500ce0e6866d009e0a140068033042e0d5419f8a4080674b7434281cd1872521c14281a10cda00940a18137011a03640ee818f048604042b180330dea04541a140d981fa063a046c1cd00ea35ec20084b90511021e96e804c80ff1a5c0024075808601d402b83870251014612f804f809e051c043404f81b202341ec805107da0734043806b050a0e8c037800307d601fc02783b104ba4c5a03fc08700d60364046828500de000c1f5807e81b30364043808d039a0cfc51692bf01ea013a06cc0d3010d0236084808680ff03d403f4087811a0094043827f269a03641444087850a021a06cd4730119021e12e808d00a2003404388df28e603a2043c087011a003402880d912c20cf445e805301d103660468087034251cc06c85c701d21d7c076843b086e197a076c659088a39fa06cc08d010e51cc198833f05764d442e380d901d30014222843b20590366043808d034221e461c867d019a0364584848b22590366407883b088a0964460863f044a1b5c72040cd8cfa0e9c355408d850a014400680cd0b5e0232066c0cd04ba0362066c051010e0a1400688df06da0334a29825905aa0d9206cc10301a300141198036819b0034142805112c2023612e826c810f021c3e5808d0cea1a1c89785510cd60da4a1483c90436003400b876123c102e63e5827f056a02d68ce86eb01ea1cba050c06d0601021e050921d093e02ac04688d70092021c142806f09a60f8c51c406f87b201bc1b440a1811a027e0d7804c811b51cc0268789004a0a22043c0870092479421680870092000413f825d00a24d34a299429011a21ec90e92230daa02f424f84090ace2a444ff8a97088e2a92046c27f269a50a432d8034810f09fc043804d004a00d43ad80f2810f01343c4801e80f724c4565406f86520e8a030c44908623a12020c4ab0b2a0dbc2a5403f8c7a17948a288f3114e202c60e8002807b3a7421990a8807700f447c40038002000c01c80610cfa00340208eb71ffa3c2c07a8fff1d7a00fc01d91e7140620147d1913504ae44e47f0404180c2003433e8f0b025e3ff402080e9070e11cc7f883dd04fe48147b980f504b209743008fff1f463f8431f81eb12f608943458fbb01da3fd2030c061029203d410684af095200d403784a7001a51442ab917908fa0d42037c22f01424a0a030cf0b1ffa083423980f504b209747ff8fa31fc218fc450881504c20a74253403f85760d7c1d940398002000c01c803f045e1e7c62b8179024e083425784c700aa05bc63c861f031a097a01fc4c10e4d00e600681af098206941b480d1225e01043e39178800700040a48002803b01d43f0822e8007000401a84430ea24afc21590048003000c12b80008007000c6fe825d0001000e01c8e4d2586382c01d80391c9a396c718863f007e396433f809f037211b444e88ab0576046c877826103b24d348c98e531c9e0d141f085f70d6a1a2414984eb1c79000603d8e5d0072393472d806f1ca218f40308e57000a1d8c01f8e0b059e228400192fb113a394c00090f303b20074132407b8072393401f806100de119c72d81511cb217647288e57000a)))) (q (q (ReplayFast.packedGroup 6 0x189c13f83cf109e212c45f881d023e031c558402d8022008c019804f09522614009c04f0756004c0168196804b068c01283cf06fe214c2c58a3e804b2d3453c8aad15f62d1431382050a8a3e5a011c01105c2003416b81a1009e004401984a9077245e402f40218662004601180070066013c0128201060a00442d580630a3d004613f8025050a00340d18023000e080417f8315040600441b6934d28a600843db87c7075e0364226886d07460da41ec81bf053202841434021802200941428023269a0034003820105fe0f2489780170042016c0178007004a0ec4100802305fe488c2aa402f8066013c25789070b12268a012c285005e009413f8023269a01040268007225e01bc216404184fe008c9a687c70f361e640268011000e1a1421680410a06037c03a4041885a0154037804b06f500be011804104fe003402980230eb600bc00380f30c85014e011860b00e100be0118007005e00d402687891d06182c2d591b52682146452a404d80460106309878d035d00be00385832819008e0038023005e0134029942911ae0a144708503008200d4a0681d9230d0106011802f009a0fac0298285000e235c4708503000600cca1483690cda1c1ca29801106da013c0328571093a29541338397008101961b48033009e1744006836b07f6033a029c02309f200be011806b005e000c21b8052805f00bc142800714410166035800307d60146019804f095d00be0288285000e00bc029c023029200d2028c06b0046014421b800280a30a14003802f80f624c41938b4c80470a1401180070402003409380110066013c00783af108600bc02884a9095e112c22d85710cda004400783af034618640038201062a0db4342851f10ca1b6437a816302ae014c5738acb02da4d2a029c1a30c32014c5128b4d279e215c5a7817f1691014e1e3884f10a622fc4248053175a47cc5d24053a6961ee42a28ba080a3001c1008011024e008c00683af108600e6391824e805f001c1008011024e008c00683af1086068c30c831506da0e8c1ec81d30f820f2c42788bf00ce1c12011c00d0072291401780070402049c00888d70626092400380110402049c46b831302ee514c142827f007200cc02784ab1a120ebc1ab802308b612e409f86910f2a0a44079832d2159008e1b481d3004500be14280070402049c01c80110066014424e88d704ae0c4c4c6817728a6004400380331a1202541d781f7055e074c336837b014a0fd4017405180a20044019804f049212aa028c285000e235c4a14039809e00cc1a6827f0022001c100800d081604ec46b83130072032c336870701aa144c8bc4039850a053401982d3111e053c34c83af03e205ca008c033009e004401c866d225e1c1c3e7800d12c20144015917880a3004401c866d0e0e44bc3e7800d12c209b201cc01128a6235c02880390066013c093831304be014c3838671127e0fcc04c4053850a00341b483b1000e0f64028801107da258435686d1287d01460088033009e0144029867100b212bc255805f225e1f3c032800d12c10196309826c80bf013c02f405980a601440198059093a134c1d88eff009609fc0e440598066013c254805900bf09fc4b7825e80b30044019804f0ce20162029c011000e1b44a298033009e1f1c1f7893f002e00842c49223120d014600894530072001c01982ff00a2014c1ec83b106d24dc419386d1127e1624179827480a7001c33687070da101463c4805300220ec489787cf0ce20142029c0110ce200e417f80070f120a1402883d907464c5c1f6405181fe001c336808306f5004602887890066013c003805100a618248da84a90d0a1a0c01c825f050a09fc658802d00be01343ee800d12c20014008830301d20c5c52a806d07250046008894280bf00cc00380510c121a0c029804f095209fc12f8cb1005a4c6c257800d0bd24b42028c00700a2093c303866b0bde16ac61c803900be146c55090e880bf0a1434280f5000e0144127866b0bde16ac95f8c39290e00e402f83d907620da41d183ed0d5a0df42ed405f8066013c1b184c508b607140db825e80a3001c61c8033009e003c8ef86830d0a014402c83b080a300cc02784a904fe097c658800700720a140288059801a45e2028c3d907460fb499887dd262d00e600382010066013c028805f00d60d340068059050a0da4281827f04be00e495583eb120612a4257873d0bfa258202fc05f00a2001c100806502f224f41b486870e0e24943e783ed06fa0e8a032c05f00a2001c100942906d219b489787070f9e140c0008361088e3c4c3688a6480bf0ec402cc0070402014489787cf0a0619b4383800d12c20d82028c007040230e407a8585076219b40bc821d09f1001e1428006807b0fa4150401b807a4eda003c0072942006c003833f0695008e352823d00f9006e00d836907460ec4191866f0f46001c3e5802300a20fb41be8059068a003402f8065069a102c476829b01964f1409e92b080cb0da433787a3006611cc027867d00ca095c03b83a11d460a7c31f9193231e43bc44e8a1b1be2385a03bc66f0f464dc4480842c80cb2494480942080b30144003801b06d20e8c1d883ed06fa01d43378033009e097c2e793bb09520d3413740518f52001c41580690296343a011c1bd003619a4019804f036606141d883a306d2) (ReplayFast.packedGroup 6 0x161c5938031002e07cc0e0813080630d6c020859516020f4c0984017828a003443987b50b0e017409c814b00ca097c18b835d06b200c427582a904d616f400b401d801a05140038033009e013425784a5097221ca003c05500664b042dc92f7000e12ac98d801c80ab052c01992f7093a17549618149003350a40094017802e006407d822080a309641dd82b102f6054a020c3990b12194a019c033007f01f4004403b84ba011c045802c806700cc02a81450272052c006860b00120f143928b2729021b7c0c440338292052c0328033003e03d4462403380aa012c030829b20b100c61889274805f119402640238e9a4eaa00fc087003d0076006814510fd0056135942880130074004803900260ca40288021001a068c046804b00ce013406b8679002a00fc0368237040611dc0cc803706e200ca00ac04f009a002401084c3089647a4941800d00ce00740d1801300720ca450b88531092213c45f823b09b60bac15b841523ea0ae400a82fd241215dc1f24015809e0e641238169033a32a405d87c28013004c0048015028e0a7200ac009002a007404683d104ba01ac001803b0096013c2398f1320460e941ce825700ca3ea436890250d5e1ab40ed4009802a012c00483d104f650a49a6842c801300340338015003a0234006800900ca012c01b803100da000419a83d503c20e040388041004609ec11a93a3005d01c600e808d001a00540048065009600dc26d8031807e0b1413d87bf07020dd417d82b905fa0e3c01886a7058e1b740d588ba80130054006801d011a012c4b3833b077a408c72c806d00e214fc13d839d006e019c01f82fb0572198c3ab837900120bf40da82c680e30cec0384015803a0c54009832700ca0054038c39d014d005600e8013064e019408a810f062a07842a58071002a2a2489182d907ae1e6c02680ad012a4d342624071803a0c84038409f873a019204ccaa31111025633c9283082a0e7a01cc2bd09b600e2016c2e71dfe019200ec01d0059016e02d88fe8127462c07a8844811b189c009408781621c32024cee1052a02fa003d21d093e128c024804d011a0974003801328e6134c3c88086811b0974184408984961732043c2b909b6008a00ec4db05dd001e003801c810b001c0864083800e079203ec00701b5002e003800a80f7001c1054077800e082203ac00707bd01c600381f880df001c3614067800e0e12032c0070c41018e00380f880c3001c0dd405f800e25da02cc00728fd014e003818280a3001c9e0404f800e0832026c007045d012e0038636808b001c3e84041800e2c3a01fc00705d100e60038b4a8067001c597402f800e2ada016c007175100960038b6c8047001c5d54021800e129a00dc00703e9004e003872680230b0c18f400f867e1cc2003c00d050a09fc00780210036004c0038033009e152c54486f50b56031428f400f8042008c00d80130022001c019804f006a01bc00781110b3e17bc8bc40238026001c29f827f01e203ca010c01b0d0603d4009801104fe467401092bf008603ba010c01b002613e200dc02300d6006c0098285004a000c1f5827f0026008c006834d004200440038033009e09d446b83b9095245e441285950abe032c09e9186804709fc00d801300462a1c00d80132852434402a4023850a006c00380231472001c32d8a9b00220a1400d8a8b0226068c53189fd14f21b740428abf153a1a9c0824023803600842b8802d04ae00440098285006611cc33e85cf0046044ca0c81031fca00fc7f6402d800e00440098285009e097c0f68391147200041b580dd08b100960038a388043008400d8023800e0a1451c40218026016400080110036514c1dc806528524344216401b8026006c0118a8900421e2402c842c8043004c003801b04ea008c0068a8900661e241798589004210b2011c01b0026001c019827522464d9437a8591230e131c085401b800e006c14287c7225e01ba00dc00d00460094003801b050a00cc02a806100dd008e00d80130022001c019813322464d9437a802318e6042c2ac855b050601bc3e781e104ed008e009878926c9008600993650066008420c816f065d008600993650c26013c4128c728037004400d87850026102c13f84ed0546014430988d707f1006e009802100460fec00d822d26c9006e003801b004b004c8fc87008037152c00d40238042008c1b4402180421e540118007050a01ba011c03324d644ba010c19f0027004c16f801080270a1400680130022008401183b911be00ac1364023a586004a010c04f0022097c019800d0046068416b83b928a62efc1b381bf0cba06840198021050a0034009804f0cda05e420884c5093a1d443ca829106d616bc52c402384fe004c011866d004a011422f4025806600b48ed802102f2013c255844b02960044082825f049a001c142800d00260fac18a82bb2586043c08a81370286183c89780ad0f2a0a440e781dd0f6e196c0ab85070ce60eb401280cc804700cc027827f005a12ac008810504be09341428007004200340d18013062a0e8c1b483d907da4cc402f8a1702e21d3c146884f004620d401c879104de080c1bf93fd142900b60088105001a1654072801080270a1400680128047032c0a740138346008c0108011062a001c019804f0952004c016845b07da0da41ec83a3279e)) (q (ReplayFast.packedGroup 6 0x6000804e800b0164032400380ae0192000c0190006001412e8259015602ec008802d0d4e03d469180010026249401781e90012009c00a802109d20cdc3e6801710a9005615d8b09100243bc00c800304c20a94868816501460904090400180020192008c057000a097400a800700ca004400c80030092001c03280110061005605e825d0012009c003820f05c6000c28392c301d1001600c8003007a007c011802d04be03d4002801500650016001801903c62c5415d802d01ea16dc88e880121b6097c0898009004e05ac01082610962091c4a88005006e00a42208f7e8047007c12b839d003200248f08022803f00f4032803f003e0006000803b000e10fc01a401f807e019401e801f01ea001c01c401f8012019400c8003003e01040f083d30186001c05440418006019400c801f0012095c01082790a92003402084ae80234b0c0288d23002100f6004833f007a00640018065007e001c0238049834223ec03f843f0d29011e0038030807b095c01e805900c2012c02981a1258601dc032804704f2277c29140478032000c075403d807a000c022c00900fa2452020c009008200644d1404180d201ca01ec057000d00ee01d82c313b500ee00c8fc505923eea000c003000a0b2400040398032000c1134035803200d416482bf1f8d00c60018914802300641678010803300fc00c40298422001200cc0290072012c0188029007a01240148019008200c4258826b00ca03d4001803b0126011c1858107015e45f4176403d803200c40148065007a06c408b825e807b000c13182cf03d100e6014804b0032009c014820f0062010401c800d05c60ce4394800300c204b4060403980ca03d4001803b012645f4185927b015d00c6014804b067e00640148041000600c48be803900520064020811500960a6c15284b10156013a018c019005203d402080030ece04540a281390f6a012c03080310a9202cc3c3824704f21a6c139809a8063012c14d826b00620a9201cc04b01ea024c1858fa5016500a602280650072010400c800304f600a40269159193e0144167803c80a3000c068404d80720114020802900ca0064001942107e21a6407f800d00a100a6020827b008a00e400c8003009a00340148343004e0b8c4574029805200e2028c143024a42e412f404d829600e2022c0570073010400c827b008a03fc00380391ad6091c12f8051217100e6032803900061cc41598001009a24941678244809b0324006917d013a32a4171404585ba01143988008808b011400c801d0082000c0268013002a0ddc071404d803a0aec5458003005e046c492819f161243444038009054222a437c8352808b0a8c1538019003a03fc020827b051a000c02280090dd61a3c2a48153050202da022c2bb00720114006805513f629b40918a90808b000c017819f091234ca01dc53f03de00ea020c02100320172018c63904bd006600c83d104ae008c00c80298672002200cc2d900320e2c13d803124e9006616c8019219a1dcc003830b00810066010803900060b6400380ff06da0a3400c827104aa0c1c3db8191071207441e6884f1062011401480070072019439886a705a20c8c009404580720194159804504ea0e6429440198042095c00c80f500961bc4040401980060062020c06500060bd41668001008211241094049838e018a017c003013100ae0a3802e801f051c00780208007004c0268003028e00ac017c40b069a010c0a4814100920a5a015c02f028e00ac02f8020805f00ac0108147009a003403d805b012200bc481405f8012003e02181490ece016c1c3800f0112046202bc33f001100ae01582bb01a501261a6804f01ea012c02f88cb0de2117a015c09f00b9000e0158049013e0124015804d00d6184c96183eb07a2000c1188223059a0afc11582291ed5012601592c307d6013403580390c26008412b82610092015c0014049862a0c8c44b88a322da0122015c05d0056015e04280088057013401c806b07d6000c194802104be091c015800d00f601f44cd404d84ba01740108c571846015c037867900990176107800880ab0cc409380550f0246ec94440558d9635ac17280788083001c01a403b80ca001c165401b8076006c004403b804200ec020816b00950106003803b01ea010402586f1043a0132020c0210062019401d80f5258607848a8917d00121f34049808f0fb6231201dc03b0066001c004802103c2004c3e680c3231624340204049817e012411882231eb501063b2807d0982109421e80a91f2640141118f34806700cc010403b804200c4019c16b001100c600388c909da00341af402980960034961804d009e00a41d284e522f100a6025804f009a280401291e105364b0c07a825d23921bc425484df0a6a1312012c2570047020c010401d801a00740108007001200a42cc859523d2013200ec0090186075a00bc04d2852116c35e4007803a00cc0a4814b000e0c6c01d86a70baa07a40094007809e005c0068b27000e00cc011860d0c2a1824012874d04d100962a584130099005e0a2814b001a00742b880070f6a21cc0ab80170b32164c22a945102e2068c2ff847b166e0bc40be87f9004a21348e54017828a003443987b5164e04e40038033002e10742e18184802f05140068873000e00cca05801d0066025c3da800d028a) (q (ReplayFast.packedGroup 3 0x10c00690ec8003000c0098011001201f401380010292149400780f500561bc403a806e8003001407a800900fa004c0308015002e1a3c00e80010015005e004807d003100560098009004e004403a800501ea01f40018257002a478400f85490036005a00fc6f1051243440114005807e007a001c1470006012c19c800501ea018402992c3004a1894010807f087e23ea012c00300960ce418e8024801f003c03240078576001a013c16b00c9006e13c801a804711dc00d40018002142a010c2bb20b1007e0008194803300049a840178002169200ac2d900c9004e0878064802304540324003828e000c15d80070089) (ReplayFast.packedGroup 0 0x2001c00b840b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33764 : (runProg 6 (evenMask 217) (s33764,get4 s33764 0) p33764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7655,(R u1 Z4 1)⟩,⟨(R Z889 u22 22),Z5102,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6721,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R Z7768 u118 118),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1931,(R Z6216 u82 82),Z1931,Z1931⟩,⟨(R Z2881 u24 24),Z6850,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4122 u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1370,(R (R Z5621 u48 48) u112 112),Z1370,Z1370⟩,⟨(R Z2134 u106 106),Z6448,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,(R Z7217 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4540 u48 48) u112 112),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1519,(R (R Z5832 u48 48) u112 112),Z1519,Z1519⟩,⟨Z2366,Z6583,Z2366,Z2366⟩,⟨(R Z3228 u118 118),Z7349,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3539,Z7684,(R u65 Z24 65)⟩,⟨Z969,Z5137,Z969,Z969⟩,⟨Z1817,Z6038,Z1817,Z1817⟩,⟨(R u36 Z2664 36),Z6767,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z272 u22 22),Z3813,Z7836,(R Z272 u22 22)⟩,⟨Z1260,(R Z5312 u84 84),Z1260,Z1260⟩,⟨Z1959,Z6250,Z1959,Z1959⟩,⟨(R u113 Z2956 113),Z6880,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4226 u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R (R Z5683 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2203,Z6483,Z2203,Z2203⟩,⟨Z3112,(R (R Z7246 u82 82) u118 118),Z3112,Z3112⟩⟩,⟨⟨Z721,(R (R Z4634 u48 48) u112 112),Z721,Z721⟩,⟨Z1539,(R (R Z5859 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6619,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7396,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7723,(R u65 Z62 65)⟩,⟨(R Z1045 u22 22),(R (R Z5187 u48 48) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u36 Z1834 36),Z6084,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2718 49),Z6808,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,Z5520,Z1292,Z1292⟩,⟨(R Z2025 u104 104),(R Z6288 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,Z6988,Z2995,Z2995⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4390,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u36 Z2244 36),Z6523,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3152 127),(R Z7286 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4716 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5935,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6670,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z7576 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7745,(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5240 u84 84) u106 106),Z1129,Z1129⟩,⟨Z1905,(R Z6186 u82 82),Z1905,Z1905⟩,⟨(R u63 Z2814 63),Z6830,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1327,(R (R Z5577 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2084,Z6404,Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z7173 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4460,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5801 u106 106),Z1492,Z1492⟩,⟨Z2331,Z6554,Z2331,Z2331⟩,⟨Z3196,Z7320,Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4879 u48 48) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6692,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7633,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7662,(R u1 Z8 1)⟩,⟨Z924,(R (R Z5111 u48 48) u112 112),Z924,Z924⟩,⟨(R u36 Z1773 36),Z6016,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2623 113),(R Z6751 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,Z7788,(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z5289 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z1935 40),(R Z6223 u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2912,(R Z6854 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),(R Z4162 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5636 u106 106),Z1382,Z1382⟩,⟨Z2139,Z6455,Z2139,Z2139⟩,⟨Z3095,(R Z7227 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u74 Z704 74),Z4550,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1527,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1527,Z1527⟩,⟨Z2382,Z6590,Z2382,Z2382⟩,⟨(R u63 Z3235 63),Z7353,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z7688,(R u65 Z28 65)⟩,⟨Z978,Z5147,Z978,Z978⟩,⟨(R u36 Z1822 36),Z6056,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2669,Z6775,Z2669,Z2669⟩⟩,⟨⟨(R u86 Z281 86),Z3823,Z7843,(R u86 Z281 86)⟩,⟨Z1267,(R Z5447 u106 106),Z1267,Z1267⟩,⟨(R (R Z1973 u104 104) u118 118),Z6260,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2969,(R Z6905 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,(R Z5692 u106 106),Z1412,Z1412⟩,⟨Z2218,Z6492,Z2218,Z2218⟩,⟨Z3117,(R Z7252 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u86 Z1543 86),(R (R Z5869 u48 48) u112 112),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2510 49),Z6626,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7431,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7728 u118 118),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R Z5222 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z1838 36),Z6091,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2743 113),Z6817,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1299,Z5533,Z1299,Z1299⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6304,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z3006,Z6997,Z3006,Z3006⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z4406 u48 48) u112 112),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1455,(R (R Z5743 u48 48) u112 112),Z1455,Z1455⟩,⟨(R u76 Z2278 76),Z6532,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3163 127),(R Z7291 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4764 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),(R Z5947 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),Z6676,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z7585,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z139,Z3666,Z7755,Z139⟩,⟨(R Z1154 u24 24),(R Z5247 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1918,(R Z6194 u82 82),Z1918,Z1918⟩,⟨(R u127 Z2834 127),Z6835,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z3982 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,(R (R Z5583 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2093,Z6411,Z2093,Z2093⟩,⟨(R u127 Z3050 127),(R Z7178 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4478,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R (R Z5807 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2343,Z6559,Z2343,Z2343⟩,⟨Z3201,Z7328,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4890 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5988,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6700,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,Z7639,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R Z7676 u118 118),(R u1 Z15 1)⟩,⟨Z940,Z5118,Z940,Z940⟩,⟨Z1791,(R Z6022 u118 118),Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R Z6755 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R Z7794 u118 118),(R u65 Z238 65)⟩,⟨Z1241,(R (R Z5297 u84 84) u106 106),Z1241,Z1241⟩,⟨(R u40 Z1939 40),(R (R Z6228 u82 82) u118 118),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2932 49),Z6870,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4186,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1392,(R (R Z5648 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2147,Z6470,Z2147,Z2147⟩,⟨Z3100,(R Z7234 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z709 74),Z4600,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u86 Z1531 86),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6596 u118 118),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3242 63),Z7361,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7694,(R u65 Z32 65)⟩,⟨Z985,Z5162,Z985,Z985⟩,⟨(R u36 Z1826 36),Z6063,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2695 u84 84),Z6781,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z286,Z3842,(R Z7849 u118 118),Z286⟩,⟨Z1282,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1282,Z1282⟩,⟨Z1977,Z6274,Z1977,Z1977⟩,⟨Z2984,Z6929,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z556 79),Z4336,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1423 76),(R (R Z5704 u48 48) u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨Z3121,(R Z7256 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4678 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1553,Z5879,Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6656,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z7448,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z7735,(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R Z5229 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1885,Z6098,Z1885,Z1885⟩,⟨Z2767,Z6821,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z341 79),Z3876,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1311 u10 10),(R (R Z5555 u48 48) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6312,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R Z3014 u106 106),Z7012,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z610 76),Z4422,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1470,Z5752,Z1470,Z1470⟩,⟨Z2318,Z6538,Z2318,Z2318⟩,⟨Z3175,Z7296,Z3175,Z3175⟩⟩,⟨⟨Z758,Z4818,Z758,Z758⟩,⟨(R u88 Z1643 88),(R Z5963 u82 82),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2537 113),(R Z6682 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u112 112),Z7594,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3697,Z7760,(R u76 Z172 76)⟩,⟨(R u88 Z1161 88),(R Z5256 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1923,(R Z6200 u82 82),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6839,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4006,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,Z5595,Z1355,Z1355⟩,⟨Z2104,Z6428,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7185 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4510,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5813 u48 48) u112 112),Z1503,Z1503⟩,⟨Z2348,(R Z6564 u118 118),Z2348,Z2348⟩,⟨Z3215,Z7332,Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4900 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1730,Z5994,Z1730,Z1730⟩,⟨(R u113 Z2575 113),Z6706,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,Z7643,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7680 u118 118),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5127,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1812 u100 100),Z6027,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,(R (R Z6762 u82 82) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z262,Z3792,Z7814,Z262⟩,⟨Z1254,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1254,Z1254⟩,⟨Z1943,Z6242,Z1943,Z1943⟩,⟨(R u113 Z2947 113),(R Z6876 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,(R Z4210 u84 84),Z512,Z512⟩,⟨Z1396,Z5661,Z1396,Z1396⟩,⟨(R Z2162 u10 10),Z6476,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3108,(R Z7238 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z714 74),Z4612,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u86 Z1535 86),(R (R Z5853 u48 48) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6610,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),Z7392,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7702,(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6078,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6788,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z290 86),Z3854,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,Z5509,Z1287,Z1287⟩,⟨Z2016,Z6282,Z2016,Z2016⟩,⟨Z2989,Z6977,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4370,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u76 Z1430 76),Z5723,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z7279 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4708,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5907,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6663,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7567,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7739 u118 118),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5235 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1897,(R Z6174 u82 82),Z1897,Z1897⟩,⟨(R Z2777 u22 22),Z6826,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z349,Z3881,Z349,Z349⟩,⟨(R u74 Z1320 74),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u40 Z2046 40),Z6340,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3018,Z7027,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R Z5797 u106 106),Z1480,Z1480⟩,⟨Z2327,Z6547,Z2327,Z2327⟩,⟨Z3188,Z7303,Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4855 u48 48) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1659,Z5970,Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6687,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,Z7624,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3706,(R Z7764 u118 118),(R u1 Z199 1)⟩,⟨Z1181,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1181,Z1181⟩,⟨(R u40 Z1927 40),(R Z6211 u82 82),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2852 127),Z6844,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4024 u106 106),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1363,(R Z5601 u106 106),Z1363,Z1363⟩,⟨Z2122,Z6439,Z2122,Z2122⟩,⟨Z3071,(R Z7191 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z692 u10 10),Z4522,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1510,(R Z5817 u106 106),Z1510,Z1510⟩,⟨Z2356,Z6571,Z2356,Z2356⟩,⟨(R Z3224 u118 118),Z7340,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z885 u22 22),(R Z5064 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6000,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),(R Z6714 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7648,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7656,(R u1 Z5 1)⟩,⟨Z917,Z5103,Z917,Z917⟩,⟨(R u36 Z1770 36),Z6011,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2619,Z6728,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7771,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5282 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z1932,(R Z6218 u82 82),Z1932,Z1932⟩,⟨(R u88 Z2892 88),Z6851,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5623,Z1371,Z1371⟩,⟨Z2135,Z6450,Z2135,Z2135⟩,⟨Z3092,(R Z7222 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z697 u10 10),Z4542,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1521 u22 22),(R (R Z5833 u48 48) u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2367,Z6584,Z2367,Z2367⟩,⟨(R Z3229 u118 118),Z7350,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7685 u118 118),(R u65 Z25 65)⟩,⟨Z972,Z5139,Z972,Z972⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6040,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2665,Z6768,Z2665,Z2665⟩⟩,⟨⟨(R Z273 u22 22),Z3814,Z7837,(R Z273 u22 22)⟩,⟨Z1262,Z5418,Z1262,Z1262⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,⟨(R u113 Z2958 113),(R Z6881 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4228 u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1405,(R Z5688 u106 106),Z1405,Z1405⟩,⟨Z2212,Z6484,Z2212,Z2212⟩,⟨Z3113,(R Z7247 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4636 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1540 86),(R (R Z5863 u48 48) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6620,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7424,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3593,Z7724,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1046 u22 22),(R (R Z5188 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6087,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u49 Z2719 49),Z6809,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1293,Z5521,Z1293,Z1293⟩,⟨(R Z2027 u104 104),Z6290,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,Z6989,Z2998,Z2998⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4398,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1442 u84 84),(R Z5736 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2245,(R Z6527 u118 118),Z2245,Z2245⟩,⟨(R u127 Z3153 127),(R Z7287 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4718 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1606,Z5938,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6672,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z7577,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R Z7746 u118 118),(R u65 Z128 65)⟩,⟨Z1141,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1141,Z1141⟩,⟨Z1906,(R Z6188 u82 82),Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6831,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3886,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u74 Z1330 74),Z5580,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2086,Z6407,Z2086,Z2086⟩,⟨(R u63 Z3037 63),(R Z7175 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4462,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z5802,Z1494,Z1494⟩,⟨Z2338,Z6555,Z2338,Z2338⟩,⟨Z3197,Z7321,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z792 79),(R Z4883 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5984,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6695 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7634,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z7665 u118 118),(R u1 Z9 1)⟩,⟨Z934,Z5114,Z934,Z934⟩,⟨(R u36 Z1774 36),Z6018,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2624 113),(R Z6752 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3745,Z7790,(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z1936 40),(R Z6224 u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2920 49),Z6855,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5639 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2141,Z6456,Z2141,Z2141⟩,⟨Z3096,(R Z7228 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z706,Z4592,Z706,Z706⟩,⟨(R u86 Z1528 86),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2383,Z6591,Z2383,Z2383⟩,⟨(R u63 Z3238 63),Z7357,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,Z7689,(R u65 Z29 65)⟩,⟨Z979,Z5157,Z979,Z979⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6059,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2678,Z6776,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z283 86),Z3829,(R Z7844 u118 118),(R u86 Z283 86)⟩,⟨Z1268,Z5453,Z1268,Z1268⟩,⟨(R (R Z1974 u104 104) u118 118),Z6262,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2977,(R Z6914 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1415 u12 12),(R (R Z5694 u48 48) u112 112),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2219,Z6494,Z2219,Z2219⟩,⟨Z3118,(R Z7253 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u86 Z1544 86),(R (R Z5870 u48 48) u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2511 49),Z6628,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7432 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3614,Z7729,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u86 Z1053 86),(R Z5223 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6818,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1301,(R (R Z5538 u48 48) u112 112),Z1301,Z1301⟩,⟨(R u40 Z2033 40),Z6308,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3009,(R Z6999 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4410,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1456,(R (R Z5747 u48 48) u112 112),Z1456,Z1456⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6534,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1629,Z5954,Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6678,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z7587,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z7756,Z141⟩,⟨(R u88 Z1156 88),(R Z5249 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1919,(R Z6195 u82 82),Z1919,Z1919⟩,⟨(R u127 Z2837 127),Z6836,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3994,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,⟨Z2095,Z6412,Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z7180 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4498 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z5808,Z1499,Z1499⟩,⟨Z2344,Z6560,Z2344,Z2344⟩,⟨Z3209,Z7329,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4894 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z6702 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,Z7640,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,Z7677,(R u1 Z16 1)⟩,⟨Z941,(R Z5120 u106 106),Z941,Z941⟩,⟨Z1808,(R Z6023 u118 118),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6759 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7795,(R u65 Z239 65)⟩,⟨Z1242,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1242,Z1242⟩,⟨(R u40 Z1940 40),(R Z6230 u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2940 113),Z6873,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4188,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1393,Z5654,Z1393,Z1393⟩,⟨Z2148,Z6471,Z2148,Z2148⟩,⟨Z3101,(R Z7235 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z710 74),Z4601,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1532,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1532,Z1532⟩,⟨(R (R Z2396 u106 106) u112 112),Z6600,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3244 63),Z7367,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7695 u118 118),(R u65 Z34 65)⟩,⟨Z986,Z5164,Z986,Z986⟩,⟨(R u36 Z1827 36),Z6064,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6782,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z287 86),Z3845,Z7850,(R u86 Z287 86)⟩,⟨Z1283,(R (R Z5495 u48 48) u112 112),Z1283,Z1283⟩,⟨(R u40 Z1978 40),Z6278,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2986,Z6935,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4354 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,Z5707,Z1424,Z1424⟩,⟨Z2230,Z6504,Z2230,Z2230⟩,⟨Z3122,(R Z7260 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4680 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5887 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2521 49),Z6659,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3262 127),Z7450,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7736,(R u1 Z102 1)⟩,⟨Z1063,(R Z5230 u84 84),Z1063,Z1063⟩,⟨Z1892,Z6100,Z1892,Z1892⟩,⟨Z2774,Z6823,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z343 79),Z3878,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1315,Z5558,Z1315,Z1315⟩,⟨(R u40 Z2040 40),Z6320,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3015 u106 106),Z7013,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z611 76),Z4426,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1471,(R Z5789 u106 106),Z1471,Z1471⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨Z3177,Z7297,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4822 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u88 Z1647 88),(R Z5964 u82 82),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2538 113),(R Z6683 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7596,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3701,(R Z7761 u118 118),(R u76 Z178 76)⟩,⟨(R u88 Z1162 88),(R Z5257 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1924,(R Z6202 u82 82),Z1924,Z1924⟩,⟨(R u127 Z2847 127),Z6840,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4008,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,Z5596,Z1356,Z1356⟩,⟨Z2108,Z6430,Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,Z4511,Z669,Z669⟩,⟨Z1504,Z5814,Z1504,Z1504⟩,⟨Z2353,Z6566,Z2353,Z2353⟩,⟨Z3216,Z7333,Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5059 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1737,Z5995,Z1737,Z1737⟩,⟨(R (R Z2593 u82 82) u118 118),Z6707,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3395,Z7644,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7681,(R u65 Z21 65)⟩,⟨(R Z965 u84 84),(R Z5131 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1813 u100 100),Z6028,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2653 36),(R Z6763 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R Z7817 u118 118),(R Z268 u22 22)⟩,⟨Z1256,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1256,Z1256⟩,⟨Z1944,Z6243,Z1944,Z1944⟩,⟨(R u113 Z2952 113),Z6877,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4218 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,Z5662,Z1398,Z1398⟩,⟨Z2191,Z6479,Z2191,Z2191⟩,⟨Z3109,(R Z7243 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z715 74),Z4620,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1536,Z5854,Z1536,Z1536⟩,⟨Z2401,Z6611,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7393 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7708,(R u1 Z41 1)⟩,⟨Z1037,(R Z5176 u106 106),Z1037,Z1037⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6079,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2700,Z6790,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z292 86),Z3858,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1288,Z5510,Z1288,Z1288⟩,⟨Z2019,Z6283,Z2019,Z2019⟩,⟨Z2990,Z6978,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),Z4371,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1432 76),Z5724,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z7282 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4710 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5911,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6664,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7568,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7740,(R u65 Z117 65)⟩,⟨(R u86 Z1110 86),(R Z5236 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1899,(R Z6176 u82 82),Z1899,Z1899⟩,⟨(R Z2778 u22 22),(R Z6827 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨Z1321,(R Z5571 u106 106),Z1321,Z1321⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6344 u118 118),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u63 Z3024 63),(R Z7029 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4454 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1483,Z1483⟩,⟨Z2328,Z6548,Z2328,Z2328⟩,⟨Z3190,Z7304,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z786 79),(R Z4869 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5972,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6688,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,Z7626,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3710,Z7765,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5265 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z1928 40),(R Z6212 u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2855,Z6845,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4034 u48 48) u112 112),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1364,(R (R Z5604 u48 48) u112 112),Z1364,Z1364⟩,⟨(R Z2130 u106 106),Z6440,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R Z7199 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z693 u10 10),Z4524,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1512,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1512,Z1512⟩,⟨Z2357,Z6572,Z2357,Z2357⟩,⟨(R Z3225 u118 118),(R Z7341 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5066 u84 84) u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1761 u100 100),Z6006,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2607 49),Z6715,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,Z7649,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7657,(R u1 Z6 1)⟩,⟨Z922,Z5104,Z922,Z922⟩,⟨(R u36 Z1771 36),Z6012,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2621 113),(R Z6748 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3737,Z7782,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5283 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z1933,(R Z6220 u82 82),Z1933,Z1933⟩,⟨(R u88 Z2903 88),Z6852,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R Z5633 u106 106),Z1376,Z1376⟩,⟨Z2137,Z6452,Z2137,Z2137⟩,⟨Z3093,(R Z7224 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u74 Z702 74),Z4544,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1522 u22 22),(R (R Z5834 u48 48) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2368,Z6587,Z2368,Z2368⟩,⟨(R u63 Z3233 63),(R Z7351 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,Z7686,(R u65 Z26 65)⟩,⟨Z973,(R (R Z5144 u48 48) u112 112),Z973,Z973⟩,⟨(R u36 Z1820 36),Z6052,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2666 36),Z6769,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z275,Z3816,Z7839,Z275⟩,⟨Z1264,Z5419,Z1264,Z1264⟩,⟨(R (R Z1971 u104 104) u118 118),Z6255,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2961,Z6882,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4232 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1407,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1407,Z1407⟩,⟨Z2214,(R Z6488 u118 118),Z2214,Z2214⟩,⟨Z3114,(R Z7248 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u86 Z1541 86),(R (R Z5864 u48 48) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7426,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7726,(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),(R (R Z5189 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6088,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2738 113),Z6813,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3864,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1295,Z5523,Z1295,Z1295⟩,⟨(R Z2028 u104 104),Z6292,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,Z6993,Z3002,Z3002⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4400,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1447,(R (R Z5739 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u36 Z2250 36),(R Z6528 u118 118),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3154 127),(R Z7289 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4720 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1619,Z5939,Z1619,Z1619⟩,⟨(R u113 Z2531 113),Z6674,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7578,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7747,(R u65 Z129 65)⟩,⟨Z1142,(R Z5244 u84 84),Z1142,Z1142⟩,⟨Z1911,(R Z6190 u82 82),Z1911,Z1911⟩,⟨(R u63 Z2824 63),Z6833,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z3959 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u74 Z1333 74),(R (R Z5581 u48 48) u112 112),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2089,Z6408,Z2089,Z2089⟩,⟨(R u127 Z3045 127),(R Z7176 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R (R Z5803 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2339,Z6556,Z2339,Z2339⟩,⟨Z3199,Z7322,Z3199,Z3199⟩⟩,⟨⟨Z811,(R (R (R Z4885 u48 48) u106 106) u112 112),Z811,Z811⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6696 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,Z7635,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,Z7673,(R u1 Z11 1)⟩,⟨Z935,Z5115,Z935,Z935⟩,⟨(R u36 Z1775 36),Z6019,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u113 Z2632 113),(R Z6753 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7791,(R u65 Z233 65)⟩,⟨Z1235,(R (R Z5295 u84 84) u106 106),Z1235,Z1235⟩,⟨(R u40 Z1937 40),(R (R Z6226 u82 82) u118 118),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2921 49),(R Z6861 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z4174 u48 48) u112 112),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1389,(R (R Z5643 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2142,Z6460,Z2142,Z2142⟩,⟨Z3097,(R Z7232 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z707,(R Z4593 u106 106),Z707,Z707⟩,⟨Z1529,(R Z5845 u106 106),Z1529,Z1529⟩,⟨Z2384,Z6592,Z2384,Z2384⟩,⟨(R u63 Z3239 63),Z7359,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,Z7692,(R u65 Z30 65)⟩,⟨Z980,(R Z5158 u106 106),Z980,Z980⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6060,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2684,(R Z6777 u118 118),Z2684,Z2684⟩⟩,⟨⟨Z284,Z3830,Z7845,Z284⟩,⟨Z1273,(R (R Z5460 u48 48) u112 112),Z1273,Z1273⟩,⟨(R Z1975 u118 118),Z6264,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2978,Z6920,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),(R Z4242 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1416,(R (R Z5698 u48 48) u112 112),Z1416,Z1416⟩,⟨Z2223,Z6495,Z2223,Z2223⟩,⟨Z3119,(R Z7254 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z737 15),(R Z4664 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u86 Z1546 86),(R (R Z5871 u48 48) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2514 49),Z6654,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z7441,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7730 u118 118),Z88⟩,⟨(R u86 Z1057 86),(R Z5224 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1873,(R Z6095 u118 118),Z1873,Z1873⟩,⟨(R u113 Z2745 113),Z6819,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1303,Z5541,Z1303,Z1303⟩,⟨(R u40 Z2034 40),Z6310,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3012 u106 106),Z7000,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z608 76),Z4418,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1464,(R (R Z5748 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2295,Z6535,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7294,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4782 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1630 u24 24),Z5956,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),Z6679,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),Z7588,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3670,Z7758,(R u36 Z160 36)⟩,⟨(R u88 Z1158 88),(R (R Z5251 u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1920,(R Z6196 u82 82),Z1920,Z1920⟩,⟨(R u127 Z2840 127),(R Z6837 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3998,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1349,Z5589,Z1349,Z1349⟩,⟨Z2096,Z6416,Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z7183 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4500 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5811 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2345,(R Z6562 u118 118),Z2345,Z2345⟩,⟨Z3210,(R Z7330 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4898 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1723 36),Z5991,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2569 113),(R Z6703 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7641 u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7678,(R u1 Z18 1)⟩,⟨Z960,(R (R Z5123 u48 48) u112 112),Z960,Z960⟩,⟨Z1809,(R Z6024 u118 118),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6760 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3773,Z7808,Z244⟩,⟨Z1247,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1247,Z1247⟩,⟨Z1941,(R Z6232 u82 82),Z1941,Z1941⟩,⟨(R u113 Z2943 113),Z6874,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4198 u84 84),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1394,(R Z5656 u106 106),Z1394,Z1394⟩,⟨Z2150,Z6472,Z2150,Z2150⟩,⟨Z3105,(R (R Z7236 u82 82) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z712,(R (R Z4606 u48 48) u112 112),Z712,Z712⟩,⟨Z1533,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1533,Z1533⟩,⟨(R (R Z2397 u106 106) u112 112),Z6607,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7375 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7696,(R u1 Z36 1)⟩,⟨Z990,(R (R Z5168 u48 48) u112 112),Z990,Z990⟩,⟨(R u36 Z1828 36),Z6067,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6783,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z288,Z3847,(R Z7851 u118 118),Z288⟩,⟨Z1285,(R (R Z5499 u48 48) u112 112),Z1285,Z1285⟩,⟨(R u40 Z1983 40),Z6279,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2987,Z6959,Z2987,Z2987⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4356 u48 48) u112 112),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u76 Z1426 76),(R Z5718 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2236,Z6511,Z2236,Z2236⟩,⟨Z3123,(R Z7262 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4694 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5895,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),Z6660,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),Z7458,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7737,(R u1 Z104 1)⟩,⟨Z1075,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1075,Z1075⟩,⟨Z1894,(R Z6170 u82 82),Z1894,Z1894⟩,⟨(R Z2775 u22 22),Z6824,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3879,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u74 Z1317 74),(R (R Z5562 u48 48) u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6330,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R Z3016 u106 106),(R Z7014 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z616 76),Z4434,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1478,(R (R Z5792 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2321,Z6540,Z2321,Z2321⟩,⟨Z3182,Z7299,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4834 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1650 88),Z5966,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2540 113),(R Z6684 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z7600,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3703,Z7762,(R (R Z190 u84 84) u100 100)⟩,⟨Z1167,(R Z5259 u84 84),Z1167,Z1167⟩,⟨(R u40 Z1925 40),(R Z6204 u82 82),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2849 127),Z6842,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4014,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1357,Z5597,Z1357,Z1357⟩,⟨Z2109,Z6432,Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R Z7187 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨Z1506,Z5815,Z1506,Z1506⟩,⟨Z2354,Z6567,Z2354,Z2354⟩,⟨Z3219,Z7338,Z3219,Z3219⟩⟩,⟨⟨Z878,(R Z5061 u84 84),Z878,Z878⟩,⟨Z1757,Z5996,Z1757,Z1757⟩,⟨Z2594,Z6708,Z2594,Z2594⟩,⟨Z3405,Z7646,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7682,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5134 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1814 u100 100),(R Z6034 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2654,Z6764,Z2654,Z2654⟩⟩,⟨⟨(R Z270 u22 22),Z3810,Z7833,(R Z270 u22 22)⟩,⟨Z1257,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1257,Z1257⟩,⟨Z1955,Z6246,Z1955,Z1955⟩,⟨(R u113 Z2953 113),Z6878,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4220 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1399,(R (R Z5676 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2193,Z6480,Z2193,Z2193⟩,⟨Z3110,(R Z7244 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u74 Z716 74),(R Z4624 u106 106),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u86 Z1537 86),(R (R Z5857 u48 48) u112 112),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7394,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,Z7709,(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5179 u48 48) u112 112),Z1038,Z1038⟩,⟨(R u36 Z1832 36),Z6080,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2706 49),Z6806,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3859,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1289,Z5512,Z1289,Z1289⟩,⟨Z2022,Z6284,Z2022,Z2022⟩,⟨Z2991,(R Z6980 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z600 76),Z4378,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1433,(R (R Z5728 u48 48) u112 112),Z1433,Z1433⟩,⟨Z2241,Z6519,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7283 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4712 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5915,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6667 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7569,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7743,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5238 u84 84),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1900,(R Z6182 u82 82),Z1900,Z1900⟩,⟨(R Z2779 u22 22),Z6828,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u40 Z366 40),Z3883,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u74 Z1324 74),(R (R Z5573 u48 48) u112 112),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6348,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u63 Z3025 63),(R Z7032 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4456 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R Z5799 u106 106),Z1490,Z1490⟩,⟨Z2329,Z6551,Z2329,Z2329⟩,⟨Z3194,(R Z7305 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4872 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6690,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7629,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3718,(R Z7766 u118 118),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5266 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1929,(R Z6214 u82 82),Z1929,Z1929⟩,⟨Z2859,(R Z6846 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4036 u48 48) u112 112),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1366,Z5606,Z1366,Z1366⟩,⟨(R Z2131 u106 106),(R Z6443 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z694 u10 10),Z4534,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1513,(R (R Z5824 u48 48) u112 112),Z1513,Z1513⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,⟨Z3226,Z7342,Z3226,Z3226⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5069 u48 48) u84 84) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6007,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2608 49),Z6719,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,(R Z7650 u118 118),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z7659,(R u1 Z7 1)⟩,⟨Z923,Z5106,Z923,Z923⟩,⟨(R u36 Z1772 36),Z6015,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2622 113),(R Z6749 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,Z7787,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z1934,(R Z6222 u82 82),Z1934,Z1934⟩,⟨(R (R Z2906 u104 104) u118 118),Z6853,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1381,Z1381⟩,⟨Z2138,Z6454,Z2138,Z2138⟩,⟨Z3094,(R Z7226 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z703 74),Z4546,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1525 u22 22),(R Z5838 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2369 u48 48),Z6588,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3234 63),Z7352,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,(R Z7687 u118 118),(R u65 Z27 65)⟩,⟨Z974,Z5146,Z974,Z974⟩,⟨(R u36 Z1821 36),Z6054,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2667 36),Z6774,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u86 Z276 86),Z3817,Z7841,(R u86 Z276 86)⟩,⟨Z1265,Z5430,Z1265,Z1265⟩,⟨(R Z1972 u104 104),Z6256,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2965,(R Z6901 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4234 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1409,(R Z5691 u106 106),Z1409,Z1409⟩,⟨Z2217,Z6490,Z2217,Z2217⟩,⟨Z3115,(R Z7251 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z730 15),(R Z4654 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1542,(R (R Z5865 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z7429,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3602,Z7727,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u86 Z1051 86),Z5192,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6090,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2739 113),Z6815,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1297,Z5531,Z1297,Z1297⟩,⟨Z2029,Z6300,Z2029,Z2029⟩,⟨Z3004,Z6996,Z3004,Z3004⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4404,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1452,Z5741,Z1452,Z1452⟩,⟨(R u36 Z2256 36),Z6530,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3162 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4722,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),Z5943,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),Z6675,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7583,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7754,(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R Z5245 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1912,(R Z6192 u82 82),Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6834,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3967,Z390,Z390⟩,⟨(R Z1336 u82 82),(R (R Z5582 u48 48) u112 112),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2090,Z6410,Z2090,Z2090⟩,⟨(R u127 Z3049 127),(R Z7177 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,Z5804,Z1496,Z1496⟩,⟨Z2342,Z6558,Z2342,Z2342⟩,⟨Z3200,Z7324,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4889,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5987,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6698,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7638,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7674,(R u1 Z12 1)⟩,⟨Z936,Z5116,Z936,Z936⟩,⟨Z1783,Z6020,Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z6754 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7793,(R u65 Z237 65)⟩,⟨Z1236,(R (R Z5296 u84 84) u106 106),Z1236,Z1236⟩,⟨(R u40 Z1938 40),(R (R Z6227 u82 82) u118 118),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2927 49),Z6869,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4176 u48 48) u112 112),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1390,(R (R Z5647 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2144,Z6464,Z2144,Z2144⟩,⟨Z3099,(R Z7233 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u74 Z708 74),(R Z4596 u106 106),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1530,(R Z5846 u106 106),Z1530,Z1530⟩,⟨Z2394,(R Z6595 u118 118),Z2394,Z2394⟩,⟨(R u63 Z3241 63),(R Z7360 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,Z7693,(R u65 Z31 65)⟩,⟨Z984,(R (R Z5161 u48 48) u112 112),Z984,Z984⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6062,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2694 u100 100),Z6778,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u86 Z285 86),Z3832,Z7847,(R u86 Z285 86)⟩,⟨Z1274,(R Z5474 u106 106),Z1274,Z1274⟩,⟨(R (R Z1976 u104 104) u118 118),Z6270,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2981,Z6921,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),(R Z4246 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1421,(R (R Z5702 u48 48) u112 112),Z1421,Z1421⟩,⟨Z2224,Z6496,Z2224,Z2224⟩,⟨Z3120,(R (R Z7255 u82 82) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z739 15),(R Z4672 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1549,Z5875,Z1549,Z1549⟩,⟨(R u49 Z2515 49),Z6655,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7444,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7731,(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R (R Z5228 u84 84) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1879,(R Z6096 u118 118),Z1879,Z1879⟩,⟨(R Z2750 u118 118),Z6820,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1306,(R Z5552 u106 106),Z1306,Z1306⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6311,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3013,Z7011,Z3013,Z3013⟩⟩,⟨⟨(R u76 Z609 76),Z4419,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1465,(R (R Z5749 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z7295,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4809 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1631 u24 24),(R Z5962 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),Z6680,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z7592,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3692,Z7759,(R Z162 u12 12)⟩,⟨(R u88 Z1159 88),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1922,(R Z6199 u82 82),Z1922,Z1922⟩,⟨(R u127 Z2841 127),Z6838,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨Z1350,(R Z5591 u106 106),Z1350,Z1350⟩,⟨Z2099,Z6420,Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z7184 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1501,(R (R Z5812 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2347,(R Z6563 u118 118),Z2347,Z2347⟩,⟨Z3213,Z7331,Z3213,Z3213⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4899 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1729,Z5992,Z1729,Z1729⟩,⟨(R u113 Z2570 113),(R Z6704 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7642,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7679,(R u65 Z19 65)⟩,⟨Z962,Z5125,Z962,Z962⟩,⟨Z1810,Z6026,Z1810,Z1810⟩,⟨Z2645,(R Z6761 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3774,(R Z7810 u118 118),Z247⟩,⟨Z1248,(R Z5306 u84 84),Z1248,Z1248⟩,⟨Z1942,Z6234,Z1942,Z1942⟩,⟨(R u113 Z2946 113),Z6875,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z4199 u84 84),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1395,(R (R Z5659 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2153,Z6474,Z2153,Z2153⟩,⟨Z3106,(R Z7237 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z713,(R (R Z4608 u48 48) u112 112),Z713,Z713⟩,⟨(R u86 Z1534 86),(R Z5850 u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2399 u106 106),Z6608,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),Z7389,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,Z7700,(R u1 Z38 1)⟩,⟨(R Z995 u24 24),Z5169,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6068,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6784,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z289 86),Z3849,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1286,(R (R Z5503 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2015,Z6280,Z2015,Z2015⟩,⟨Z2988,Z6972,Z2988,Z2988⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4360,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1427,(R (R Z5721 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨Z3124,(R Z7264 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4696 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5903,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6662,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z7485,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7738,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5234 u84 84),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1896,(R Z6172 u82 82),Z1896,Z1896⟩,⟨(R Z2776 u22 22),Z6825,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1318,(R Z5567 u106 106),Z1318,Z1318⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6336,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R Z3017 u106 106),Z7015,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨Z1479,(R Z5796 u106 106),Z1479,Z1479⟩,⟨Z2326,Z6546,Z2326,Z2326⟩,⟨Z3186,Z7301,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4845 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1655,Z5968,Z1655,Z1655⟩,⟨Z2541,Z6686,Z2541,Z2541⟩,⟨Z3320,Z7602,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3704,Z7763,Z194⟩,⟨Z1174,(R (R Z5261 u84 84) u106 106),Z1174,Z1174⟩,⟨(R u40 Z1926 40),(R Z6210 u82 82),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2850 127),Z6843,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4016,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z5599,Z1362,Z1362⟩,⟨Z2121,Z6436,Z2121,Z2121⟩,⟨Z3068,(R Z7190 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z685,Z4518,Z685,Z685⟩,⟨Z1507,Z5816,Z1507,Z1507⟩,⟨Z2355,Z6568,Z2355,Z2355⟩,⟨Z3222,Z7339,Z3222,Z3222⟩⟩,⟨⟨Z879,(R Z5062 u84 84),Z879,Z879⟩,⟨(R (R Z1759 u100 100) u106 106),Z5999,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R Z6712 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7647,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R Z7683 u118 118),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z5136,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1815 u100 100),(R Z6036 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2657 36),Z6766,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R Z271 u22 22),Z3811,Z7834,(R Z271 u22 22)⟩,⟨Z1259,(R Z5310 u84 84),Z1259,Z1259⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,⟨(R u113 Z2955 113),(R Z6879 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4224 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1401,Z5679,Z1401,Z1401⟩,⟨Z2197,Z6482,Z2197,Z2197⟩,⟨Z3111,(R Z7245 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z717,Z4628,Z717,Z717⟩,⟨Z1538,(R (R Z5858 u48 48) u112 112),Z1538,Z1538⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7395 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z7710 u118 118),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R (R Z5183 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u36 Z1833 36),Z6082,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2707 49),Z6807,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z295,Z3860,Z295,Z295⟩,⟨Z1290,(R Z5514 u106 106),Z1290,Z1290⟩,⟨(R Z2024 u104 104),(R Z6286 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,Z6981,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z601 76),Z4386,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1436 76),(R Z5732 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2242,Z6522,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z7284 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4714 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5931,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6668 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7573,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7744,(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5239 u84 84),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1901,(R Z6184 u82 82),Z1901,Z1901⟩,⟨Z2806,Z6829,Z2806,Z2806⟩⟩,⟨⟨(R u40 Z368 40),Z3884,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u74 Z1326 74),Z5576,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z7036 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R Z5800 u106 106),Z1491,Z1491⟩,⟨Z2330,Z6552,Z2330,Z2330⟩,⟨Z3195,Z7306,Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4876 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6691,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3722,Z7767,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z1930,(R Z6215 u82 82),Z1930,Z1930⟩,⟨(R u40 Z2871 40),Z6847,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4042,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1369,Z5607,Z1369,Z1369⟩,⟨(R Z2133 u106 106),(R Z6444 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z7216 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z695,(R (R Z4538 u48 48) u112 112),Z695,Z695⟩,⟨Z1516,(R (R Z5828 u48 48) u112 112),Z1516,Z1516⟩,⟨Z2365,Z6580,Z2365,Z2365⟩,⟨(R Z3227 u118 118),Z7343,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z888,(R Z5072 u84 84),Z888,Z888⟩,⟨(R Z1763 u106 106),Z6008,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2609 49),Z6720,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,Z7651,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33764 ok33764)
