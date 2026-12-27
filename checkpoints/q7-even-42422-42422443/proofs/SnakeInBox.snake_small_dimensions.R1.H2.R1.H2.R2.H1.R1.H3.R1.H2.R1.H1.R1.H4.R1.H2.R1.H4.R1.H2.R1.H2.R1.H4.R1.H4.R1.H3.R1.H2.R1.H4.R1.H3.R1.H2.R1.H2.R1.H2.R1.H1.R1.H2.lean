import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s20165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135006073083625524) (lf 57349) (lf 57349)) (node (lf 11745452199) (lf 963869283820683316) (lf 11745452199) (lf 11745452199)) (node (lf 1827035) (lf 945853783786160178) (lf 1827035) (lf 1827035)) (lf 8658067521)) (node (node (lf 1155085) (lf 837768490630152208) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 105012487815176) (lf 135802102669463) (lf 135802102669463)) (lf 1621357445551800420) (lf 3326247)) (node (node (lf 3691192343) (lf 117653516173336) (lf 3691192343) (lf 3691192343)) (node (lf 106115557138589) (lf 122607492431922) (lf 106115557138589) (lf 106115557138589)) (lf 9224480056519836713138) (lf 3178845)) (node (node (lf 1269903) (lf 119858847760436) (lf 1269903) (lf 1269903)) (node (lf 15839346828) (lf 7748461248061741924360) (lf 15839346828) (lf 15839346828)) (lf 2056315) (lf 119857706909712))) (node (node (node (lf 1597587) (lf 105564055797824) (lf 1597587) (lf 1597587)) (node (lf 102816619602099) (lf 1116992771199991862) (lf 102816619602099) (lf 102816619602099)) (node (lf 1925349) (lf 9002857885863061717048) (lf 1925349) (lf 1925349)) (lf 3260675)) (node (node (lf 1140973575) (lf 837755296490422296) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023577) (lf 1004411577950584844) (lf 66524816023577) (lf 66524816023577)) (lf 16846250187) (lf 3359031)) (node (node (lf 48932092846089) (lf 102265050841116) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 1099000916973879352) (lf 1564855) (lf 1564855)) (lf 16980549861) (lf 3260777)) (node (node (lf 6509830161) (lf 138550948364346) (lf 6509830161) (lf 6509830161)) (node (lf 16309248211) (lf 6936804511016068513804) (lf 16309248211) (lf 16309248211)) (lf 16846119099) (lf 13087014936))) (node (node (node (lf 1105927) (lf 119857707090010) (lf 1105927) (lf 1105927)) (node (lf 4094107701) (lf 105560633245760) (lf 4094107701) (lf 4094107701)) (node (lf 860261) (lf 1044938474622844988) (lf 860261) (lf 860261)) (lf 3375377)) (node (node (lf 5570256915) (lf 786456) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 1099000914557960212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2072813) (lf 3506497)) (node (node (lf 12550627467) (lf 7084387479601361141788) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 127556167467076) (lf 1663171) (lf 1663171)) (lf 16577880279) (lf 3277173)) (node (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108007568553951430) (lf 846758098370002964) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719037) (lf 11678277678))) (node (node (node (lf 13745036271621) (lf 136347495104528) (lf 13745036271621) (lf 13745036271621)) (node (lf 846777897163571348) (lf 136347495825504) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7986798663) (lf 1099008059235991620) (lf 7986798663) (lf 7986798663)) (lf 3359007)) (node (node (lf 10182728842672787832836) (lf 1135006070465789976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311925) (lf 1062954526560845862) (lf 68723839311925) (lf 68723839311925)) (lf 1657395039200706664) (lf 3260747)) (node (node (lf 103914386137229) (lf 9298275991627431346204) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630345) (lf 1099000918718709842) (lf 1630345) (lf 1630345)) (lf 113643491687329514818043960) (lf 3359103)) (node (node (lf 12550758539) (lf 1116988373153349678) (lf 12550758539) (lf 12550758539)) (node (lf 138003407855771) (lf 828755794488393770) (lf 138003407855771) (lf 138003407855771)) (lf 2105583) (lf 786499)))) (node (node (node (node (lf 90119) (lf 107214598307894) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 1135006070466150452) (lf 16040452263) (lf 16040452263)) (node (lf 12986944728738600517664) (lf 909824987169898546) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 8657969249)) (node (node (lf 1206980094371930122) (lf 1116992771199516688) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653869361651826838) (lf 1004418174752014344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136355080093924) (lf 3260715)) (node (node (lf 5838921751) (lf 1117010363385823256) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472861) (lf 1004418177570586674) (lf 139101174472861) (lf 139101174472861)) (lf 13724918087124272316468) (lf 3440993)) (node (node (lf 1826967) (lf 138550545711156) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339913230) (lf 846751502642413576) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255332443) (lf 1335320))) (node (node (node (lf 73733) (lf 117660831105102) (lf 73733) (lf 73733)) (node (lf 8929061901273753084066) (lf 9298023806540972556346) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925351) (lf 101161244327992) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 11745222795) (lf 85768349646872) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184565) (lf 1004393986301149204) (lf 136902151184565) (lf 136902151184565)) (lf 1941613) (lf 3522871)) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 1004418178241675324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023543) (lf 3195245)) (node (node (lf 1368227) (lf 12885688384) (lf 1368227) (lf 1368227)) (node (lf 1720468) (lf 846753700323491852) (lf 1720468) (lf 1720468)) (lf 68727732019293) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 13087146080) (lf 4765048839) (lf 4765048839)) (node (lf 4094074901) (lf 1135012667536048192) (lf 4094074901) (lf 4094074901)) (node (lf 7852564549) (lf 1062952873400926268) (lf 7852564549) (lf 7852564549)) (lf 3522833)) (node (node (lf 12013707411) (lf 95662746484760) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1004400584578973734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7584210991) (lf 3195205)) (node (node (lf 33537051025421) (lf 9297996768450533867548) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459221259480481796) (lf 134153237332036) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577650871) (lf 3375481)) (node (node (lf 1035927981531652258) (lf 136354072559706) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076798001593970114710) (lf 81370035027988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606910140) (lf 12215148598))) (node (node (node (lf 1138699) (lf 1134992876326060048) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 134155384815679) (lf 1499191) (lf 1499191)) (lf 16577798375) (lf 3522847)) (node (node (lf 10182836931263069331460) (lf 100062001020952) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11658900734477227950108) (lf 1004400584847409194) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 7852679219) (lf 3457359)) (node (node (lf 846764701413228684) (lf 105564793733166) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 58829979639883) (lf 134155384815708) (lf 58829979639883) (lf 58829979639883)) (lf 136905775554745) (lf 3539327)) (node (node (lf 1400973) (lf 9297978767246163886132) (lf 1400973) (lf 1400973)) (node (lf 1126021967331803290) (lf 93464394498090) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2056431) (lf 1597552)))) (node (node (node (node (lf 1106053) (lf 981886984287633466) (lf 1106053) (lf 1106053)) (node (lf 1573038) (lf 864791191529979958) (lf 1573038) (lf 1573038)) (node (lf 843877) (lf 1098976173398655026) (lf 843877) (lf 843877)) (lf 17249050817)) (node (node (lf 10537246859) (lf 136347495546896) (lf 10537246859) (lf 10537246859)) (node (lf 31339772813337) (lf 1062972116733624328) (lf 31339772813337) (lf 31339772813337)) (lf 7449960523) (lf 3457327)) (node (node (lf 14429642887) (lf 7516979224) (lf 14429642887) (lf 14429642887)) (node (lf 9298023808194401697948) (lf 1099000916571226162) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980549875) (lf 3539297)) (node (node (lf 2214830105) (lf 12214730806) (lf 2214830105) (lf 2214830105)) (node (lf 63227757748243) (lf 1062924286098604040) (lf 63227757748243) (lf 63227757748243)) (lf 16980599027) (lf 107214463729688))) (node (node (node (lf 4630618117) (lf 138549404860494) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 1135009369001033786) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 101161244491832) (lf 1990891) (lf 1990891)) (lf 3227913)) (node (node (lf 1224996691971784716) (lf 11677319192) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136352328261814) (lf 105013293121556) (lf 136352328261814) (lf 136352328261814)) (lf 1639378441600868458) (lf 3522875)) (node (node (lf 6107144219) (lf 138548935098396) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 122608834625604) (lf 12953526433) (lf 12953526433)) (lf 7986896983) (lf 3285391)) (node (node (lf 19596607492) (lf 14362001486) (lf 19596607492) (lf 19596607492)) (node (lf 1998996) (lf 76971720081420) (lf 1998996) (lf 1998996)) (lf 68727329235005) (lf 864780749122306076))) (node (node (node (lf 13355786375) (lf 138549404860528) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 136347495694414) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443580645) (lf 111056580591684) (lf 16443580645) (lf 16443580645)) (lf 3326229)) (node (node (lf 12013756563) (lf 819754091852234776) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1004406082137194534) (lf 1548349) (lf 1548349)) (lf 16040911023) (lf 3342661)) (node (node (lf 51131384569877) (lf 9150449837458353291292) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687948871) (lf 122608834805830) (lf 56630687948871) (lf 56630687948871)) (lf 66528440295513) (lf 3539321)) (node (node (lf 1400875) (lf 16912449632) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 828753595465138214) (lf 66526963769369) (lf 66526963769369)) (lf 1056887) (lf 12885450816))) (node (node (node (lf 5033271307) (lf 12482723856) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 1004393985495842824) (lf 65424633159703) (lf 65424633159703)) (lf 16040911015) (lf 3260709)) (node (node (lf 99516339626117) (lf 981886979388424216) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115557187741) (lf 1004413778987139114) (lf 106115557187741) (lf 106115557187741)) (lf 16846332147) (lf 3195219)) (node (node (lf 778267) (lf 11677728814) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 8707529810309797806088) (lf 15772377291) (lf 15772377291)) (lf 136905641238713) (lf 89620666875920)) (node (node (lf 1941693) (lf 9297996781644673400884) (lf 1941693) (lf 1941693)) (node (lf 68725718605853) (lf 828760194145517618) (lf 68725718605853) (lf 68725718605853)) (lf 2023647) (lf 1116999921649516590)))) (node (node (node (node (lf 1138823) (lf 1116994973108994106) (lf 1138823) (lf 1138823)) (node (lf 63225878454323) (lf 981884780768084022) (lf 63225878454323) (lf 63225878454323)) (node (lf 942183) (lf 846777890921480248) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 1155205) (lf 1135026961187029008) (lf 1155205) (lf 1155205)) (node (lf 66524279136281) (lf 1004400582834143244) (lf 66524279136281) (lf 66524279136281)) (lf 16846266603) (lf 3227955)) (node (node (lf 18143619751945) (lf 138546787516440) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 1004418177973239864) (lf 516151) (lf 516151)) (lf 139104933028021) (lf 3309923)) (node (node (lf 2214797329) (lf 117660227125306) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668770955282) (lf 6789203536828359393292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846315739) (lf 13086867480))) (node (node (node (lf 9463472261) (lf 1117010368419266646) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834773) (lf 1116998268757852224) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929278100447367282850) (lf 909830483788464188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195149)) (node (node (lf 3422724115) (lf 12885426200) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 1004418175557320724) (lf 33539064422427) (lf 33539064422427)) (lf 16980484331) (lf 3375425)) (node (node (lf 10537361547) (lf 810733701276532764) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 122609640030276) (lf 581699) (lf 581699)) (lf 16712130803) (lf 3482023)) (node (node (lf 56628540203047) (lf 16912449614) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106488855) (lf 6936804515414115024916) (lf 48934106488855) (lf 48934106488855)) (lf 114852675792889672121417788) (lf 107212853477404))) (node (node (node (lf 13356032135) (lf 100059182202896) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447573) (lf 1117010363386036310) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449944167) (lf 6174736452) (lf 7449944167) (lf 7449944167)) (lf 3391773)) (node (node (lf 1220629) (lf 981883680853491736) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 1004418176765280294) (lf 33539064504349) (lf 33539064504349)) (lf 13577380161132323242088) (lf 3293511)) (node (node (lf 85837127663781805736280076) (lf 981870488190664732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503909063) (lf 122609103241290) (lf 15503909063) (lf 15503909063)) (lf 66527500640313) (lf 3391869)) (node (node (lf 1342130966965346314) (lf 6715425586424339398702) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51133398212635) (lf 8707709970787567370278) (lf 51133398212635) (lf 51133398212635)) (lf 974959) (lf 14362632278))) (node (node (node (lf 13624254603) (lf 786448) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 1004400582565707784) (lf 101717107957927) (lf 101717107957927)) (lf 9076870068535266164902) (lf 3211559)) (node (node (lf 810733704834072708) (lf 105559559241752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685107357) (lf 1099000916034355242) (lf 12685107357) (lf 12685107357)) (lf 16577880243) (lf 3539287)) (node (node (lf 1319063) (lf 100067638165556) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 6936804508817045258248) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1153058410315284664) (lf 102265520603152)) (node (node (lf 25841409253391) (lf 9150449850652492824628) (lf 25841409253391) (lf 25841409253391)) (node (lf 794719) (lf 846774592655032370) (lf 794719) (lf 794719)) (lf 2105473) (lf 981883685752750132))))) (node (node (node (node (node (lf 90117) (lf 878307492667850806) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 9298122882434240004148) (lf 11745452175) (lf 11745452175)) (node (lf 1827031) (lf 97862441009202) (lf 1827031) (lf 1827031)) (lf 8658034801)) (node (node (lf 15944059559947) (lf 963869282075574288) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 122604673859592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1621361843598311524) (lf 3162411)) (node (node (lf 5838675991) (lf 6443089944) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472885) (lf 1004411580500721714) (lf 139101174472885) (lf 139101174472885)) (lf 2007157) (lf 3318163)) (node (node (lf 1564827) (lf 12080382004) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 828737104401334280) (lf 43435743043599) (lf 43435743043599)) (lf 8389615731) (lf 13087014928))) (node (node (node (lf 7158066364012550996100) (lf 105564055928896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945179827) (lf 864793389479493690) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990885) (lf 909828284765208632) (lf 1990885) (lf 1990885)) (lf 3285391)) (node (node (lf 3154255887) (lf 864776894657298456) (lf 3154255887) (lf 3154255887)) (node (lf 106115288719541) (lf 1044957718492545036) (lf 106115288719541) (lf 106115288719541)) (lf 16846250155) (lf 3408183)) (node (node (lf 84626873552489231146975240) (lf 105563585773596) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 105015977476156) (lf 1564847) (lf 1564847)) (lf 16980549813) (lf 3309929)) (node (node (lf 6510092321) (lf 12885540928) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 828739301813977100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9298289549712696230074) (lf 10939662360))) (node (node (node (lf 1543577607) (lf 1117012567442522202) (lf 1543577607) (lf 1543577607)) (node (lf 3825639445) (lf 1116998268757999680) (lf 3825639445) (lf 3825639445)) (node (lf 7852630117) (lf 1098981670956597308) (lf 7852630117) (lf 7852630117)) (lf 3408145)) (node (node (lf 5570453523) (lf 917528) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 860280998456541222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1957999) (lf 3522881)) (node (node (lf 14698373275) (lf 837755299040804892) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 127558314950724) (lf 1728707) (lf 1728707)) (lf 16577880247) (lf 3309941)) (node (node (lf 127005338427527) (lf 138552827412566) (lf 127005338427527) (lf 127005338427527)) (node (lf 999917328870719638) (lf 846758099712180244) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104664527037) (lf 11677491246))) (node (node (node (lf 1188959098322862084) (lf 10469212176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1098981675520925874) (lf 138546787516512) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 7986798631) (lf 3440927)) (node (node (lf 10182836931263069331474) (lf 864791188308672536) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 68723839311901) (lf 1062972118746890278) (lf 68723839311901) (lf 68723839311901)) (lf 1990771) (lf 3293515)) (node (node (lf 6936696433977169445004) (lf 98967723868206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1908873) (lf 14966030424) (lf 1908873) (lf 1908873)) (lf 113643749955258445145505848) (lf 3383707)) (node (node (lf 15772115115) (lf 6863008549512073887796) (lf 15772115115) (lf 15772115115)) (node (lf 1126021967331868874) (lf 828755796099006506) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105567) (lf 1597536)))) (node (node (node (node (lf 155655) (lf 100066497790006) (lf 155655) (lf 155655)) (node (lf 16040452239) (lf 1135006070466281524) (lf 16040452239) (lf 16040452239)) (node (lf 106390194929471084095537184) (lf 945853784188928050) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8657969217)) (node (node (lf 1206980094170578948) (lf 105559559241744) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 122604674023432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 3309867)) (node (node (lf 12282159251) (lf 119853210615832) (lf 12282159251) (lf 12282159251)) (node (lf 12685058205) (lf 122607492595762) (lf 12685058205) (lf 12685058205)) (lf 13724936101522781798452) (lf 3473761)) (node (node (lf 1826959) (lf 102266795671606) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 846751502910849032) (lf 1728595) (lf 1728595)) (lf 8255332411) (lf 548888))) (node (node (node (lf 4630585349) (lf 13087014990) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 9150548933142830039098) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990887) (lf 1044936275599589432) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 11745222791) (lf 85769423388696) (lf 11745222791) (lf 11745222791)) (node (lf 105565532897460) (lf 1004400583371014164) (lf 105565532897460) (lf 105565532897460)) (lf 68727060930667) (lf 3359035)) (node (node (lf 1946378259) (lf 10469769244) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 1062972120223285308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8121147507) (lf 3244397)) (node (node (lf 1400995) (lf 12885819456) (lf 1400995) (lf 1400995)) (node (lf 16376283284) (lf 9002857861673805905932) (lf 16376283284) (lf 16376283284)) (lf 68727732019261) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 136352529055840) (lf 9597689991) (lf 9597689991)) (node (lf 7852236853) (lf 9298276011418640646208) (lf 7852236853) (lf 7852236853)) (node (lf 958565) (lf 1098981670956761148) (lf 958565) (lf 958565)) (lf 3178773)) (node (node (lf 14161191059) (lf 963865983540641816) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 860288695038050342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449927727) (lf 3227973)) (node (node (lf 51129237069837) (lf 8043645193033766928412) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 134155384815684) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9150697582724241866934) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 138553095848026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526963769431) (lf 1062930883168370708) (lf 66526963769431) (lf 66526963769431)) (lf 1139548161054703804) (lf 12214362166))) (node (node (node (lf 1006739467) (lf 11677319184) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 860264503768612872) (lf 31339772796967) (lf 31339772796967)) (lf 15638257863) (lf 3178789)) (node (node (lf 99516339626131) (lf 100063074762776) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900736126696718364) (lf 1004403883382341674) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 7986896947) (lf 3490127)) (node (node (lf 846763051944411276) (lf 11677581358) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 50033081278475) (lf 1099008066416705644) (lf 50033081278475) (lf 50033081278475)) (lf 136905775456441) (lf 89620667195420)) (node (node (lf 1941675) (lf 7084387492795500675124) (lf 1941675) (lf 1941675)) (node (lf 9224371956382669815962) (lf 1044928579018194986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415) (lf 16643981379)))) (node (node (node (node (lf 1138821) (lf 102265520914490) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 876645) (lf 846777889579302968) (lf 876645) (lf 876645)) (lf 17249018049)) (node (node (lf 1155211) (lf 117654187327504) (lf 1155211) (lf 1155211)) (node (lf 66524279136309) (lf 1099000913752653832) (lf 66524279136309) (lf 66524279136309)) (lf 8255266891) (lf 3506479)) (node (node (lf 14429905047) (lf 136347495694360) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 122607895085112) (lf 1564735) (lf 1564735)) (lf 139104664576181) (lf 3162467)) (node (node (lf 2214830097) (lf 136351656640566) (lf 2214830097) (lf 2214830097)) (node (lf 63228026183699) (lf 6789068428839538032652) (lf 63228026183699) (lf 63228026183699)) (lf 16980599019) (lf 107214597963800))) (node (node (node (lf 172037) (lf 981902379597906006) (lf 172037) (lf 172037)) (node (lf 3825639475) (lf 1135009369001164858) (lf 3825639475) (lf 3825639475)) (node (lf 1925315) (lf 1098979471933505592) (lf 1925315) (lf 1925315)) (lf 3293449)) (node (node (lf 1224996691971784712) (lf 12080021528) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136352328261812) (lf 122605479165972) (lf 136352328261812) (lf 136352328261812)) (lf 1639378441399517284) (lf 3178813)) (node (node (lf 3959644179) (lf 6862999529118679597084) (lf 3959644179) (lf 3959644179)) (node (lf 17248559289) (lf 111063492804676) (lf 17248559289) (lf 17248559289)) (lf 7986896951) (lf 3375473)) (node (node (lf 160535408967684) (lf 14630469710) (lf 160535408967684) (lf 160535408967684)) (node (lf 1761367) (lf 76971988516876) (lf 1761367) (lf 1761367)) (lf 68726792364093) (lf 89620667285532))) (node (node (node (lf 11208351879) (lf 85763786211344) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 138546787385422) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443613413) (lf 1044946171204288580) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 14161240211) (lf 864790088797028376) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 105014501081126) (lf 35738222026805) (lf 35738222026805)) (lf 131407344877742) (lf 3162439)) (node (node (lf 51131384569869) (lf 9298023790048298139676) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834057990151) (lf 1062972120894373958) (lf 47834057990151) (lf 47834057990151)) (lf 66528306077785) (lf 3187075)) (node (node (lf 32438747488267) (lf 16643981424) (lf 32438747488267) (lf 32438747488267)) (node (lf 1794139) (lf 828753597075750950) (lf 1794139) (lf 1794139)) (lf 1056879) (lf 13087801408))) (node (node (node (lf 2885902347) (lf 12885426192) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407855654) (lf 860280996443275272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16577781959) (lf 3309861)) (node (node (lf 10537312389) (lf 102262098051096) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472891) (lf 1004418177033715754) (lf 139101174472891) (lf 139101174472891)) (lf 16443662547) (lf 3277139)) (node (node (lf 778263) (lf 11677859886) (lf 778263) (lf 778263)) (node (lf 14698504331) (lf 6789149491433807593480) (lf 14698504331) (lf 14698504331)) (lf 141303956185273) (lf 1335312)) (node (node (lf 1941645) (lf 7896071253637961613364) (lf 1941645) (lf 1941645)) (node (lf 68725987057693) (lf 9002839868166017318962) (lf 68725987057693) (lf 68725987057693)) (lf 2023615) (lf 837768497676632116)))) (node (node (node (node (lf 1204359) (lf 1116999922454822970) (lf 1204359) (lf 1204359)) (node (lf 63225878437907) (lf 100063075106870) (lf 63225878437907) (lf 63225878437907)) (node (lf 942187) (lf 846777891189915704) (lf 942187) (lf 942187)) (lf 3195139)) (node (node (lf 1286285) (lf 136347495694352) (lf 1286285) (lf 1286285)) (node (lf 35737953542169) (lf 1004403881369075724) (lf 35737953542169) (lf 35737953542169)) (lf 15906726059) (lf 3277107)) (node (node (lf 31337759285257) (lf 95667980976156) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 105015709204536) (lf 516143) (lf 516143)) (lf 16712114405) (lf 3342691)) (node (node (lf 4362346521) (lf 12483035194) (lf 4362346521) (lf 4362346521)) (node (lf 14698602707) (lf 6936777489418304241676) (lf 14698602707) (lf 14698602707)) (lf 16846315707) (lf 117658683621400))) (node (node (node (lf 10000343173) (lf 1135024766928781398) (lf 10000343173) (lf 10000343173)) (node (lf 3557187605) (lf 963875879816708160) (lf 3557187605) (lf 3557187605)) (node (lf 7315726437) (lf 945859281344299068) (lf 7315726437) (lf 7315726437)) (lf 3244301)) (node (node (lf 5570207763) (lf 639000) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 122605479329812) (lf 32439015923739) (lf 32439015923739)) (lf 1941739) (lf 3408193)) (node (node (lf 12550643867) (lf 810733702350274588) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 14965997636) (lf 614467) (lf 614467)) (lf 16712130791) (lf 3506545)) (node (node (lf 1324114368627269638) (lf 119861129461846) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 103367511432038939215151126) (lf 828743699860488212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792886373586534460) (lf 89620667564060))) (node (node (node (lf 7305658333200028598407) (lf 105557411430416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859493557) (lf 119854284406874) (lf 134702859493557) (lf 134702859493557)) (node (lf 7986815079) (lf 129749620555844) (lf 7986815079) (lf 7986815079)) (lf 3473693)) (node (node (lf 15944596496403) (lf 98962489376792) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723570860085) (lf 122606687289382) (lf 68723570860085) (lf 68723570860085)) (lf 1657386792662171752) (lf 3342663)) (node (node (lf 85837127663781805736230924) (lf 85769423945756) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430036103) (lf 1099000918181838922) (lf 14430036103) (lf 14430036103)) (lf 113643749955258445950943320) (lf 3416479)) (node (node (lf 12550791339) (lf 6862999539014284247086) (lf 12550791339) (lf 12550791339)) (node (lf 104576584825608357357961242) (lf 891803991590617126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950) (lf 14362001475))) (node (node (node (lf 13624369291) (lf 917520) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 828737102455177224) (lf 101717107957911) (lf 101717107957911)) (lf 1908841) (lf 3227943)) (node (node (lf 1237015) (lf 105560632983576) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1004403883919212594) (lf 16980091067) (lf 16980091067)) (lf 16846315731) (lf 3359067)) (node (node (lf 1319055) (lf 102266661453876) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 828737102790721544) (lf 1941707) (lf 1941707)) (lf 1121531563521933496) (lf 105564055535632)) (node (node (lf 61026049810471) (lf 9298023803242437673012) (lf 61026049810471) (lf 61026049810471)) (node (lf 778331) (lf 8707709977384637136946) (lf 778331) (lf 778331)) (lf 8658067577) (lf 98966986031156))))) (node (node (node (node (node (lf 155653) (lf 963870386754863158) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 981883681256456244) (lf 16040452267) (lf 16040452267)) (node (lf 70925010313305) (lf 97862709444658) (lf 70925010313305) (lf 70925010313305)) (lf 8658034785)) (node (node (lf 15944059559941) (lf 98962489376784) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 1004411577682149384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16712016103) (lf 3195179)) (node (node (lf 3691175955) (lf 136347495546904) (lf 3691175955) (lf 3691175955)) (node (lf 12953559197) (lf 909832140035276850) (lf 12953559197) (lf 12953559197)) (lf 68727597867061) (lf 3375457)) (node (node (lf 1826971) (lf 12080513076) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339946054) (lf 8707691939896383438856) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8389615707) (lf 10939662352))) (node (node (node (lf 1089541) (lf 1116999922857476160) (lf 1089541) (lf 1089541)) (node (lf 133603213615283) (lf 864793390553235514) (lf 133603213615283) (lf 133603213615283)) (node (lf 1876163) (lf 945857082321043512) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 5301739535) (lf 963856087935844376) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297269) (lf 1099000914021089292) (lf 136901614297269) (lf 136901614297269)) (lf 15772246187) (lf 3424567)) (node (node (lf 84628054252200188107210772) (lf 10469621788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 122608163520572) (lf 1581121) (lf 1581121)) (lf 16443547829) (lf 3342697)) (node (node (lf 12953329821) (lf 117660629778496) (lf 12953329821) (lf 12953329821)) (node (lf 16443400341) (lf 828739303424589836) (lf 16443400341) (lf 16443400341)) (lf 2072701) (lf 7516741656))) (node (node (node (lf 2617319431) (lf 1135026965952036954) (lf 2617319431) (lf 2617319431)) (node (lf 7852204085) (lf 1135012667535917120) (lf 7852204085) (lf 7852204085)) (node (lf 7315693637) (lf 891816086218522684) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 10134659219) (lf 16643981336) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 1004396186532397094) (lf 138001260109979) (lf 138001260109979)) (lf 7584211047) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 837755300114546716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178127595151426) (lf 129755190755396) (lf 178127595151426) (lf 178127595151426)) (lf 16577781975) (lf 3342709)) (node (node (lf 127005875298439) (lf 14630518874) (lf 127005875298439) (lf 127005875298439)) (node (lf 1108007568553951382) (lf 9002857866071852417044) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609606975724) (lf 12080930868))) (node (node (node (lf 1188963496369373188) (lf 981870486713761808) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1098981675319574676) (lf 1135043453861691504) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6912794663) (lf 3473695)) (node (node (lf 10182836929063844724740) (lf 100060793061400) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570810909) (lf 1098983323579875366) (lf 68723570810909) (lf 68723570810909)) (lf 7986913395) (lf 3342667)) (node (node (lf 720662262378037388) (lf 100067235512366) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15570878600) (lf 129757338239064) (lf 15570878600) (lf 15570878600)) (lf 113643749955257345633878072) (lf 3441023)) (node (node (lf 8633913991695749628042) (lf 7084369478396991160372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999919527894007962) (lf 846770192997908522) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105535) (lf 1335408)))) (node (node (node (node (lf 155659) (lf 1116999922186387510) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 864791189248278582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450695200) (lf 97862709608498) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657838145)) (node (node (lf 1206980094371930116) (lf 1116998268757737488) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1515577) (lf 1044940126038065160) (lf 1515577) (lf 1515577)) (lf 7315742795) (lf 3326251)) (node (node (lf 14429642899) (lf 1117012562409111576) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 122607492628530) (lf 16980091061) (lf 16980091061)) (lf 139104933028083) (lf 3490145)) (node (node (lf 8191210140627507527822) (lf 105565330604086) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026216531) (lf 74772696825864) (lf 63228026216531) (lf 63228026216531)) (lf 8255266907) (lf 1597464))) (node (node (node (lf 1409392645) (lf 10939662414) (lf 1409392645) (lf 1409392645)) (node (lf 8929061900174174208146) (lf 9298122885732774887482) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892547) (lf 1062950674377506872) (lf 1892547) (lf 1892547)) (lf 3178761)) (node (node (lf 95667109314694) (lf 1116978477548142616) (lf 95667109314694) (lf 95667109314694)) (node (lf 1116998273120780468) (lf 1004403881905946644) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 68727060930661) (lf 3440955)) (node (node (lf 1946378251) (lf 10469900316) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705568800) (lf 1099000917242314812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8121147479) (lf 3309933)) (node (node (lf 1466531) (lf 136352327729216) (lf 1466531) (lf 1466531)) (node (lf 16376283284) (lf 909804095509397516) (lf 16376283284) (lf 16376283284)) (lf 68727329366109) (lf 810737553593761820))) (node (node (node (lf 10134560903) (lf 138551552344160) (lf 10134560903) (lf 10134560903)) (node (lf 7852171285) (lf 1117010363385823310) (lf 7852171285) (lf 7852171285)) (node (lf 827461) (lf 1062952873400959036) (lf 827461) (lf 827461)) (lf 3277077)) (node (node (lf 12013723795) (lf 95663954444312) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1004403883113906214) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7449731119) (lf 3260741)) (node (node (lf 33537050976269) (lf 864776896805077020) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 1004418178912763974) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2039929) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 917600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287348761) (lf 6936777503711955402790) (lf 53332287348761) (lf 53332287348761)) (lf 1153060609204256956) (lf 12483584058))) (node (node (node (lf 1812045835) (lf 12080021520) (lf 1812045835) (lf 1812045835)) (node (lf 30239992635415) (lf 1004379691844468744) (lf 30239992635415) (lf 30239992635415)) (lf 15638257831) (lf 3195173)) (node (node (lf 10537312403) (lf 1116992771199516696) (lf 10537312403) (lf 10537312403)) (node (lf 106115557187765) (lf 105014769516586) (lf 106115557187765) (lf 106115557187765)) (lf 7718199347) (lf 3539279)) (node (node (lf 846764701413179532) (lf 117659421818926) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12175328513094792527882) (lf 6789032397843495747592) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 141303956283625) (lf 1335363)) (node (node (lf 15906349227) (lf 837768493180338228) (lf 15906349227) (lf 15906349227)) (node (lf 68725987057755) (lf 6936804531906789441586) (lf 68725987057755) (lf 68725987057755)) (lf 2056383) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 107214866743354) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 1116992771199713334) (lf 32439284441139) (lf 32439284441139)) (node (lf 942181) (lf 7305757431078695960632) (lf 942181) (lf 942181)) (lf 141304157634752)) (node (node (lf 10537246853) (lf 1117010363385823248) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558553) (lf 860278797688422412) (lf 35737953558553) (lf 35737953558553)) (lf 7181262891) (lf 3522863)) (node (node (lf 13745439023113) (lf 138546787385368) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 1004411580903374904) (lf 532543) (lf 532543)) (lf 16443662517) (lf 3195235)) (node (node (lf 4362346525) (lf 138550679928886) (lf 4362346525) (lf 4362346525)) (node (lf 12470512453668972421186) (lf 666609715228344332) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16980599003) (lf 107214866432024))) (node (node (node (lf 4630683653) (lf 117660831187030) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 9298276008120105762874) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990851) (lf 1062950674377703480) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 1204243) (lf 12214255640) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1004411578487455764) (lf 1531963) (lf 1531963)) (lf 1639378441600868452) (lf 3277117)) (node (node (lf 6107389979) (lf 7084360458003596869660) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 122609103093828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7986798647) (lf 3441009)) (node (node (lf 160535408967684) (lf 786510) (lf 160535408967684) (lf 160535408967684)) (node (lf 48934106587207) (lf 1044912086343778316) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658419772) (lf 981891931620196380))) (node (node (node (lf 13355835527) (lf 196624) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460787) (lf 9150566962934502342742) (lf 134702859460787) (lf 134702859460787)) (node (lf 134156258181349) (lf 115454627168324) (lf 134156258181349) (lf 134156258181349)) (lf 3490073)) (node (node (lf 14161436819) (lf 98961281417240) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 122606687125542) (lf 35738222026781) (lf 35738222026781)) (lf 62129856946281) (lf 3211591)) (node (node (lf 85835946946058649289785356) (lf 85768350056476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 1099000917913403462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528306077753) (lf 3219847)) (node (node (lf 58827831894059) (lf 16912449648) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398278219) (lf 846767993974652966) (lf 51133398278219) (lf 51133398278219)) (lf 1007735) (lf 1335374))) (node (node (node (lf 5033385995) (lf 638992) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407855638) (lf 1004396184519131144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781927) (lf 3326245)) (node (node (lf 12147990677) (lf 1135009369000722456) (lf 12147990677) (lf 12147990677)) (node (lf 12685107381) (lf 122606955757610) (lf 12685107381) (lf 12685107381)) (lf 16443662515) (lf 3342675)) (node (node (lf 86441664369572614215221262) (lf 136351119769646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772246155) (lf 6789167505832317108232) (lf 15772246155) (lf 15772246155)) (lf 1153058410315284712) (lf 548880)) (node (node (lf 129754989936780) (lf 8043645206227906461748) (lf 129754989936780) (lf 129754989936780)) (node (lf 1567320846287716380) (lf 846774591044419634) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1958111) (lf 864790095440904244)))) (node (node (node (node (lf 1597575) (lf 105564055650368) (lf 1597575) (lf 1597575)) (node (lf 11289920813158069854226) (lf 1116992771199860790) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 13060808272824844976194) (lf 8560136028093227171896) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3219847)) (node (node (lf 1171471) (lf 138546787385360) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 105012756250636) (lf 66524816023605) (lf 66524816023605)) (lf 16040943819) (lf 3375413)) (node (node (lf 48929945329673) (lf 98966515908636) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 122607895248952) (lf 1581247) (lf 1581247)) (lf 136905641205941) (lf 3211625)) (node (node (lf 6509830169) (lf 12483166266) (lf 6509830169) (lf 6509830169)) (node (lf 16309215443) (lf 801717704049704972) (lf 16309215443) (lf 16309215443)) (lf 16846250203) (lf 117660831105048))) (node (node (node (lf 10000375941) (lf 119853210615875) (lf 10000375941) (lf 10000375941)) (node (lf 7852171315) (lf 9298122889031309770816) (lf 7852171315) (lf 7852171315)) (node (lf 7852597349) (lf 103359999148092) (lf 7852597349) (lf 7852597349)) (lf 3293453)) (node (node (lf 5570224147) (lf 14362001432) (lf 5570224147) (lf 5570224147)) (node (lf 67623924949035) (lf 122605479362580) (lf 67623924949035) (lf 67623924949035)) (lf 16980484325) (lf 3440961)) (node (node (lf 14698127515) (lf 9297969746852769595420) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 12818546756) (lf 680003) (lf 680003)) (lf 16712130775) (lf 3539313)) (node (node (lf 1324114369164140550) (lf 14362083414) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 135804116164807) (lf 828743701471100948) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245805) (lf 1116982328255512604))) (node (node (node (lf 1122313) (lf 117653515730960) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 1117012562409160794) (lf 134702591025301) (lf 134702591025301)) (node (lf 7047274567) (lf 134148203937860) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 15944596496389) (lf 98963563118616) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723570860061) (lf 122606687322150) (lf 68723570860061) (lf 68723570860061)) (lf 1657395039200723052) (lf 3162443)) (node (node (lf 103914386186389) (lf 1134992876326617116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575395639430) (lf 122609640112210) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 113643749955258445950943288) (lf 3506557)) (node (node (lf 11745452171) (lf 963865984212058158) (lf 11745452171) (lf 11745452171)) (node (lf 104576584825608357357895706) (lf 801734196724121642) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 16643981328) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 1004403881100640264) (lf 135802102669491) (lf 135802102669491)) (lf 66528037642343) (lf 3260711)) (node (node (lf 1677910035) (lf 1116998268757737496) (lf 1677910035) (lf 1677910035)) (node (lf 139100906021021) (lf 1004406082942500914) (lf 139100906021021) (lf 139100906021021)) (lf 16846315699) (lf 3391835)) (node (node (lf 1826977) (lf 105565196386356) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 7305739390291907379208) (lf 1663117) (lf 1663117)) (lf 1153058410315186360) (lf 10939383824)) (node (node (lf 11142328850567594852366) (lf 963869282075787316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778327) (lf 9002857882564526833714) (lf 778327) (lf 778327)) (lf 8658067569) (lf 107214464090164))))) (node (node (node (node (node (lf 548869) (lf 100066497658934) (lf 548869) (lf 548869)) (node (lf 11745419407) (lf 98963563479092) (lf 11745419407) (lf 11745419407)) (node (lf 12987084341976450695256) (lf 1098976173398458418) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8658034753)) (node (node (lf 1206973497100812292) (lf 864791188308672528) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651925142) (lf 1004413776705437704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712016101) (lf 3244331)) (node (node (lf 5838659603) (lf 117655261069336) (lf 5838659603) (lf 5838659603)) (node (lf 16980123837) (lf 1004413779524010034) (lf 16980123837) (lf 16980123837)) (lf 13724936103172250681444) (lf 3408225)) (node (node (lf 1237135) (lf 136351522422836) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339945998) (lf 846751501300236296) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389615675) (lf 138549404860432))) (node (node (node (lf 872488965) (lf 1135012670153392192) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 9150449853951027707962) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1876131) (lf 101160975892536) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 5301985295) (lf 981870486713761816) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 860278798225293332) (lf 136902151184567) (lf 136902151184567)) (lf 9224444023324234301610) (lf 3506487)) (node (node (lf 84628054252200188107210760) (lf 117658213859356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601592) (lf 1004411581171810364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9298276040563618513076) (lf 3178861)) (node (node (lf 12886220956) (lf 119859653066816) (lf 12886220956) (lf 12886220956)) (node (lf 1999058) (lf 9002839847275296391180) (lf 1999058) (lf 1999058)) (lf 68727732084845) (lf 136352529055768))) (node (node (node (lf 4764803079) (lf 10939662432) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 1116998268758130752) (lf 64325255864341) (lf 64325255864341)) (node (lf 893029) (lf 1044938474623008828) (lf 893029) (lf 893029)) (lf 3490065)) (node (node (lf 10403094675) (lf 16912449560) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 860285396503117862) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7584211023) (lf 3178821)) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 178125514752004) (lf 129757338239044) (lf 178125514752004) (lf 178125514752004)) (lf 16577781943) (lf 3252619)) (node (node (lf 819750800901554310) (lf 14630649946) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108007568553853078) (lf 81369766592532) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153060609606975676) (lf 12080144436))) (node (node (node (lf 9195012228) (lf 85768349646864) (lf 9195012228) (lf 9195012228)) (node (lf 1098981675520925844) (lf 12818571332) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16040927463) (lf 3490079)) (node (node (lf 10182836931262867980292) (lf 963870381587218456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11658900736126696767516) (lf 1099000915765919782) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 7852679251) (lf 3359055)) (node (node (lf 846764701413228692) (lf 102266258800686) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1663051) (lf 134155384815704) (lf 1663051) (lf 1663051)) (lf 136905775554793) (lf 3506559)) (node (node (lf 1548459) (lf 9150404814656219037748) (lf 1548459) (lf 1548459)) (node (lf 1126021967331868826) (lf 7453331375972059414570) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056439) (lf 917571)))) (node (node (node (node (lf 9518817189505810874372) (lf 864793393975787578) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1581231) (lf 864791190456238134) (lf 1581231) (lf 1581231)) (node (lf 12987084341976450662432) (lf 1098976173398622258) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249050873)) (node (node (lf 10537246859) (lf 6443089936) (lf 10537246859) (lf 10537246859)) (node (lf 35737953558581) (lf 1062954524547579912) (lf 35737953558581) (lf 35737953558581)) (lf 7315742763) (lf 3359023)) (node (node (lf 12282159239) (lf 1135026961187029016) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 1062972119552196658) (lf 16980091037) (lf 16980091037)) (lf 16712114419) (lf 3514795)) (node (node (lf 1318945) (lf 12214599734) (lf 1318945) (lf 1318945)) (node (lf 50033618214931) (lf 74772965425160) (lf 50033618214931) (lf 50033618214931)) (lf 8255135803) (lf 107214061027352))) (node (node (node (lf 106501) (lf 136352529055822) (lf 106501) (lf 106501)) (node (lf 8929061901273685835922) (lf 9298140900131284402234) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892515) (lf 1098979471933341752) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 9346855575561) (lf 1134992876326060056) (lf 9346855575561) (lf 9346855575561)) (node (lf 136351858475188) (lf 1004406080929234964) (lf 136351858475188) (lf 136351858475188)) (lf 1639371844329750628) (lf 3506491)) (node (node (lf 3959660571) (lf 136349911810076) (lf 3959660571) (lf 3959660571)) (node (lf 12953559225) (lf 108864469516356) (lf 12953559225) (lf 12953559225)) (lf 8121147447) (lf 3342701)) (node (node (lf 19596607540) (lf 138551351017536) (lf 19596607540) (lf 19596607540)) (node (lf 16376283284) (lf 945832893065232396) (lf 16376283284) (lf 16376283284)) (lf 68727329366077) (lf 837759151358033948))) (node (node (node (lf 11208302727) (lf 136350381572208) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 119853210615886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15906709733) (lf 1098981670956793916) (lf 15906709733) (lf 15906709733)) (lf 3293461)) (node (node (lf 14161207443) (lf 1116988373152940056) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 860290894061338662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943791) (lf 3293509)) (node (node (lf 51129237020685) (lf 864776897878818844) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 122608834773062) (lf 1630279) (lf 1630279)) (lf 66528440393833) (lf 3506553)) (node (node (lf 8486322024707295297670) (lf 16643981408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526426882073) (lf 6936804525309719674918) (lf 66526426882073) (lf 66526426882073)) (lf 1056891) (lf 12886237248))) (node (node (node (lf 2885787659) (lf 12214255632) (lf 2885787659) (lf 2885787659)) (node (lf 65424633258023) (lf 1004384089891045384) (lf 65424633258023) (lf 65424633258023)) (lf 16040911047) (lf 3227941)) (node (node (lf 12147925139) (lf 864793387331960856) (lf 12147925139) (lf 12147925139)) (node (lf 12953559227) (lf 122606955561002) (lf 12953559227) (lf 12953559227)) (lf 16577896691) (lf 3162451)) (node (node (lf 221207) (lf 119858445107246) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 6936642379230459625480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 141303956283577) (lf 13086425104)) (node (node (lf 1548429) (lf 837768494254080052) (lf 1548429) (lf 1548429)) (node (lf 53332555816989) (lf 828760192534904882) (lf 53332555816989) (lf 53332555816989)) (lf 2023663) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 102265521045562) (lf 1597573) (lf 1597573)) (node (lf 63225610018867) (lf 9150548930943806783542) (lf 63225610018867) (lf 63225610018867)) (node (lf 876647) (lf 7748479288848530505784) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 10537246853) (lf 119853210615824) (lf 10537246853) (lf 10537246853)) (node (lf 66524816023607) (lf 1004393985764278284) (lf 66524816023607) (lf 66524816023607)) (lf 16040960235) (lf 3162419)) (node (node (lf 48929945346057) (lf 136347495825432) (lf 48929945346057) (lf 48929945346057)) (node (lf 516155) (lf 1004413779926663224) (lf 516155) (lf 516155)) (lf 16980582645) (lf 3228003)) (node (node (lf 6509830173) (lf 105565599039546) (lf 6509830173) (lf 6509830173)) (node (lf 12470512451469747699730) (lf 765688907030675468) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16980598971) (lf 107215269134360))) (node (node (node (lf 565253) (lf 117658683834454) (lf 565253) (lf 565253)) (node (lf 4094074931) (lf 105559559356480) (lf 4094074931) (lf 4094074931)) (node (lf 1990819) (lf 891816085010546748) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 1543675923) (lf 12482723864) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 1004413777510744084) (lf 33539064487979) (lf 33539064487979)) (lf 16980484331) (lf 3350935)) (node (node (lf 10537361555) (lf 8043591149838238384156) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 115461539381316) (lf 565315) (lf 565315)) (lf 7986667575) (lf 3457393)) (node (node (lf 1368103) (lf 16643981390) (lf 1368103) (lf 1368103)) (node (lf 65426915254343) (lf 801722102096216084) (lf 65426915254343) (lf 65426915254343)) (lf 114852675792889672658288700) (lf 89620667432988))) (node (node (node (lf 11208417415) (lf 98959536357392) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 117655261151318) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892455) (lf 1044950569250865220) (lf 1892455) (lf 1892455)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 963869282075574296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 1004413778718703654) (lf 68723839311931) (lf 68723839311931)) (lf 70926084186217) (lf 3260743)) (node (node (lf 85837127663781805736280084) (lf 9298122869240100470812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 1004418179181199434) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926621024345) (lf 3375485)) (node (node (lf 1342130966160039946) (lf 138555109113976) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 67626206978123) (lf 846767995316830246) (lf 67626206978123) (lf 67626206978123)) (lf 1007727) (lf 1597518))) (node (node (node (lf 5033517067) (lf 14362001424) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 860285394489851912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15503777959) (lf 3162407)) (node (node (lf 12147925125) (lf 105558351282200) (lf 12147925125) (lf 12147925125)) (node (lf 139100906021045) (lf 1062972119015325738) (lf 139100906021045) (lf 139100906021045)) (lf 16577880275) (lf 3359063)) (node (node (lf 1319067) (lf 138550143057966) (lf 1319067) (lf 1319067)) (node (lf 129207314768011) (lf 6789203534629336137736) (lf 129207314768011) (lf 129207314768011)) (lf 9445854497302812360888) (lf 98966985670672)) (node (node (lf 1433647) (lf 864790090944610356) (lf 1433647) (lf 1433647)) (node (lf 1826911) (lf 846774592386596914) (lf 1826911) (lf 1826911)) (lf 9445859000902036996286) (lf 963877534721294388)))) (node (node (node (node (lf 1204363) (lf 981890282822516800) (lf 1204363) (lf 1204363)) (node (lf 11289920815357093109778) (lf 1135007169977778230) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1892581) (lf 8707709980683172020280) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 1140973579) (lf 10469212184) (lf 1140973579) (lf 1140973579)) (node (lf 66524279119897) (lf 122604942295052) (lf 66524279119897) (lf 66524279119897)) (lf 16040943787) (lf 3391797)) (node (node (lf 48932092846101) (lf 100066027552796) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1062972119954849848) (lf 1564859) (lf 1564859)) (lf 16712114357) (lf 3228009)) (node (node (lf 4362346513) (lf 136351925076026) (lf 4362346513) (lf 4362346513)) (node (lf 14430134419) (lf 801717705391882252) (lf 14430134419) (lf 14430134419)) (lf 16846250171) (lf 119859854393368))) (node (node (node (lf 81373256810629) (lf 119859854442586) (lf 81373256810629) (lf 81373256810629)) (node (lf 64324987412501) (lf 981890278326222912) (lf 64324987412501) (lf 64324987412501)) (node (lf 7047258181) (lf 103360267583548) (lf 7047258181) (lf 7047258181)) (lf 3326221)) (node (node (lf 3422773267) (lf 14630469656) (lf 3422773267) (lf 3422773267)) (node (lf 67623924883483) (lf 1062972117538930708) (lf 67623924883483) (lf 67623924883483)) (lf 1941733) (lf 3473729)) (node (node (lf 12550627475) (lf 819740900531290140) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 14966030404) (lf 1630403) (lf 1630403)) (lf 16712130743) (lf 3178869)) (node (node (lf 100617059360903) (lf 14362214486) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211661586583) (lf 9002839851673342902292) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245757) (lf 1135014318951071772))) (node (node (node (lf 13745036271623) (lf 6442647568) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702859460757) (lf 1135026961187209306) (lf 134702859460757) (lf 134702859460757)) (node (lf 7047274535) (lf 127550328897604) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 29139004497941) (lf 1116991671687872536) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738221977629) (lf 1044957720237375526) (lf 35738221977629) (lf 35738221977629)) (lf 1657395039200723048) (lf 3195211)) (node (node (lf 103914654638229) (lf 1134992876326748188) (lf 103914654638229) (lf 103914654638229)) (node (lf 1908935) (lf 1062972121699680338) (lf 1908935) (lf 1908935)) (lf 113643749955258445950812216) (lf 3539325)) (node (node (lf 15772016811) (lf 9150548926545760272430) (lf 15772016811) (lf 15772016811)) (node (lf 138003407855819) (lf 801734198066298922) (lf 138003407855819) (lf 138003407855819)) (lf 2105591) (lf 1335392))) (node (node (node (lf 7453250302387237781643) (lf 16912449552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 860290892048072712) (lf 135802102669479) (lf 135802102669479)) (lf 66528037642341) (lf 3309863)) (node (node (lf 1677910023) (lf 1135012667535654936) (lf 1677910023) (lf 1677910023)) (node (lf 12953559221) (lf 105015306387506) (lf 12953559221) (lf 12953559221)) (lf 16309182643) (lf 3490139)) (node (node (lf 1269911) (lf 117659824472116) (lf 1269911) (lf 1269911)) (node (lf 1941645) (lf 7453313342881852227592) (lf 1941645) (lf 1941645)) (lf 1153058410180968632) (lf 117658683621392)) (node (node (lf 11142328850567594819598) (lf 963869282746941492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778319) (lf 909824986230325298) (lf 778319) (lf 778319)) (lf 8658067553) (lf 98966986162228))))))
set_option maxRecDepth 524288 in
private def p20165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185e3a986168ddf1d4c37745db8ed2176a38dc7670bb51c663b285da8e2b1d842ed441d8e2a1072389c713083919a638d841c8ccf1c6420e41758cce05d2332c66502e9198e33481748cc3198c0ba46298cc205d2007c629001d1896312800e8c431884007461f8c3e003a30dc61b001d185e30b800e8cb3065c1fc840d0e0e1d6c32c812f02ae1d642c385b70e0a1d8c355823f05830c5c16042c3862e0b0a1edc3fb07b50eee1fe83ba870b0ffc1c2438987fe0e221b7c33b06dd0e6619e839888170fe4205440787f2101a204c3f9081134260d18d089a070c7c6814ce5863a3392676c1a919d933a618f8ce89a3706846614c9f8c1a327a667c495199d32e627f8cb89927111c649475586721d52106c32304190f8e20083e286f30d041bc428586420a12144c32105110a2e190828a859f0c7c16742c9863e0b22163c31f058d07360d481cc839306a40e441cf8352073a113c1ad044d08ae0d6822a87470d0c1d141c78352071a1e4c40307910f1e20183c6878b100c1e2428386420a0a143c321050d08be0d6822e845306b4114422d835a08b20f2c1ab03c90d7619f835c8783100c1e043c388060f0a19ac31d06690fae20083ea87cf10041f343e588020f921f4c40107d102ae19f80aa9917100c645416d835a05b2647c321191d346601d8cef01f1345e22885269a2b04943a6c7090ca71d343294d138e2e073423683649a2300d46484cc999923242687c4510912343621585268d4b1d3435247438a12324436787429a17013c02c83648157016423b835c815302ac05480229a130fe4306840a9a0f04bc0ab4d05832e1c440ab865f8d8a197a681c5970591103e1fc840e9a031c243a5c74d0e9533fe67f88b9052e22d267fc2a10532263267ec04f19f700ec0334cf98bbe179c2e24cf199e2231267bc343075933d6201854506b20f1a679c46d09110b2e18f82ca8d1b1adc3464cf1935a0a544c9401d802e00740334cef8036019a676c04f039933ae0ed82c899d3165c1654ce7891e3252672c611066918ce3818632990b06a423681c88d1f32143474ce3814607fa275c46309d609bc20e81bd0c561c6a166c31f0599338618f85970599337e09d816899bb17ec28285b699b710fc241467b8cf623024fcc4d1099e10e24f3c06f03b1238e1ae8364869710fc1a548df91c6237c4fc89e50542279a4fcc295053227e246fc8e311be234414b88d299b3179c66bc5dd0af933562fe85b699a700c41a64cd1863e13c427a82c8999f01dc0ec4ccd89e60ea21a6c44506991866222848f066e01bc01886188d9f1c0c367464f8e06193a665c4530b86149a664c6d10ca31adc32848fd885210ac2d1471788ee23f233dc20f1162215446182ef063a1e2c1fc860903421914206867b0276050c44f83ef117d19ee1fc88550342230c304878b063a0bbc10788b10c8a103433d82cd03d207ac34388c707e6227c0d281688d0f18442e4467b8b2e168446383ed117d19160d0860907f2132418d80a3056a1c1438587630e72198434787610c8a1cdc66381ff016202cc26e84df03a2117c022806f004e123c21d81d90d161a1c38187470c4a1c5c33d800f083a06f4082853302ea176c09485810599331e264831b014607f2662c6010651330e1fc8609081916be22185ae9983164430785f6997f0cfc201835c997b15ac2b985f6997701dc0eb46978ea61a5a630c44b088e318265cc0d5074509d618c8274996f15fc3644c9f862a327a1a4c02b0691015619f805506b932d635c8cb38ec61a3a658c707195f1d6c32c4cad8c120fe426383891957137c64286e68b23164c2c884389953127426941cb8352072a47ec1a911f9329e22885710911329618785ca99470fe40d18c9f081a3286360870d8e1e1c3264fc1a30659327628b85c682db13fc06a822a82d705ac0bb816c992b107464a84b2993711040d9475588ca01241ab462f8cda15fe3aa862e8af715fc2ef857a99331cac3374c978b5a12ca1a2c337068916be2d784b2992b1c9c3a98712992700bc0da4c91866e0d32395c7470e55189e36786270d0719cc0d846238c461d04285461983b21a0c30c86c70699323e2a48113050d3236018844d0361322e2a48113078932260da80e718cb19c4326c7310c991b7604586dd0ea618da3a7c5670ada17da32ac14f011912d632a870f0e9d12c625a84130961031e06380f88b9b123425940c7818e03140c645cb8b9617742e64681835a095c632462b8c561a0236cc7030db131de63b8682990f176c26f8761190b1d8c3994c838ea61b72369c6190da532063a9868298ff1b5436f4c7d865e0aca63cc48f18f131ee24781d68de7188c379471d8906187630e871c8d37188c34d46d58c3a1b5263cc727096531de3a9872698eb17f426f46798eaa19e2371c6270dc531ce301855e8cef1d4c33b46998d3231c63a38686800f001c002839698df1c2c636c7390c8931ae0868111004531a6087810b0045319e2ca813d07cd284e05180b291fb01640e6432b862a0caa471cc6711fa0a7c14988e291fb319c509829111f9319e14e828f053623b2632c0c909ea08aa5fec17902fe05a25f9c17b030205a25d5cbf317fa31925cdcb9b047a2eaa5fec24504662ff25f9c24117e531966328bf3849608dc5f94c6597da08f46104347866e0d1a631c1a30651) (ReplayFast.packedGroup 6 0x38d62268ad295970c8418e82ab159538ce072864d0ce206d2717c44b09d21d1628487450cea06d2565ce2f063a2b2c718c8b3052a25f2717caa7158e0c8418e8ae584660aac5654aa7863e0c841148ddd09ea2a9c1268ae49c5b0c841918e2b809e071a714c4c909b90eee1e783ba9c4f0b8439c4e25862e161c38a4e238c161d7e0cf875e9c4300dc27ec627068913e627e84f88b73161c2dc4dd78a2214844fc4dc988f637241b24d9b814e366a6c2c3ed0b0a17fc0cb8d8505ca375a6f0c1a1014a3784207462f80ca18bc0d94e1f833a04943298709081d38760a185a107cd386e30785170af137662ff8dd89c33354c1964e17825e38562c382c09c270bec2e44e118a8e0a2a707c5ff07da10326d8c1a11b6138360d0840e8777040c29683ba9c17084c28182649c1334ac2dd4e078d521c42702c4c709b9380e29782990ab9034e14c80d284ef0a64080852f04ed380608983c88e9b06743a64dff87da22ba6fec5851acd049e0ce81269bf314b42af40d3820237e2067c0d3019e0632452c3cb114937ee1cd83c09bf318140ce83d10e9937de1f8836e8653066c170860105360ca26fac31f027606326f9c13d06e20fa26a8c1a31aa133a609d8ce89b531c546d44df1814a064c6c28def98de02c2310c13b0c4137b60ed82cc9b5736ac0584deb87360f1268fc3f9079a040c68f840e9bd3114c2934de7808a06f26f2c0df0322055a6f1c1971b0937861c386e98dd21c2a1fec09b05f2337a084c10907f9377e39d84dc9bbb03241134ddb82260f1a6ecc40b1baf34ac2db43fd87fa0c5c29b82151bab09d435485da9acf17fc6b34dd3842a2fe26e7cdcf0736179c1f34dd186860d041f24dcf87360f941e2837318d5373600d80f89b97198c3764dc980ba02ca32dc0b30cb6055a32cc3f30cb1107630e841c9b1b0e241c3845d1b1a0dba6e3c64f0d1537161cd8c8a9b8704cc1604087810e18fc3684dc183b201146dfc6250d1536f630e86c89b77167c0f182cc9a3b00ec68e80229b7300ec6dbcd1d00cd36d6695840a9b671bf43834db1814a02c26bbcd7719211bde37b8705081d18860ed8ce0843b03fc07e821d0d3618826c0c12f1b0136be34784dc826f04dc09c80229b030b746c04dad827a05a26d5cc6d0cc936a639984dc9b4f0d3c23d805d06c9369609b80ed02cd368e2ef85e70b91368631f872e8b27026c2608cdf02d2172409c85931b3f07940fa4d9d8a8217da6cdc4cd070d13e627c85f69b3313340fe4d97834a337a6cac4831b2718743364d918d82363e386840e9b1b1b8c3334d8b87360f9c2f383c499d7028c2648cea9ac70b8c6b144af85ba12ba6c4c0a30161361e2f7820c9b0b0fcc6c1c5ff0819132e17184ca9b03161c1614d7f865616e46bec7410d7518e604584830c3a18e26bdc1a31a4934fe69f84dc8e9b103c3a681269af3025c07981649a5b18246968d1a9aef19d43684d7598de103a6b9ccb30c8135ae63482888a6b029c1c444cb832a35aa257c587025e0c5c1f985ff032e0fe438287070d5632bc3a082c30582055c0ac85b90b6e1d8c037848f09d202e4257872719021a5c38981d7043a14d426587149ae30d9c6a2c4c71a8935be051875f8656354c058465f8cbe1d7a6b6c1590cb602c26b5c3f31a4935a602781ca9acf34b42064d6588da072a6b1c6010655358626383869abf04c41f8858507b9357664c84b29a93065c6a44d5b8e76137a2e9c1430b420fa2270c5ef078d136e27085d309b535660ca8d578c160caa6aac0a5065602cc6a9c6470d813546306832a9a9f02046a6c3670701352e1b3834f0709352668d8cb102b1351e38686929a4b18346924d45814a0e1a6a1c73709bd3506361873c9a7f34ec2074d3d881a34ee386873a9a7313340ff4d3788da33b269acce309bd196e636865a9a671bcc3664d318b0a0f6a697c0e7001a022a696c5b91a571d043834d299a36349e63780b29a47348c1944d258656348e360870d0819348634686689a3f18a43824d1d809601340c64d138c4a199a67fc44f091133c60ba871a99d702c426e8ce38c921cf2662c01900cd32ee22487429947113c6794c9d814a02ca64bc1130a92322c1ce828b01aa08b2631c5ff14270fcc20547698d621c423b3c0d50ecb13fc11647638b6e110c2dc4645863e19123b0c1a91a25195601686548eb7110c64b4315862a328a1a5c02b06951d6618d8ce28ea70c8c675474799fe33c239cc31519890d3619b834c86930cdc1a4470f892a32ea381c60f19390cb618a832c83fb0c6c0fe46ff833e284a206c3f908190d5e19c835684ef0c6413b41ff863607fa1b6c33b06d909ce18c82728d8b0c546314329862a0ca2193c315064d0fee01a8346872f0cf41cb435586720d521cac33d07290f761fd83dc870f0ffc1c346638d8a198a361c6c50d851ac636286b08d531b1435446958d8a1a52324c6c50c9105d638781748cbb1c3c32e46eb8e1e1baa35bc70f0dfd191e3878646801f1adc00746758d6e19d231fc6b70c7d18d635b86348c4b1c0c312463d8e0618f239bc7390e6d1ba639c86e88d231ce434847418eb61d6237ec75b0df91a7e3ad869e8e2b1d8c38a46298ec618a237dc7630df51bde3b186f68dcf1d8c37346ab8ec61aaa350c7630d411cc639887408d6b1cc435a463b8e8e18ea389c7530e25)) (q (ReplayFast.packedGroup 6 0x29cc1cc81e5082e2ba457b84f50192095c11682cd1996153466d4e65810207ac1c04e6382a6022a730c02f0c4f11043134e5f8cea06c25a1ca7f1685396e368863f0115395e3a587189ca300e40334355809211941aa4e4f87a22932726c23d0a111b7636e836e8c47188c3664e4b9c6a0e9a547ca8f0da11296200807d80fa12941bc4e4989ea08b2723c90307962412722c09b02d138f607a88a68bdb10042f64e35880610045a04e2d8bd6178c48ac4c10b91243e29185c6914f229c48a890b07e6243a48ac3ef07e224526ccc0a71b31389e0cb8e019b2610326ffc60b098e067c6a1cd43065937de26086869bbf182468d8d939a76137a193c60b064d35fe18785929a87350c35f4d7d834618342c283ed05c2389c6bbcd7d0b6d2a8e5518d33887e38825a2c0cb074527fe1e789fe96830d0c65c4b3d865e0ab22ddc5ff0b752cde2d0814305992cce17182dd11dd2cbe30085851afd229e4538dff115122562ac84829127224c44a4b05809206ea539c07114e52bfe1cb800b06ad2bb66c981b086db12341b64acf88be379a54ec45d09052a3e32880e4951b15247004a8183c20504163468980660adc05c81d90d12320434d866b043e10540da4a7f889a388253bcd331921299e2268037036128be306840c93cb113401b81b48733030c27683988ea3390c38d45c3801a087a1c1c44d1c6d0c4e361875083a728bc51883ef1291073e303832c820f18ac36840c19a660e5a05fc5550a1101d60e98a8d0882279401480c1017e073c1188c9b0ce61b3c1a48075153902fe05f8a8d088239340e940c193ca02fc546844101822bfc7238c8c81830304189837b1c8a2794014805d151a11040e98e3d159e073c1188c9b0cd619cc36986cf06922cbc72d8e57168a2cdc576833908ba0d5c312848f020d0c4e4f28029017e2a3422081d316662c141a481cf0da208c433a8c9a8183279401480bf151a110403880c10626392c57f431386762794014805d151a11040e98e3d159e073c1188c9b0cd619cc36986cf06922cbc72d8b45166e11741ab8617091a041e1c88712818301c419d89e50052017405f8a8d0882074c71e83130952170c64d866b0ce619b436986330d9e18741a48aff165e299c72d8acf08ba0d5c1aa8b490c2e018c2408483166e041c26383830332030430181751bbd1be639586f88eb7123c3ad4a7387aa0dba535c14f154d27960e980bf14ee393c0e946f986de022c1f885cc83cb17342468df6817f2cf45a08a8d0882074c71e831303ca01740d8866b0ce619b436986330d9e18741a48a67165e2a7472d833908ba2d2472b835700c6120c0cc81030c2e02bc05f80c30cc61be41dd41e5967a2d04546844103a60c7c19083231aee06d45478231046e071c0e48e2d14d629fc00c8429150207946488a730da21b2c247806f0c7e27926bbcb41151a110433986cf192239240e94b3d9682074c6bb8e4900eb2a340e98e3d165e1174533808108820c4c02381b10cd619cc3698c830c660d5c1aa8b4900c6066408180a506fe0df45a28b33167a36ac24683d900ea0dba6bbcb41151a11047258b41151a11040e98d77036a08dc71681ef14fd35de54684411aed2a3e546844103a606d42e18a8e9683074c7168029006e2a02535ce2d14d52a360e98e2d151a38d47284a8d9c6a2a3401481b11c6a19cc367834916813976038836c9b43022c6d085cc9cb72a040238b2e9cb31a2c31e8aa695a716cc5694e5780de01c45768e451665348624a8d21199d395631a80649ca732040ec4e51888211345a046618d4a198271fc0c9045d12d60818df9096a0492347ce290d1e1d62718ce3112f12d260238064964700cc08d862e956310c429345c39c7a0c7c18e8231039e38845978aff1ca20ce411b823b16922c8c55885c31c5a0c4454083a502c207b40148047166e2a7471f8aec94ef38b453b4e51847a2bfa727c31f06420c8c0e3801b045e10ac0e44e4d86420c8c57f81c7006e013c53b8e4b9c8e06c20e7c31f06420c8c11482270856006c0e74e499c5a2a02547ce2d151d391e33986cf0691391618f8323094a01f40f2441d883a120a71ace3503a5363e6c786a695cb10f411f8ae49b2b1bcc36b489b8882365464d4893879e0f444494895912a21841e6889a9c83179419085f3063a3902721c3ff014e05d242cc859052e216a720c2b10556147c2ba4a95817208ec54a4ae589d22b9271fc06f018606c431286729c7b0c84191847700b2073a71ac3210646321264cc0330486046c54a4ad3888e06d464c85cc83a7074c5694df780e237dc04541d3806e11340e982311c6938ee014844d1c6938e62208e37806e38d66bb81b498cb01dc24a836e95cb154c2844ae185ba265a567c31f06422b2e06a84ff045d2b1e191831d04212846523829914212b0e27a822893e30b544f84aa780de022a49ec2b7126b123c4f34933926a24cc16b893c952b03946328c9a93d311744f1c04706ad27660198e3291c300dc1a348d989da030c1cb45ed91b623641f688e083a70c8456581d3158e2a9c4bc41d386420c74572832115960c8c4ec831f13c638d42f68acf03de07c40f38a9515c22b0c0178c9303aa074c339866f0c7a2796395831f063a12cc04585a5028e0c422f6c321063a279418f89e30bda179416882b705ae2b0c4f481eb0b91) (q (ReplayFast.packedGroup 6 0x2b461cd8ac5827a0f9a55ec17f02f2059255cc497089e10e23cec4f904591e6e3cd879d087127fe1e589fe849f08541274ab7814637bc68d43158c1a0c52557c0a5098e0e22551c60f0ae92a5e0d28334950b147c2bd4a6b898e377a52fc131032e056252ec297052a244a4ffc6051bf11bde5ad84a515f10eee302819d0dee0eea060c3b509da030c06048db876a2362005cd3300151bc6129822a8c4f02ec05c8b088aa7100c200848b89e60e8a005c00b069e11ec1b284030802122c59c84f30746005455780088917122c06c838b0751122e0058009069e11ec0078a9f09220d9220bc4f50a4d0d2e0198c888367090c0d941ed8e26122c03c41e584b631f2004c00915b5018e00a8cee801310040048403068632e4564800b15aa10fc23d803719221b3439881e50d8e018c41e8ae515ce13cc1d1801b069e0d9400a806680c710441d28add15ce018c0f6400995aa10fc005841115b20ed400486f10de61b54366835700023242004cad900160ed456a843f03ca2b5c20883450d8e1b4c6418357082e00241b783d515b9079623d837d152e003c56e84a5158a2b5421f803519220df43688a970c7e29aa031cae70aa62b6a005c4410806100423d800b107a079452e834319720e9452f8ab700c608f471b41e5867a018c55189ff0052189c1a5406388060792005c063154627fc01484410806047454a8a5f1c6a297400580bb11b62ae471982491509002e22082431932002c5914ab9954627fc08e847b051a0cbc2f184030be2100446088bf117a22e41e588c50aea147c2818517116635f44634aa386c234cc5984491809e3942208c4111c42124252fc40314bd2a4e01980e4950b2c9c0558ad08e8700dc3a14a5f960602ac5644a5d88062b640558b4c93ff100c54280ab14e1236e2018b1501562b32317c0450c5d235e46b89ff11b5235e1e583d111ad1b2e00781f30d9501e6200807906f120f65a18d3315651d6e5b58b690b662cb2370ca5f12bd1b2e5518a9e8a0f36f466d44e78b5a141a10cca5d19b5003e5a18a93001e110401781b10ce61b3c6488b4683af007c07c400f957a003c5498b430dc20864252808103ea2ae419e86cb091e1104273871303ae13b455544e7805e110433581b083af0cf4365848f00de00bc220840119021c4c49a81d709c6139c15a81f71582095411680b5003e006c30b8379085232fc55a804903962aa210cc6e1157a003c5a183410806100465c8aab15661b2c0178441066e324424786c70da232043898675126a086464946e1957a00bc5a184410dc22a9c341c63d0d051b860078a93157a123c252802f16861104040840103ea2bc425986e10cd619cc64086cf126a0ad46488b3f09221d6c1f883f3169620f412f8af30e26281410c8b0095e300bc2208e5f0e5d297e52f83ef14c52af600784a5168600bc2208af515dd2abe027806695270dec0074a69819203e252ecdbd1921295672d8c908cb7064c32d41bb88be01140dd490b83d62bba370c02f088206c21c9c1a30c1a0cb46508d088083185c1c98712801f003c02083b08d97100c22f845d155202ac55a46c98d9215542a98b1c8d932d9c2ac8b208aaf372c1c344178836105c57f44939aea02ca248c40308be11740f2cad501562cc2020c1e5001e2d0c2f185f10aea010459a8b4b1676154c2498ad50aae124459d455788be154c21e833b07aa2ce437c8aaf09c61072249cb4b1676154c21e833b080610040558b3108ba12441ea8b39068632e437c8b01155e138c389873f1c991246201840114aa29741e6890c8083003c0f28b43087e00c464886d10cea01042488553193608f47258b0a89232af4365406388062b6c0558b4e80832d0c020845f08ba2ada020cb4316ce00c421f8c910d8e320c5ad86e10d92187436886350da60cdc36585570aa20e9c37c842b00820d3c389806315ce0fde67e836480c710043aa835507960f3c1b4890a808329a433b8b4307ee2adc5aa8713092a124424985db0d2a32fc1b08041152612040318cc703752af621f841908be117455b83a70062100c20083431972324436687310a122af4055823d16052af611e8ac8956f100c57380ab16a91b2e018843f066e1b2c5ad8c910d8e320c3708713091a12545b581eb15f12abe2018369149b294452683cd1c8d1be6201840116891b8620184010836138c5398b4516c11b2e018843f19221b1c366873103da0e9a346c0c9045907b621f8337080610041a18cb901960e8c27185070a1216b42d8823d0e262c3c5838afd092a07b457441e5801e2d0c201840116d210f40f28b3f0d1a2d741a18cb9161a2d8c2748553047a1d0a346c00f07160e9a0f2c031167d003e5a1800f157a2adc03881e5157e2acc21f803119221b4431f808b02a607c4557439787aa0e620f2c071168610ec2468ab30062324436386d10d96320c31f86f8801f2d0c1d28e6503ca01bc3468b6316ba2d6459f833d092a10fc0188c910d8e1b4464086ef15e22bcc58680c309da0e5c0078713076a010422b8cbf16a11a365a183a51cca07943468af716691a3624a8af716720f5453986e50dc21a34379839916022bc45794af7887e00c457ace6119212bce27a80c904ae08b2578c2b513cd07962f5818515de2bc45798af5087e00c41ea8c910d8e1b4436486cb19061bbc31f861d0e56) (ReplayFast.packedGroup 6 0x14e421c44b9897212f2180c61305520c0270cc19f1c3202ca180c301152d3abe2428eae9c1b18247064eaf890e1642756c60f0b89156e3018e0d0e121c2c3a587370ab63aae2ec84de9d530a8464f4ea78a7a0f1a239c4730bed3a960d4820c9d47067c74a4d879b0e0a2a245c3b109160ea2750c4c71d293a7e18784c10b9535de17086011aee0ca268fc5dd0bce15e228cc11315fe322c02c8d1e81d3148c2e540e38a320c342e5400b80162d0a002c0e9000a038a74ec44f0852126465e84889c4f18247134e8385ae2482570c92315c226ba4afc2d712bd24467418910949318242ff8a4892b7296c53183f112b53a6e4e883f1125534ae2548d2a9cbf150472f4a218c06288230dc2990c3538ce2a08e328a6b133429a4ac58b322b12696c5491a59016623b80589be716746f94ce985fa33a2020c33d0081155e1ff85569b9f37446e7421d82020872471ce8711c5297652e8d889cdb39b464544d3939e26f41e788c088cf119c2694e91809e3a421f3c17f07cd11c623881c8947728ec5214d3d8c1234f426e49c1938223141e588bc93830f444e04d419a82296274cc2211a053a5e07b803e89b3182426c840c9d2b355c6a0cd411d1d20de3d18837079a211a749c7310d9a2382748c47103953a1622f889a9c0313a42854d3b8c123802472c29711c934ae2228c60944b3a145124a5d8c12364a506c299141928965128d3a904b297469582a111d11e5e3cb882494b3182c1964a3b94760f3c47c479794b20a843cb4e8f8c1613726c8cd91193d3a3607a82669a7f182469f4e8b834618342078ca11aa13a2608e8bb89d0f0cfc1b24e85944a066c0ca88a89d073a0c16b82e312853a0e51882d512b93a060ed813b05f20b326c0c58502620fc41ed47699bc61da46c04d2b94ba2872412c8250f4d326e64d82d705c6251a64dc96105aa28d24ffc453082d1ac623784d28d5318141e58c9b13fd176e18b852f052608542ed86a90d6205be578816f058133766958cdc9cff1d9c54641bd809206f248ac30f0bd2178448a4e7d81ea05aa509c5fb07a2284a092c29f07a20492289c51304c939ee16c82db12a51c9632887249cf30b945184e7785ea0b324a5c3ed129539c65dc823b17d937de0d1840e897b12f421c4889860e37da443c2211ce20b2a42cc88910b20a8414c8886911322344308295111123c62c2858711e1277e1e689de93bb0f441e789dc9ceb032c1d34db58ece2bcc1d44a598f2e0a5c3c945d1805e1742412c825052a203252bc3f31b6907860f0807e9223253451182dd1489241e52c8a57120e244252bc3d1079e295a483c3cb120d28863028607148123ae475829711f528465108a1097b7011c0228bda9ce70e7c1e24a258346065c0ce88a287572d041d5494f9492253c16e8a248acb39342b2494985a60b7c17089489a7723e40c8894c880f34ec2034e7182fe0a1a737ce47074d34461a18d109cdb044c723828a9a1306ac0d6881f1a12203a401c3cb11cd1e5e3cb8299100539ae37586c09cd310ac21884d29ccf0a6c4c34e65850e0a1408781ca824b17fc06f83f30249398628289fe9cbf0e741e24e5b807a03e2692c221059534060d481ad050915866808560824b064420587090e0e194c6578d250249395e2338488958b0e84562450187421402726c343067e0f02723c1ad068613fc21c4e438b1e04d41ed45d1888e06c22b2cc6b078d15862b285d10ac138ce1ce83c09c2f0e746454409833a0404204465f8b0a04c42db865f02ad36d66da85b8997f0a8465f4d15827a0fa20adc0df02b5102668a84089c13044c145415b85ca056a6fec6050a0a37e61f98de305ca38226edc5e10bde15d2682cd050819372e0ce819910f136f630289d293830f344e045bb8e8216ea6c7c6d916092886150829514411d36080874c8c370404578457f8afe186a691c60d1a4535d6302819d1ae93626304840e9afb040409244078c12101a6bac27707a2363a6b7c52f0532158a6b1c0d10319169e2d387149a5b044c1444b0588ca2c1239cc1950dfb0b8c39c46838dfa1aea044c02f0d060222692c16f02ad056e1f98de31962056a32cc5ff0cb129665308917079a2962690c0570399347e3b3828a9a230e7c0114d0982860b3a02cc059039533be2828df8847f06741e8852f0202181411f4cdb87360e9a11fc40f0e12194c352874b15e2049411f855e99a7013c026828a999718140ce83d1081d1b6633f86d90ea91b160d186c4997f066c1e886c49973032411546c58c1a3644362408d819e0e8a044c08d0006022265bccb70691326e680840e9933395c2b147358e961cd226cc70b0e6e136210cc43f04311a2611c868899270cec69044b5879e12d2644c19d1a3d10f624e8378886f150421b40bf887a02fa273c44309cd31f61f68dfc952b00cc54a468f89921a3a63dc19f1add196616d86589573119c55c4ab783422ada52fc3ef14bd0eee1e583ba98cf00bc0d841b3806606ca5b4c43f1a212d8e0188c9096c30c6c7214b5d833e36225adc1a11a492d6616e8e168c430bec3104b51832a358a5a6c33719a51b1630686c495bf1004633400980122b7a591c43f06912c360378c7a886f10dc21a8c6b00460d6c1e34aff8a92376a57bc46708d217da57ac3f31a592bc6297827495cb0be456ec1db166d0e2620686e90711)))) (q (q (ReplayFast.packedGroup 6 0x1fec1f787f88d3f0b744fd457f835a06ac2d082ce8927182c6a14435814a124a219c613060a2a5a216c53f0511109601587d6871f17a473b43518bce171a010c3ff00410d0e2bf80648683066c52c433f88fe325214bc297193d0ca61a8838f1a250c26178894884eb0684693412385ba341a010c4cd0ea100760948ea4802f1dbc0108017067e0d041a1801d151a39341e18e070bbe179c0bc83e3074e0ea406c812301f208c4291825f04ba1ed43cb824f870630a2091c343003a0ea470380f51dae0074703833f06862a3421a802104560e9c674850302460a3418488de8247048c19f8343003a0f0c72683410f32179c1f180fb0a52381c54683290f4e203442189871036067409a821504ea1a9c3518b610d3e1fc412782d30fa50ca6091833f068600741e18e4d06821e641ff85e707c603ec2948a8d07a218143c9879f0f221e5418c858f042a2bc435186a50d3e1c6412784cd05a61f4c3c74123867e0d0c00e83c31c9a177c07d85e71c0e2a3401080170f42212c4048299074e0ea428180d90d02048c426852301f21ff46748815042a2bc4351869f049e0b442e481f317f9048e1a1801d067e0f0c72687a11c0e212c1d38a8d07521a0406c85030682179c1f1817f086a10942d285fb1dae1ed429387b904be0644165883e803b10b441a801d1dba333a00ecccf06860e9c00e8343074e0ea467b851701b21e843fe884d0206066c194829b0d7a194c091805d1d0e11ec3c188491bfe1e62216c42d079a1e32216c343074e140c21a8425086610b43cd83d110723b7428b851f1ae620ec3fb883307da32dc00ecee7034a0c14309833f00391e6641588290f31030e27680c29ca70b8c6bd4ccf999e212a6bbc60b09bd007619a8571003a0d9267bc0f50a3e33da667c3cf0f411e5e1468796996f10d42128433085a1e6c419883b0b0a35da53bc071005e113424a8c911ca61b1a539c1850bed0e5e01b844d14ee0e5a34cc53f0509030e06182b7043e1a64667494982760b1a3cbc3350f2d1fa631b8c8314e507864a481e08edf00743b747e384420a1414185e71d811f5e65b80648edf1fa43f186090fae3834207819d0edd1f5e304833f06ca11ec385873709be131c3eb41bd88ca06f2773c7d3042137be0518845834202c23dfc1a11bde10323dac7b5108a1efa417c1a11a7920a61e883cd105e381c4144ee582ee0cd276bc435084a0d0c1d48ed7074d3b8e0d08d3e861306941848ce49dc32fcc10647d3841e1f4a422c84510993b7e18385ca9dbb008400b834307520e9c28f80f8908b0fbc4224edb898e34fa76ccde30cb212ba41fc83f102a0b7432f47b58f6a0fc41f9883e8f6b1ee41f687b49daf03d42934e078a7a39322dcc2dd0b7137460bf817902cd35ce09e8dd0942736c46b98d9893e306745098e070c352526171893283c324cc4a489f0828305040f04ed5832e0fbc6824d6787e6065c6b34bad805e00dc5d6407b80f60de237ec29b052226322ddc3f30dfa0b8c2dd86ba9da7125c24c85f6824f0f440808299024d3b4614f897c824b0b940924ecf86b239b62a48e6c946709141208c4a92bf12fc25d8438929f0974159451d8a3a11524a2c94f12be25141718a3292bf0b544af4ab188422ac2766cb2301aa322a763c10d1d8d39ce29e8e72967f184c59f4ecb93a60a7c4c248ef91fe0b6c4774a2985ca28a24e0c92b125e0f4444f44d39382134a5a6c1611cb5021e5a68031010d3b2619f83591c2e10e22e1c2b70b860762763c53d078939fe0ed820c998704c46614e09832e0fbc2064cc999920012591c5491c11141e2838b229cb3396449a4db382422d221c8c047067a1b4c30b839113d133360fb8b0c8cc30404330861a98ef12cc63b8cce82b304bc16e8158991f39fc6474cc3832e0fbc6618db307b525066668526926724cc4a48e7b1281398e0388e629d8b08f41c14eab842a2fb26cec4031b39072e10381ca922f284448b4b63889a2d8a2b1c6030d7a1afc3a587371d56158a761c3190202198a760c17f05953afe0528e229d73150c144828b04460aca752c40d1b660f726c9c5970d0d041616d81049ac7184c75c4b3f854e14fc2be4749899218246c98e0c8e4b10a4218822d1cc91ab612882b28d4311040d7469d889a1104615442f885210842444427885e109c244466d83563a922dacaff00b234b2240c3210216358c29f828688b3066c0cf885e87c3123c259427394fe2cfa0d8c6f9074d05ce2368ca682e30f841d4416f918624b406f8984820b0a4c10a852f0b0e17ec282816f0d3a1d243ab824f0aba16d421d81050d5a0b040b885db09aa116401981b10cda187424041058a0a161c2fd8215052605bc3ab85b50b6e14bc3a4855d08761a7412780330d4a09cc30d8af108be05cc08285db09aa23041f980e10e4a12020b7c6a10d5605ba650ce0d1942296275ec0a31b553aee28d850f08713ae61538a969d6f050c2d082ca86ef0e6c7198dfb0786179c2a2817f18d610e41bb83ea9d6b0dc41f145998b32167421c45418cea1742099c4690a8210e2039cc8100e60764099861686df12341b74d238346348a759c545078d1d1622587449d6313ec27b85f6879315042fb84fb079134e623681cc89e313c427785f6963b03b407980a8814f029c69c4b1b963a2c6c0c64d918c1a068c6c844bd8a76) (ReplayFast.packedGroup 6 0x18dc38d80730585180625581a10e1a191c3758e0f016602c40138d4500e21b722a8c0e30f660c1440e446384de118426487df014618241fc80e305a20c6c2658ea31c4635ec7458d5103f612b42d486c10d721afc38a864719661cdc23186ff198e1714013806f0aa218e22bfc30501c5110e07182d1103a203c2bf879905ea207c4138443026217fc6c2824d1da9091e2bf878107de04c407182d105de1e6417a877b0f0e1ddc3068d231b0a091c76a40a79b3614d46cc80a718ca1b9436f86350daa2d241e6875488c311843dd80e30c020c144114601908e20b4266885101c60b441378e8b1aa235ec36083ed0dd621046cd813d06ce0f941cd8836899b0c3c071446184de1e14423882d01c60b442308851099a208c3068d5118f61b0404086eb098235346cd44cd860e038a230c0e305a20fcc6bd882305fe0bbc3ff8659102d110e13784cd07fe1eb40c9880101c60b4418d83110fea0ad42bf860116a21fe436086b90d7616141f88b2f0d6e1bac65987150e8216dc2218d5f0a6a366423084e519251f760c4818b00b51f6624384850871050e0a185a105ea34923e9c3a1074d1ce638886c31d511a0e0988d310d061ce23e7c131032e3a923b5c1a11a511b6636c81bc88e711b40d4876a88df11bc2394017802e257a25cc01709711f2600b8eba8b33005c2cc4377802e0dda099c01702651ef600b8b1c826f005c09b44bd802e12f23dcc0171ad51ede00b8ab88f63005c6eb47af802e27e23d4c0171a391e8e00b8cc08b23005c2c84795802e31a23c4c01718d5008e00b80228873005c21c427988da2c7c13c8ca7161e08f45b5477391ae261a3b5c0170e9e128c75d46a781c61ddc17f877a8d470fcc6ef466d865e0aaa32fc18314e50aee0cb82ba8b8b13246bb41e1864a07822c9c5950b8911660d18ca0861318346fb42f783461162160c60d14910afe17b8e988153005c0fb826f01510af60cb8d04857717fc52b42b987e2197a0adc19102b508fe2ff8df883f30b4c73d41d5853e08fa071c26f01c607dc18487f7034a18442c940e38fbe0aec41583f901c607e40ea87dd035a06ac1848d0304de0c6c40b87bb0f0a0ae415b82d901461ffc15e884f0cc21e8a15dc1ab04de0aec0fa8081057e2adc3b942bf81c606ac0ea81ad0612340c44485cb0b2a1a9c29186a305b21ea2071c0e303aa1ec40d681ab0612340c40782d90fea0a5e26080e881c706ac1848795035a06ac1848d0303aa1f4c0fc826f057e0b5416f88170fe613243dc81f30cda0a5c0718818857f07540d681ab0612340c3d782d30f5a09bc3dd84c90fa607e43dc81f30cda0a5c07187bc83f30afc0fc81d5035a06ac1848d0310261edc403882105b20b043fd42bf83f207540d681ab0612340c3d482bf102e202c41182d90ffe0b061518808857f07543ee81ad03560c2468187c9035a06a459187730c1209bc18d80a30f9a1f643c482b9191107e63d481ab061207540d68d0305aa1f320eac81b0f9206b40d583091a061f340d681a903f22f3410a87dd04de075418484c103520c242d28bd9088e12cc397867513ca2f5215dc4c1061107ee6a88cb503fd07e63ee826f03aa1f7c41583f90612169418d81ad03f607e40dc82bb0fca1f3c3068d510d720b0409782bf09821dac38a8bfb0a66111c64a42c19aa21ae4355826f03720c24160858b098206b418485a517f6111c3b68c948fcb09bc4158309063618443d487e5025e20440808788857709bc0fc81fb07f20c6c15d8215105209b2415c1a1032e1dc2414c60d0c0a1824411884f057a1ffa40dc1ad03522c8c0d583091a0609bc18d87cd0f521f7c3f287d90f121dcc0978609102b028c6444809861206b440448118c120fe431481750e661abc26e82c1095216042e447dd8fee0c2413787a90fbe1f9426486090ee6331c3498cb30e1a1ccc70484dd0fba12a42ca8686901b08f471748098a46098a3fec4c90c1236bc663466d8d7e1cdc360864704de06ac747866d16b913ae2c085850b0e3422161c2c109d60b0a184c26f03ee0c2410847f784de07dc10847ed892a31da3ebc17906691f0604d875f834a36b2184c7df04de06ac3b987e50fda068426483090f9a1d7c3d481a50f822adc3368d3c8f830fb43ee813d1c891d7e2c381ab05ba0fcc0978af51a9219b6254808103e90c263b6826f035a06ac18486451bc61ea2275c1d509d509be3ef875f04dd0af60d682a90fad09be15e87cf0f820b4433687cd05ae0b543f6826f0f510af615e875f0f9d1f5630484c71a6a36c23afc20f0f810af630682bd01021dcc3ea875e857b0af43b987d5814a1f5215ec7e51aa21afc39b86c10dd60af43be8d610f421fc61b384a907010af66a886bf0e6e1b0437586470c1a068c3ea84c7155e137c1a78dc884df06a40d5891501363b82136c2bd04da09bc67847d78a3e098a3e9c7b705aa204a3dcc77b0ef20b543b8419f833e2962336c1ad03560b1c16481810bd219b23dac18704191e9e0cf8ea08f43131c747479f81ea0ec23cdcc4f047a2fe23ccc1ad03560bec681479783e217123cac4c103e915fe0a1857e8f27133c10647918bce177c1768ee505951e3e2af878d81b2382a3c1c0170a2e179c7578aa28edf068c26384928ea3117c22084828a7714ec23c42cf83ce0b3a353c7af10260fbc40846a38f5a)) (q (ReplayFast.packedGroup 6 0x150619c83a50ae211441af83630a4e1aec2a086d594fe2cc235dca7f153d15062a086a7076a29fc59c46a794fe2cea2a0c6a7168e2b543aa85410db51a9e47086c70da612243aa845713c629c2293c33904ba15c42288ca708561304293468f8362138c5b384491675106e1c18b4b153e00bc3a2434b96820e9a19cc3b108360d3c1a58339089e00041b187dd03e60dec1d381b11c6a032c21584890a9a062c0c281eb00fe008c0128a7f1696203458045af847a092c57e441b88362d5459883a71c6a3b14581441b86be0d2a19cc34b0672106c1af8b5488370ce41a5841b06be2cc220dc3390696106c2d6835f16a5106e22583450d9a1cc419c834b07b20e9c71a835f16050f66225823d1c010ce62d7868f06720e9c0d8838b1c6a138c20d846515c62b545648037047a0f6220dc44b08360d145a38b01047a142c39f8713091a123c295cb35094a2bba20dc44b0d8e1b3438987310a1608f420d848d091e14ac2528ae88d1f0ce45738b6b1696119469583450d8e06c427186a68b5f16bc35d868f15811aee2d785ad157e1a3e19c81b109c61a3c69585ad15ce2d2c23283450d8e1a9e389848d091e1bda347c1b109c60e9c1c5840316d62d1c5b2841b0b6200dc11e8b2b1976096446b45af81b20ec2295c40308022c1c5a08b568837100c2008b0f16822d7a1a5cb4308820d2c20d81ef1c422c9220dc37f05a21a3c20d8e211695106e1258e37168e06bc338866f0e621cac285841b0b5d0d2e5a184410d4e2d2c54f800f029e036412683af069638d429546a79a662d0a34ac86910ca0fb4433468f8b621d6a341c28b05611986108864983ce083231ccb1b1516046c55d4633823a047c53e462380860d0a300c0331135112622487428b8b2c241da8b028b532a9411e8a988aff16b42d88b2a8aa317ac2f1890e8a6b040c70f453182a22ca20d8c1b1076114ae05c8b008a530edc50444eb9c6a2c0226ec51719f1133604d816a89672ccc45082d71145118e1518791110e0a1c2ee87d688c3004c662445d807236da21ac435120a0f2c4804435879a393a1fac4950fd2398a1edc0c916990f6622485ad0c460d32117c22f0456095459b43d788a215c420b43b792720fc45024391974e08f45cc42718c6e2a9a136c53d0af1091e30484de83f7028c3b5407787e21a0a000c0e305a209bc18d846109921f7c1fc860900ee091c05181a1035a00047518e231aa207ec36086b90d7e191c65987370dfe331c2e28027008a123c21d845f09661c9c3968729190219dc319863d0c3a24d45678065154e120c097826d0cc106b60d080a30c120fe426486ed0dce1a543248733198e07fc05980b11c52137c0228027091e10ec25987270e5a320433b86330c7a24d45678065154e04bc761400188c201dc12384630fbe0684137860907f213246a28aaf07ea000469e8d3f07ae0f6426e400184de13ac1b4836b0676028c0008d1b0ed62adc5358705004e011c21d845d0df612cc64a87270b1201cc1c883da800309bc27581a107de0f5c1ec80011b621334636870b1b11000619d81a104de028c30483f90992038c168831b00021d246c4843508761c14013804719661aac38a8e59058607fa000c34f0c120fe413784c9063606b40d4800109be321c39d87330a520edc5b08cb301f609c40ff4001887611742e687270e5a1ca4369863d0c3a2a9c241800107960d5a275c36b0342028c30484c9198e284c3498cb30e1a191c3998e09016638a426f80270876368226ec34f04de132418d81ad03521a3c26e8da90e7614a41db8b6101f609c6138828b078e2012266c1a104de028c30483f909920c6c6d88dab0c820ee4659871503fe09c436c43f5848e118403b84631a8a1f7c137860909920fd4349873b198e38a426f843b014d118e23180e287eb09bc07183f508c720c4183881c87eb06840518647016202cc304870d081a38341fc831b1a8a2abc0388463077205d40a583f50e02320c1b78c650ff9118e05184c908c61ccc6598cc703fe319463f875488c7132471484df06de31fc4f4424780ee038c3c38247060e1dea221c39b0785091e03b87870efa1f7c13784610992038c1688d7b1aa2068c74a86c10d721afc3758cb30e6e366c6cc85c5087613343b883ef014f31946418c7880ef11843ef860907f209bc26480e305a20c6c03b877d014e35ec7458d5103463a541f685a90d821ae43c087150dd614a429a834f076e37ec3bf40a78ef615fc3b882470d4e19643bc40778fbe118423181a10c1209bc03b8ceb0146132426e873b0c8e02cc013873319661bac69e83f301c60b4463e8d3f014e154203bc077088614ac40e444384de028c03b83f30ed613246f18705196607fc02286ab034218243868147095a0fe407182d106360e2419c852b09d61c6c221812f058514ae07182ef05fe1f1432c87cc80ef09bc26480a30c1215443008d5b04de028c26481a10c021a4c0ff8cc7095612b430483f900ee1bb432480b3016201143b6863880ef09bc05184c90c021a4c0ff8cc7095612b430483f906363514557833b00ee012429586391b622adc32083ed0b521c546c685330a621b62295c26f0d26331c6a280770676028c26481ff08be12ac256860907f20c6c3b583ed0b5231946c6871b0dbe14ac38e46398d5e038c168826f0636009c72c8aa70b0e) (q (ReplayFast.packedGroup 6 0x12405d80d904862a541d78e3709d502ee02480070806100441e80bb048a08cc1a58b108177001c5a180490be200242f185770882100471b8b4b0aaa261c07a88ad121a0fbc4894049800e2d0c220800916262c841a286cd0e62392c57d823d09d21b24284403d875238d45854035800e00242f185f10af900ae1db83f307da24da00aca93016a189c12a822a800b2a4c00280bb0a61001e1af8007005600d400a82331605005601a8231000e2cc400a802b11c209043688b270cea0f6c6468aa0806b001c1c18b30802b001c01584030802122c1d480b5003638d400a8b31156a2c0c11a8035169d005620183d8800f00ac0048189080617c420080071c6a0a1c01e848b003600540608ab31602047c11a804904d634e456a40c1802a100c200803d091602d40038e35005603045558243006903060158233002a100c200803d0916006c05a8009031217c40038e35050e00ac01a8d39155209ac024812106c629ba024c40311a223a4167880311d900d608f8035151e0fea00ac403080200f4245801b016a005400480071c6a00ac59d8b0b157608d401a83470da21944072806703a500f600383a50df210ac2f880090729001e353802b000e2ce401b88e10da218d41b18db31511001e02483a9074e00ac0038009018206a423681890be2062c14384f508722bcc15a825708060ed41b1803d094a0df41bd817d024222f20beca83152229d430c8a6c807b0ad40be8185080209a46bc803d0702126c25b88a702422a0c5438a7514ee29b2134c189001217c414380c902fa0ff407c418b87520e9c015800701821a0469b818b167209a4584418b83162c0454188db0242011c0148e550de9062e01b88e10d8e1b44377863511b636cc53c40c1801206242f8828915b22b5434088e101822b22003c3a707520d3c00481890be206dc1448681000e1d540c586d90b8a2ce413581bd0cfe1b3c470418b87520e9c00485f1031206dc144868116762c2c135818b068a1b1c33b81bc8317113459d4007874e0ea436986c7000e238459d40078da61b1c36b86f3001217c40c481b705121a041a7818b0b8a2c045848345068e1054003418b8db618ac13581bc805700240c5818902fa061458d83f706ae2bec0158acd07560ce458c43ab80120eac1d286f9085617c41cac5e30af20124244402b80120d5c57d81890be20a1c1fb83ab162606140c5817d163601242f18d3714fa00ac1a386c70dde236c58c83a50af233ca1abc3f7075600245898185031606240be8b1b080610045a083a716322bcc1da82b511c21b1c36986ef06c629f4023835708320e541ea8b17094a0df41bd8aeb1536186458f43f780120d7c58a43d988d60d721d5c00916262ab41fd86d10ca20ea471a8afb0806100424580b5006a0d8c0048185031606240be8b1b0c6608ec0724339876a1b646ca88d8859f00242f185f1059d0b2e004818b031205f40c282cb16350b3e28f857885971a0413ccb3b161609a622682331c6d074e0c5818902fa061431c404988a2074a004c009009206dc0b9800a8093100c00480ab076206c4271842307ee09a40248cf30a9a106a03cc03b01f101261348009080602ac1d883f70362108c03c85eb0bc609e40b085c70bda0dfc67980490a9a282450183cd0d1d09e61d883a7019601e472d426987620e9c0658e3500f20b2c5a683a71c6a0b2c03c85eb0bc609a43cb8278859716bc5968237162109e62f58185065e0b3c1884269874e38d42d481b10846002420180ab07620fdc679854d09c601e4146817d030a05a41348b4b089a0d14363832f0cda08440f88c8103ee080413c8b0d15f109a622585af047a2c041a286cd0e62139c0f88b0e83a7108c0d8407980f2074c00481b704d20ec4005852519e509a606c825d04b206c4024842b19fe1b2a0e9c0790462153428f83b103620964271804906fe106a03cc07904b609641d84079801206dc0e980d900f2002c292851f19e5074e11881d307062aca0e9c2690aa200242f581850802097407a8251114e0b2c0e981b10856108c1d5833916ce2cec5858e9307b10eae20180ab05520a8c6768cf306c90ce62018911079a255c16a8a3c84d308c41c18b2480f3100c20083ab04c901262bf875a8013150403c854d009200240b3cb43082211043a887230e3e1b3c39588e1164a059c5a386cb049218020b3c5b30b9a0f8429540798a8209a402483390bd6100432588891562059c06c83a5001e1b2c53f8b2516722a7c5a380790b662cd41ea89ca82cf05f40c2883d02ce1932341c92b0cc30fb4494464d94fe2c940a88249123909a619c825d04d1192e19c81890be20acc12986828beb00d466445c3847638da2a0c5f503160cbc3304527841a0842209c57103c901262f8818900920ea471a828b067215c41348b3d067215c402484511c5a2502134c4030802122c05a83a91c6a0ce4118825b07062acc5928b0100660544073864b0c9a320434b8671036a104c20a84470b86242c5a340498a4e0d8c36a804911c21b1c37786d30a820ce41d2825d0ae20df436e804704d22b6456d8ad7076a0f541ab8419072909a647086c70cee06f413482ae8dbb2a2c5388a890db30ed43aa404986720e9412e85eb0bc62b5459c8b3b009211941da83570dae1bcc46c8b0115e6384c1eb46d586be1b5235dc09b1cb5) (ReplayFast.packedGroup 6 0x6a40f885130c2a06cc00b45138a2612e2353c17f0d4d1bde28f879e883f107c6864633930e25e414c88b2846b08b47348234819b033431946f38de62302147c8b5051e22e215cc983118227344e8892b138a17f40c882b88de71bcc44f46f5860a05aa379c8b3116e196446346f194fe2f0211fc9bd047e249a29dca0711ba0f345004441838214ea005c44100150de62ca837907011b961488992817f02fc1d146e18382005a276c61109d9127673481ec8897127422546dd860a1d7a2d7c5af0dba0a8473346dd9da226b22b7c0cb00f115a672084488573037c15c44e18ade15a212fc4e104bd12c625889ae8d97230c36589aa8bbb179c2ee8574805310ac01446db85ae266a0c1c00100ce060c21c46d78fa6005a069c92b01a624ba36ac38318b11b3621b8cf5002d034e48f80d3113d1b2e15089d28d9311bc32645698ad209ac3e446ad88c200ec033864d0d5a334a353c17902c514d61e685348b370fbc3e740bf89fe02fa117c4f5045d08962cd82248a63180c298459d832e318a1abc59d06ad1a7e27a86f087af094c1eb410d821a39ca2ddc47502cd008618d80208a93065c2dd45199d9e2bfa24bc5490a31074e24b81d28d2f09241258bbe8d1f2cdc5a045ed99a617b2336c12f1bc9197e32f866d05c20b8c49c45a3850e34043ca42838b4606a4141466d93ee0b944a6465f92ba291416f8a088c9b34043dc464b85f61d9c1d44423904a108a31cc4d30aca0f141ad8d108c6703440724225844a0b22317c6330c5d12c625888c68c672b8417182d5134118be4988e83124504164c789d11306273c082899a8c57260c4e882e51255189e34f89ea83f307e4514448b8f120f12067c3a9019e122a252c4a502cd0aee16e82ba8c330e0c61e413b827a04ea276c59502cd03c62f485c881d703ac07880228307013c29d413b8306197c09d84ec8c030e0c5c345f788de11e22f8c17f00fe1e522f6c3210f2a008c07280d1051517ae46089a9052a263a2f2c5771351178e4e188c7079a274212fc25f1d6610e22e3c4390937151424d45c58a2e3ab212ac255082d170e1ad80228b5f22cc45c829d118916a625988ae836707b40d982648b4711bc143457f875e229a2bbc8b9079a26922aac59f0b361f622a9c1bd194d154646689dd13c115064cd858713a107362368057039914c630285fb14c514ae37083f307da2562284c5ef0bc215e227ec46b1d6513e625e857489e30fcc4a544ed84d6168a275c4790871139e0f68de8896f015c0e344b1852a2652250c4a1148912966ce85450871128647f83cd1479126e1ac84788847283c2118a428903067442d4473864609cc02a443f887e2dc408f8b9088df151c2a184388013224c00444638a5e239a22ec1f704de134426787c91bb5112e2508166889315a42b7816688470a6447c441b8846048420d443f8242046c5e5442396de047c5c4441b82362f0a20ccb791d1230620e6c1cd026e1e5407244158386008a208c9ad07962692126cc21049a2ee2201c4bd0309100673487b681af06040c380d687f716641bc43e38b320f8a1fbc02d0c9e18f469743e9942223ac48b43db94720a5450a43d98f9203021e4c5e50be615e21dbc02f07e90de62508378876b16cc25843af8b320fa21d5c7670ba62d0209fc13f00450e5e39c8cca872b0a44755413382661592110c22105da118a1abc39b1d690d2e1cd8e1c868f02a4106405780ae014c07243458f1203cc55e40c781ca04dc06343378a7a15f20d7c447035d0b3e05281a118da1cdc6e48246859726cc1f689b8800b001422e4279800a11ca139c00508dd09ae0028ed284d30014240425f800a0f2211ac0050f3908660028eb083db001427841d3800a3a720dec00515ed06ce00284f8836300146fa40cf800a033a0c6c0050f51062e0028db88313001465e4185800a1e8a0bec0050e9d031e00280c682cf00142fb40e5800a0632046c0051d620232060c4bd0af102fe21584f71ad20a2a05dc8d5079a27f2024c1311da900d610081f48053108c2444015805218ba007ccf30515002e57684828013217c42e83cb10c1001e0088dcc800b09cc0c484030be200240038005002a00d4007800b036e0a2402480bb05220a7c50b8a1d079a0b2a05dc00914fe2c4a024c007168600240248e391625012600485f10312001c007800b036e0a2400a803516860b2c2ac898704be059a007c3a7000e005405d8049046608c406c800f001238d40658bab169a2a6205dc009000e2d0c36480bb16422c4c0d884e3089102ee004800716861b24220841103621a3c2718895000e2d0c22087230e421b3c3988345017e2d2a00ac015076100f64fa89f707da27ea00ac015000e2d0c005883d000a047c00481d3167600f45b4826b0d8e19dc0de8361169d0056003883d16860024589843f075238d42e18afa800b0024002800716860054220803309fa2c4a00ac005001217c40c480070176002c0db828916861104208883d001e0e943408a9b16262c6457d8337068a0e5c27686c703da2c5a002c0090be2062400380bb001606dc1448b430822001441e80350d0209e42ac8015130e08cc58080b5806e086200ac0bb0802148c71e4005801217c40c480070176002c0db8289168611040d9824313b219cc05a864f0aa6189c00284f5002902ee0038b430882))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c1398231038a134c53f813b0daa11845d84273875609cc3808772828b013401b814506c909ce2f980be828b0c74199820f021e09cc0f880e304fa05141d3427b84f60b1213ec31d04e6043c2778016828b13dc00b410f84d61ac40b3404d8422130430a803706ca07c407181eb03e6043c22981451bd21ebc118825304ba39f413e849908720dec23b804c84fb0844191803706ca07c40718273002d051628a82b2821f084401b836503d60e9c1d880cb021e17a40a2834701ee0aca0a2c4fb03e2038c23b8016821f084419184c10c2a00dc1b281eb021e17bc27b83bd028a11cc13e827f0502361a087c03706ca084419184c10c2a09cc1358167041212fc723810f05611c0653f8701047907162698618818f038c0b58bfd17e603cc70881c5018d1c0653f87008dff29fc5d443518bbe0d4236dc61907061bfa031c06310c5127618e820f0939043e736828b021e238a34fc4c9098e25aa2f6c07f0f11016e1af805a8ad306f467f45638daa364401e423d97ea08f462142c581ca0b1411645138f2a0a2a1a0c563068112e653f8c3e88c316c40a98930801f11bc00743f78a260b841698a3087eb2e2c71d8c3e84a3274436d89a88497038c11282c70f5e15a209dca7f18b9034e09d81688187092c3cd40bf930a260c436896309923b8a03cc31b1d79018e43f82dd10e100de05f80370eda0c840f880e303e600e4031846106620ccc10782a704a2030c01d807919f61e5466f804b1c9238442f685ef0a8612e427340c388a613044a040bf806e1db419081f101c600e403184610662083c1b08aff076200ec03c818b0f2a04f405f83a6809b07dc1068181058e0e0c31783f6806f00dc061805d03e207cc026825d046239f41c181e501a5013601b80c308c2018c118805d03e2038c0f98e7d076200ec67d804d0d9a0e0c26986190daa2ec40a980d281870aa401c403783e207cc01c82af00c60cc4199820f1c560d841b1869f00f2337c6ee854d03e2038c0f581f3097e12ec1bd84f90f920e9422b877d0ef20e0c01b83f5005e2eb45d780c3172d0fd61c183f511362ed21fac38311361c8c6298beb07ea315a3beca7f187a2f5461b8bf5067230ea3bdcaa7011601c45f34779846e00de3bc802f006e2e723bcca7f173a2ffc6008c0507ea2f721dbc237173e2f7c6048c0d076e302a34fc06303e207cc1d8869f02d608ec48e838303c91a2e1c1868a84771de4378823b14fe2fd23bcc249046e29fc5db477792ba0b6c4a1418d85ca0b640c6477187063172125c24b046e30422f9c5f3049608dc60745f3989608f45fb45e7941224e416e89ec894b179c2f785f309491db6151803883670d640f880e30976005c35881b2809f013c5f4849518a11d9649d8a0b05ba27ba3adc97b123a0b544be43eb8b320faa056c01b015a03323a9c98f13060a44460475198262f3c5bc8c1d08be141a3a7c9a905c227423a2c87f10e60b5c4384743830e3a5c2f8473f849630ba0bdc1870be105960bd87bd02c91ce64be899705b626ba0cbc1a1032e214a330c3f30cc1078e0f18e768e5b2fbc11e8c2e8c67098c71f826685270a4c319428f851e38c2392ca7f182516a648884b307a202a2259c4b30b5223fc16a88f48153326c0544721819a08aa38ec5230b5d107e519841e809326fc49389bb0c12012237ec4af0b391be61c18c268dcb11bc14446ad90f6215443c88750a97372c76d45479a5a061c02a8547051105160b382730a95015e00c814500ad10d63ea84348d1311bc14245f788a21222251c7d9093e128c0be45dd95fe14022b4c18104190a4e2b488c5052622d22b4c29f0dc914964c3898307a222ca147c6fd051d14766b2801b0e49140638b8d211d4d11d61f888968787322c38b83c1078611d469044eb93522cfc4c744558b6a071c02c81c902223aca224c4c91a7d110606882cc883f30641258c32845b033411643fb8c262a5a12cce1d02da3ada128c27f1d2235a40b38429083e165c2de8d9e84070b641728a3483cb1a2c61f86f1029e2ea20c6c8f514620f3451641838aaa0b22054c6f9144e0b74525403980720c8c108404f987a300c5f48bb1178e01bc344403980720acc02785250a2a094c0f2894f05620d84000836304221c8410187af0976005c22485f6809f00e422a83b080730d84230800106c6084422e80a90a3e143c28d85690556013c220803909c20fec1c040a986c6084403185dd01520aac29f83b119f601e46698e810eca0e9a054c3630bba084422e836100c6118400086f7034e0ec401d825104b202a40c6875303d6077c0a2851d097a14040c1445585660ac41b182110d5a1c740f58454840707d4101820109d51ca61c183f68e4f191c64e40a980c60d8c01d825d19fa02a46ed820c8e470e0c62f451394460b6c52244498382144a027c067009e018c054857100021ebc224820d0946060a390c4910422018c2308001007207a43ca80a91d721ebc10646ad84220ac40008cfd0d5a1c740ef846e89d71ebc10681df08de13aa38fc30d052d1c760318461000200ec67e82510f2a02a46c3470f805e3a122bac57504321f6203bc939140a27dc03b8a088e03092c11b8c068dff300c62a8c5101862fa2345c68b176605445ca46f999362542345c153029a2f221fbcc39178230fc5f28ba90e1e053c1fb868a8a27) (ReplayFast.packedGroup 6 0x425f84bb097a153410884c103e607ac28787c90fb21ebc66c80d302d6069c0fc8029041a11e40c08547059a0a3c11483be80530c8c10381c1051e1c840148e7083f315340fc820d08f2151c147827a83f305ac19181f7040e070439082c906f6009439440d380020dec0698d1906ca11dc10681810a8e0b3414780250ea1034e07680f317e601fc20a83468057000425f84bb097a13040f981eb095215ec68f857908f612143ec85f90dae0ec41d3839d09fe2eac16480d304e600941fa8619114e14a41e6802a81a72eac06c8bfd05060a3c1eb81f90a76136c39e86c3033e034a1dfc0251ce10ef64bd898905ae25f21d5c6d50c32054c53f8bb086ef01d4012435984821cfa126c24d0d1a2eaa19ec35907b50ca604d86f48157151405542f185e2365a0f1c59f03c50c8618e84ec859f0cf419442c3898e0b3a0e6c5d5058506a60d481cc84bf064c6b641e1861a192a0e2c9c907de273a01dc1eb03e600ec1d3802104c613fc1d880f7097e12ec000837b03122d042e9863302f6328c67e81c483130c8403b403b8076083c01083a7076207ac2548189077e16d41ce83bd017d062620f81e0807707ac0008211004216bc1eb8323074e0ec425f84bb098218541d583bf002200ec0898189073a097c3b0837687af107c37c43cb873a171a139c27307610efe3b98bab09fe1a3c34643ab86fe0dec1d881e5074e03e45f98bfd00fe1b343b983ab17550ef61268cb9175505ee0bd86e48777088c237828906ef1ebc3da435985422832190c17f030e17b2169c2bb02a605445c942c5813639f209bc13702d1075e00981d6845703cc0768022845308ac220822885772ee460d814f17410ae646289b713a6152c4e742a5813200fa140c9cf131e0a6446040d381a627da068c22b04520344670427d8856150c73240bf8a4a02fa126c27d0d2e093213fc5df094909f61218241048a2f1213dc38318562e8c3878bd0819b033411341979b96065a055c3590781015602a80ab041904e626384c9119100ae0158a0280ff04e403f42738ade0e9a11fca7f180608dc61e423d834a0ff211dc0d91c3d080e1d381e5074507e644288570a6a220a0b6c55103f205b446741f98aa227744ef41e59cea0ec20f0c20f017d044e08980771915074e101896105b6251a0e3c77705b239e20e2c365074e062405541b7913e24ac1dd8926831b131c4474189877e01da0c1c9d7139e0fcc497416d87960f4446541458c0a157a087ca7f178d025604780950045034e469853513e5030e169892080ef33d41ce801680eb33446f4403d85ca00f2026c34f155d012647782d305c223d201bc2db05a61282014c2c9004b009449981e103f1008601484c1006e07c407181eb09520a34010851f0552012423d848506be1bdc00b86d7144a0e9c1d88211044a38cc27d80d906460624261804d1222251425982c109b214d46a084f114790136118861907ea178c0c68682809300a401082a50552147c01b81eb06ca376c38b83a70762084406580f7068d00960f086271265008601481f101c6009418e8333041e00842b881d30fb20e9c2008218804300a40f88025054e083c1998331063a01d4260803701c607ac0f984a906ca12fc25d837b097a1ac427c849d021e13842c0845709360134069820f0042260c4bf88b3079a02fa010c50300920082026c68102da0ea2024c50304760e943158145076e178c1e6823e8043083c192854d09721bfc0a28dcb0042311c61e8507171100862f18021047e052c1e6892a8043178c11f83cd020613ac4e68971136a14dc2fe8020807b0b6c490402580ea00a426081f101c607ac0f984a9042212fc25d837b064601242b88573090a1f641af83a70dae38cc1c584ff0432060c261820b0556038c1468d8717fa17c45128025009a01dc2b1853b1a7a350401e404d8be6030c0268b9b047a2d8c368863f0ef6178c0c6c3f307e2296c51f8a4f0f4e225a024c45d041a06040c38bf30556038c25e828d0a320a2c1d583a707520f9428180d90092197c0c6897d1312152448e418d831a364449182e5135d06362bb82e10bc5012625c82b903660b0429a804880eb00a403a820f054e05060e38c851a1501d60db8075005200dc0f880e30422082425f84bb097a05041b285710ae615d41d341418e2e3b24055404f89921c6a026c18d126500a6260803703e2038c0f581f30952013423d844f194633fc234835f06f600a42818d0f07ae08c412e8e7d007e0504158831d066615a41c1804f03ca134c356892b125a156c49741418e860a2a014c4c119fe11a42278e57194607c407181eb03e612a414683a70762032c06c8029046239f407b834704220c741998569009e134c35687710daa18640e285b113a1013e1bb8cf50aca23f40c3814080530e9c157802919fe11a4651842f089e07c425483210a320eac159828b06620ccc107818709a6013c2b441c5827606841398535038a26fc26389b084e7227c463867b057622da0e2c13b0a6a34fc4df41b3918e22fc1f688c0828b19ec379413b8a6217fc3048a64809f0abc05f827b0be501360a285e9009a083c199831d006e0d9426081eb03e207cc09d84e706f6094c12e81b309a629fc027413b828a17a401b8365009a083c199831d098207c407181f309520e9c1d880cb04320dec00b83590746)) (q (ReplayFast.packedGroup 6 0xc1437942cf871a0b3a1f5c429077e0faa245c6451a351206036855688f3143c0d54295852a265a1c2c4c71cd60e120dbc4c1036d11de0ed81f484871bc41218e708803100434881fc88eb191470644738492101a238c3f90dd9111e2238c2c88df05740af80e4855b237c156840688cf23f40de44638c1e164a122c11b023a30c2019c03304922b4a119c24504650ede445885b07a222320b2c18102c9015e1db813d00ad11861af83c081db03b4476853712110dde0d08376880f29fc5dd43f78ace0efc1fb4295916e0a544c54219880e091a101c3a70432080a22ac2a3092d114e53f8c5a86df1a541b7889907de22721f1c37107c5113e1d78b4481871d6c061892305b2265a061c2df0185112e2b882b283c30bec57981e0888331bc706443783ee09bc3d743f5882228ea10bc3f5042d013e1fa804e829b0fd40a6411987ea046206bc3f501ad05ee1fa817a80f30fd403c442d87ea321a215c3f51d85107e1fa85da882b0fd4712440387ea1c62200c3f50cc905d61fa817487ff0fd431443f987ea198a161c3f50e29059e2e085bf02cd013602682c284ff0d5c13f43f788a207b421c43f587fe0fe44da43e784fe37ea10bc2170b0637521f2c4c9014612ac25683f9156e1dac68d80270e0a32cc3558cc704d6396455380451c4a18dc03981cc87c30c1410843db863620521ecc6a708590f5e0cf8e6b155d0f5616c866c8797368c23c81cb958e072a066cac70199015e5638056818f2b1c06343c9958e154a116cac704590efe563844a87772b1c2ba40cf958e033a0d4cac703510ede56384b685d32b1c2014279958e09e210ccac7043107b656381ec837b2b1c0de4185958e06120becac702f9059e563816681cb2b1c0724235802e07d20eccdeb07360f9a0d5cac70356128a056cac7046a007c0564191832235f20dac53d1bd500360a7800c80070adc11b84470b66123c17486b30d6a320433881d9000606d21d5c51f1d190e7e14f8cee809f0c6c027405b86c6016a03bc0e303d2026403b433d834a0aaa05fc33d017e24121c9c44700290e3e2978144829b0c642978c988233046408a8cf080fb01f41c0402d817200b40a6893d1b8e039a1a9c2b70fd909ae26481fe839710e42c8826b0b9104de24f813680a7014c0e540ef85e6364a069c0d301dd031e73e80c6859f0d4c167437b8a3a32121bcc5bd06f10bf604d86dc85c7165c17e870285a70b8c4d7898905be24c215dc2d305762e940a68bbc86ef02cc671824681c3146c243857a801b00b464886d10ca2088c00680e0820f2c140838348865b0f54053423384660cb21b9c52b12b50dbe1f9847486a333cc21786888673231c4ca829913ad086e60c8bed179e305c19c8c14840b162c10d8dc2826f0814233408f860a038c0d280f30456023c09b434183a207d2196c32d0ce61b3c4708c06865b299c60343238cd6174218fc11d0be90c760378c710c761cac49a808b05ba0f82171c31d05ca0b8c4be431d923a0b8449142f78b0e0b746b342cd81363a7c260830f02d60e9456f82c9870201f40fa42b99a5a016464742839a8e331a13ecccb07a2158206ac56501aa170a13dc2f7065908be0f485268317145c2e583510042386a0b1c6070ab900160bf81a5063a08bc0c5800502c5062e0bf81a5063a062a139c2a10681099e13386091b79099e4e68603139d08fe680828509ea10e2117c32f007108a624781d8844b0c2c73e422380622952105ca7f184d03c62f080f0827f082c49589d1137a0e6c09f420b84160fcc1f789c30736272a105c92712620e6c330420793560e4c4e641f980fa0b1a0f9c4471aba17420e2c1c5125d01c6038836e83d7113463041d3856a2bca068c4f501a1072628b85ca83830dcc1c041b789ba386a0c4ca1f127e0fc450c417b89aa169a069c2f701a503be17b80ef0332222a09fc3f107e62712089c1971b96230207bc97d1af6260a077c2f701a623e2076c52d08c5035e0cc807881ab007c1cf848a81a7068424040bf91ca23da00bc1f1002d023660d823717e101fe3a7898280ef0b1c540813e80eb22a445288ac80af072423888fd0b75005e010801680530c7c59b82c70302023200bc05700ee083c00081eb005207cc01d8515002e01fc13080750e8e08c473e86f913821a2c3924077805207ac0f98057097612fc01d80010a2a005c03f826106f60ea406a807719460d8c152818902f608bc1d14077805207ac02b84bb097e00ec0008515002e01fc13083a901aa02fc565822f0746115403b83cb02fe0e3a05fc02903d607cc02b803b0002145400b807f07520e2c73e82310952044c26982b9075606da03fc23104ae0e94055837b09a61b6a02bc02903d6000428f8a85090e121413382630a120f2407a80f701de12ec00b80490dae08941118613034e08441a380571a7101d625f84bb0776088c3704029898201fc01d8029041e37a44ff827d05261c9427981eb00ea07cc254837b017e034c0e981c7047e0f4437940d397fa397c26983b680ff00a425f84bb0002184c024c4bd0afa12141ec4029898207cc0f58029007616bc4ff804902d60ddc6098e710705012601d8de909e601d44ff85af04220c8c1bd861509ce082c392837701da03cc03f843701a601241fb83b7006e0f441e68a2a81a71dcc36d402b841a035c1a340298056) (q (ReplayFast.packedGroup 6 0x1ef40128311043500ae152802a80c7082c00b83a5080e04741c0809b0de5016e1af8ea6807f14bc007403984ae105a014c50d086e0612007c1630626073a004c0cf04ba094c20980e30ae2114467984891cae11a40048039056208440078187045e08340ee803f0a2500262b884510912016c19983c90b02033c1518e5704ba094c11880090826031c146850308f600a475b8619041e018a014c1e30042119c0148cf502fe0444163807700f900a61d4802903d201f202dc523019d00262b88413019e10bc0b9800904a600842288075058e092c119817f0302016c03b40759d6e07e40f48380801315c42288cf30ae210bc06780090ae2134c20980e308a2145421c846b08d2148c6fd833308cd002600480cf018e15c429185a90072033c12e823108261bc408e8600801300242b8842e801303d41988333019e0a8c12e841301c6031c2b8802108a211ec28a852308720f2423584670b0205c41f38009075203b4483807503260f7c1c0808100f2039404e80b10c8e1cec21a89030062244a03cc0810012064c48380fb041e05b418d84c900f210b4097813b0bfa28c207ac0cf04a615c41588b2309a5033e22585711a1e104c07180c70ae2008422885110c2203c46d1868701de072c1908db508d611b4157828b15fe05e40c3810b019e075c72d8378818f104c12d844b0ae2114424481a504b615c415780f51b4a392404d80c684b7097412d84cc83a71a2446f4031898e00c20a6c0a5026f131c6558d6080c70114066826700c61a7c2ad814d131d00c630184de801b003400b8b84801b082c5bd8b8303a62db40188a7b08a212a4222834d07021b1c368836719021b4c31f835f16fa000409b8cf316e61b641aa875517020ecc1dc83a5080e053c32a800d120e088c0528199098e120209bc4850ada0fdc09b8ca9199a2dd20e9cb7b06fe0df45c28b8316fe11140f781e916f22dd401985b306a61fb420381d316ed0c3e226844682ab02bc0aa42ed81461c343238e0d024202ca0a2c52f05320512155c5cf0bae137a119c211065e07d2103c86310f20fcc43f41e38662069a0c8c4c10a2e32920b7c6130181046e105811b01be0e0c5c64143814a131c1bb40f5834a0f92066c9cd019a011407a83d1118503d646189cd02de275407a859d0e121d2c3298143019a01142ff87e7024a261437e899d04420bb44c8852f13e20a643c78190828703d40b789d5061e26aa07ac8c3125a03d406689cd03c6050c15f41e3819a01144d582a1139a0f441a04143819a011407a89ab054227341e8816f13aa078c4ce8143138e0fb410341e385ae32fa07ac1e3130a03d419441e3834a078c1fe899c83c7230c066804502de275428289cd07a221ec0d0858705b637641f682fd138d03360b789d5139a0aac4d581e3125a0bf404d8301034a0c141788bfd17e6271c4c28d63133a03341f6899105b6374a0f1c2ab135605bc4ea89cd07e608cc0f18659133a0bbc25c41e382de27544e68de3055626ac30987e70002261425782ff0552267419a817703c60122119c16f13aa27346f1870b18da0aac4d585ff10f60b944c288c3041e100c1198973137e05241ed42ab864a27340b789d50002102c496809b044a261417084631a461b141f689c71be62b1446183cd137e1f646e282ab0721118e04d8225130a0a6c461440b82de2754187c4cb13990b56267850909a21f22119c87b041e37bc4b9416f939a0b544d582330a2e183c20582d1061e0bec496899d025e13042c989c707de05bc65884628817062c11942d584660726260830703910a5e00b82d48467230c11986cb1d960c0c14b4233939a01141e8820b0e3e2614166892d139a01141e882670566222405e8595133a271c1f7840a832b165438181f1046505be496819502ae1c7c0b74463832a0fbc51741bf802200640df864c8837131c3048de08833106c20c424d84620932213c46f000d102e0ce840b19620f52201c53d0a3e184c154857883230a640c843e58136337a1c8c53d19ae2b420b3c1f704de1ec40b34351853e01121a0c2b304150b563c185c483fb1d646e081fc857f01141e881b084ab1d2c20141b18e8e0ac4105400f885e003a066c1b1019907e603d81f88467145c23141c583c209520c1c42706a105ee26b817a81c308cc396404981c20122026c233072101164e78045009a060c4eb892f038a267c15f89d310fa161c09782dd1a922bd432c80810952261c3b482ff06810afe4d68045009a060c4eb8e53125d0716022804d0306275c49781c51ca626b20e2c1c512ea011402681830fd60bbc43e848b13a507160268045041e1262026c045125e013417d82d5135a0f9456e81db038a0c546bd82df130e0afc3a343e584220b5602680bd8b2e2222026c99f008a24bc097826713a6169402689ad060e21f438f84c11112261c2c0859505b227240e2859b1a92313424681f2809b011449782d510fa354436086bf0dd601344e94045828e1fac16689d70bfe274c24e8305041e21f44ba81a10636028c26482fd13920fb47078ab70ed634ec41787050c8a009c21d83e519661bec4cf8cc704d604d4721806f063a01141ff80bd0c3d12764e982cd13ae26b443e82c5130e0b846a886c10d7e1bac026c04d136d0b1618582c489370694308820f1afd126649789ad13ae273c0c18e52871b) (ReplayFast.packedGroup 6 0x268c4d480a507e61daa0a1cd5909961b044da872710f1048618d80a307f101e607881208003000403c40d58002035209dc00102dd04e6000829681830004060413780020592099c00107c502560008094824300041e5411f800209fa075c00101d5046e0008512821f0004115410b800218e207dc00105d103d6000834481db00043ec40e580021f22071c0010f79033e0008564818f00046e740238002008a024c049139619844e24063862e018a05fccdd1b0502a614f820a813b29fc620408d801a1e7a03dc0810f7d01e609e81b51b9e05e46bc407786361002016cd531939007e121824108e5004e00f8013005901d607e80ff0c49018e097817480b712c416b829480ab1a640c1404987a63a6c33083ef126100fe197800e807701bc6df8b0c807335143748d1a8053231c17088b2804b2b2c76382268043148c01d85ca801f003c00ac00d0761003e00782a9001a079435d80210ad60a9c3098381077e005419e87c100f605a200ac613001e15ac154800d03ca1aec0108381077e0e9c07181d707761f641d0843c801f121c309833502ee0034071826d1a3e14242bc80c1074e080c0de853906e2113a006c03904620024228802519e601246968029002e003c02d8363007e0e943a3800d061e101c08e8075002a2f445e78151063d00fe012803f009100e6012835f009211440078e331a2e00241b1805b19e634b446f800d0052005c0788da307820f1c1d28187055a04741178038809300a401284d280730aec0b5889e805300241058017001e0d8c012835f08a233cc0148b8917ae312461e8c4517b611942228349084a1b1c36886770cea379c14881ae80530024105805b004a1c74004820b00b61144012802900720122014c00908a20094679820b001e038c02d805500521f8c0d8402988a20024012820b001e038c02d8cf300aa005c1b1847b04c20ea45658d2d168200a46e88df30dc900a61058945015212cc0878273087e046c01485b312a5003e02d8451004a33cc004847b002e018c696800f00f2082a01fc0ab0bed003e0048451004a33cc0318d2d002e016c281847b01a601e403b800f1482286c01f8a60801f034c046800f031a124a007c08d092637fc2ec800f14a1023651b88f91486283c51080310e6a380a03bc47b004a016c00b800908a233cc0318d2d00f20b44281809d1af60edc03b8a6b01190276066847b004a016c00b800908a233cc0318d2d00f2034c281809d076e1dbc24985d9001e224204ec1ef080a002423d802500b6005c2288cf300c634b403c80d30a060e041b3814d011a124c2ec800f004a241402d82be811b23dc13e8a3880f3108c1f488590c1202fc05287d51a9e04da03bc8fb07d2291c13e8a4080c7009402d806308a20714024406385a2016c01280090a0611ec10583f5120e182c19386bd0d7e1d2c39b84df0bb2131c2ae8a4c80b700041b18451004a33cc004842f00b601dc03186890d9200e41524063804a016c68782310012018c00b820f08f601e410583390c32033434f8453050216cc10c4079800200942178451091211a403b84d306c60d7c228846102660e94152407780b6018c00b809303820b2202dc02508a21224217820f000233cc004830719ca063c0bc84fd0dca0094004847b09a6082c066805b050101d65e983931869018e01282ff1a1d015620b8ab103a50126012800908a2060c3a3402d83ba0d1a015c30b03e900a608f8245171d0096012802d0052147c3a94025809200b42b68055001201d419a818f004a10cc23d802b019a018c090805a80c71a7c1238d3b0e76081c176814312d5016e34f8a5c80930024000856d009215b402a800900ea0cd40bb818f004a10cc2b3845108f610a41df8dbb1c3600042bf805b0f4a018a016c51f0012082c2b6805500ea0cd40bc8177004a10cc0008029190a159c228847b090a005c23c8517009236ec561802d080e0e9400381f507d60f14040835d043601dc03c808d049d01e620288a706de0dcc29a87d5136100b62b6856700120154000848500920efc28b820b00ea0cd40bb843308a200b41d788a7023a0d8c006402d804a00a40048055000210cc03a856d066a05dc242801708f2145c0248567077e36ec5618079013a2fc461a8be304720adc016876513b62adc440409d81b2002460d800908a20ebc4538363083101e6561800908a201dc60d83af0312229c294839501be250a03bc1c70bcd01d60f881ef001200042b3856d00920efc1c04063832e016c45589191db223ca02dc1391a75015601282108057159c0048e1a805300242b38025090a399468084f50fb2147c10885670012399427a856d00520a240bc8187066a0bbc11640298ace15b4004837b05de0cd40bb8dba804b009401480090ace06fc107848503ee09bc04c809b012619340118053034e09a2014c025005200ac00b84f5035607d2015c009002e159c142820904f207d2014c02503de12140f8838103ee09bc2b3856d001211441fb83bf041208fa012c1f704de00240128555005100961b1802480530b540be402588a207dc13784850ada009410482791a7214040be81ed003616641d18d39090a3484029851f0752001c213809b04690096004820f08a2159c0fb826f090a00a42b6851f08f21f2416a828f15861e4c1df800d030e016c02a80630056)))) (q (q (ReplayFast.packedGroup 6 0x21cc00086030fa2265c038830d061626bc491803b0b0e0bdc1f98de3025e12b438287070d561d044d18e150b6e00e4274809280e3005c0668873000201c40508367134622e41e8841a80e3006c4cb8017019a21cc000854d12460c4432c800707020d9c4d180a5098e00e420d838707de10440d689a700f225a2000c071013601c44d48017008a02ec4d78873019a0e041b389a300f6106c1f685e50002269a038c0cd10e61f4445c8071132e02ec4d789230c5e26a401dc12f0bfa0fcc32c803a817704e40224071808a02ec0388195135d01c605d8071018b26a42d08873019a345470e89a306ce106c1cd85e480e3033443989a90bfa02ec1e989231bc60fcc382870b0dce31b439b89a3007238145358aaf1b6201c425686df0c3a2a7205dc9a7135203344d184c710e6029445c81990c1202ec49183ef14d61dac6d383888177033443989a3002e011417189af07da01ea05cc2831c1902b6179818a814f098c5d5801a80b3148c02c409986a2006a047cde30e0e1d0465787050d560fcc2c382dd0cb22d640918cd50036084c06c850305fe099203ac13d1b1605e46bc80c680cb0a7422c401b90da006c108807500ca262203ac0750392261c06689830f8e22cc1e8807280eb006c4b140658036258c4c180cd00ca0c143e388b30136133403983cd17fa023c1e8897f06b63a9c4c34065923a260c0d080cd0992028c18d83f31bc601bc55b81fb105e1c143888085010612ac65987c700ca1d6403a88b2807700ec06d82bc80d70c6c70687490e121c140bd874b18e5006e1078099027201ac4c1801b13020fb44c4401b80362b941de897d01320004066898303423a2c6ab86c10dd603344c1801701420d9c6a280ba8133260c4be8987072e22ca03cc07919b5006e4c1801b131101ae06689831a361c44361820f12fa067c2d78983019a083c4be8b5b05a2346c38886c30132067c14683bd15ba027c740806a813f33640068d1e8133260c0668d1b0e221b0c107897d16b6067c168818b0b5d025e04b8d748077346c3838caf034200ec06e8122812f14bc18c8d1b0e0e1d04384874b0d4a194c382860907a20a6430d8127081205146b784e90172018423f81bb0cfe19f432787310d36039c285821f02f616e2049c4ab0122182433486670c6a1b8c0498df10f7e027c1b640939a361c2c63687050dce06840428e5d155e2d2464e409188fa1314713408b8b2a2222044c5951b46076203dc0a50c1201ea03cc1670a42047a029c18700a60a22037c4c90d45018e0408149046a074403b400394fe000a02cc3030b9501460ef879280871974097815500c5009e3048e090e161cdc63687050d5632cc388813107de068418d84c9014604841358cc71bde07ec7148ddf0086117c0378085087601d4013404b812e024406a4023924624ac51281430059007e26589b4803725f4265891c800f07bc04c804b002e062c2e58da301d2001c15982af041e18440778331003602b4049811a80370acc107800d00b20d92003c0930316012c00b8da301d2172c16681e90036001c00f80230b5e03bc6da4023880e1c94124824f02a2247200fc5a3003e0a4c203891d049e0544392400794d203e400380c5050e1d8200dc0170b96140c0748da301e2062c32680450226034414981590036008c028801f018a042c105405193060354354897e8037033400d8007068e007c20388b312c61f1c4368983023a01ca025c0170b960034728849100a2012c2e585210a2203c403c8611045d01ae02482d301ed00ce10882010057026c015402f95ba0842001c00306c60562001c1590d3a005c6168003005e2e8c0198407029e30a2019c15900061a7400b8c2d005e2e8c61481531826079c5f0848f18ce07cc33585ad07e232043778c2f13ce0ad41d28af3184a0e645f7402f83d207bc5f08c1306fa308c61480330b66101c19683530fda029c6128bef056a0f4c0658acb09fe124469683a2800705640178ba303de304c0f48be1002e30b434e8c2b1852000c5f7849117a2117c1be8c13185a30a42d98c23067600cc2e687ed19ce101c39782b509c62bcc33a824d0d4100be614816d03ce304c00b8c2d0b6600bc34e8c2b18ce022433986710cde18f435a872b01160ed403584d71c320bac173824906b208dc15a840715e62fba0b6c02f002e30b45f08aa70c7a19cc2e8415994fe2dea039c4c901460c6c0d08d8902da11243a4816f0e0a1c4402f80611966331c3ac848f00de01d4039806504e101d621583ff159e01d433f4065814604bc09581fc804f123c037802700ca0d0c316863119021c4c18e8205045101ee01c836700f60e02050c09b070100ee1f98d1b0e0e1d0465787050d561c442ff83170b722d6409781590b0e1da404185b709d2087409083ff014200ea0bbc29b062905ce322840c81a307840684133884204ca0b8c533042d04ce214813282df1104422416d84ea3832067c53d019d059666587090e961a941e886050532040430d838f0f1a387a0b1c5fb0a5a0f3c12a839e82870174066832b1af63a2c36086bf0c8e1bac39b8163098e1e840a182470952081c23d809b0702352c1b241638596249445d83d1079a011400089b0828736c46a287a101021fc2016c0cd005a218c495892512460b046aa402d828626bc43f89b9005a35620a1c14310e6) (q (ReplayFast.packedGroup 6 0xe010802f05f60b4400e801b00020a6c6e580cd14b21b041668003006a21e4495899b01be010c08b820a806b008400e801b00020a6c10583d1036e0112017c021003a062c02282b3005e0f4401a402f803a006c01080010536062c15982cd12560b7c392402189360074010892b0392026402282670036037c6e58017019a083c00984c901de3b7c444899b0a06160416c84b5083e26f44c784550571008600b80ef09360724022801d01320f441838021055e00bc01fc0290073083c009402f802e03c46d183210b96140c06686090036372c06f84b5041e03340098455137621dc3ed80268053033443187ab00e5008600e804507a20264105401d8042083c00e40218002230401782d10042062c463802909961bdc44f4021805e00044608021118e00a426582c5113d0086022802f05a200044608855019a008400d82df00ca0b344e0402f9182033442a8001002e008c45d401d8026230400e878b019a215404588bf004e126c44f401d803a0bbc17f838c803b0334460802f0026231c42a878b003a0b1444f8de3011e191445b401d918e03344608609005e005c01c81a505fa026c05082f102d222fc0d988f106ce007201cc8c7019a21544608609005e1e2c44f86f307e605ca01ac0a9003500c601f800c805f06840ce88548047354475f86c101021bac6b88380802b0fc4018401392e2084443581a1019a1f0c00a891b00260114011801b005e25dc1f981251bfa0b9425680bf0b06024c01c896a805f22c400a891b019a1824045896f1c121c1c65783ef0046006c1ea80bd12cd008e00b802300b225da011c2310026011400a891b10d6068406683f3011e259c1108965012e22c200ac8b1034a004c0228ccb0e121d2c162801b013207544b28015093625da00ac01b00260114730896d07fa125a009c21100260c1445887c10029004e10881c9002625da00ac21112de21ac0cc801512ce008c0e48976804704d42c78017019a18241f68ea506ce023c050891a802b02b44bb823d0027005c43580cd12360fcc03d896a801b003400a802300260c2c284801b05f2079c0ae815f02c20f840a3801703d6038c07983a7041a06a43b38069009a088c0704023802600540068485090e005c04f850903ce0d7c017821100463a9c2ee81870c91008e00b8487001a0054009809f03ce00bc069800103de14241688485004603b406085f906561b0435f86b70e6e0e0400680c10bf2142407d800105a211ec1b383a7074200d40248d7a806b00d4066800712aa357c527403594a622740a68a628047005c011402f8a12184c09d826d004710c42538371168a0e9a009c00f0422004c1008485090e005c0118013001e084400b80348047027c006850906fa029c2538e6e8027003c04f800d0a1200bc1af83630026062c00b8047004500be108802f030237b2011c21103ee008c3178159183e304c60a8bcf088a041a011c0010bd612c402d82c10996008a023c00d001e084424284870a7e014c02a80511cdd004e0238015001e0844006809f0a123a0400980a701920234113853f01e61932023c00f0422005c04d80348027004c10840419a8a26d200cc20f12ed0046008801900020c2438886c30c1a06c4696828d04f50046008808d0002068c008847b019a00642d7849309860b34687801700ea026c1d8807d03ca03cc1a382108033005c29e80190022012c1c0846106be0e741e380ed06ea03d200cc0011b223a2c14682d11a5a0eac1474011808e019c008801906b6044406784430081019e03380750081019e108810d08ba02540098137021e19240b54047842234b457f8e171d9a0d6c04a8137044a01441598c9701da1174017403b87860e6c01d846d008e0d7c57f40478a02010602283d1008100ee1e1839b000200ec02283d110aa22ec052804115fe0d3c1eb8559195901060008747059a06cc18a403b842200ec280871719ea070c1b2817f02f235e4033403b83220f0c1cd800115fe0d3c00b82c50142006c1b3803b036600a46bd403b8c1a0a6c0bb827b070a0b2a018c5851b0233541c58503075900be73f8210800f131c63a4001935200bc0008007135e0fcc1f68923134e0b140628738800f000401782d1000e0b344914001819a21cc00083670072268a000c0011246005c0504001805e051c000862f0e3e030a000c0cd10e6000401782d100e2024459b89a71a361c2c39b87d10062175c2c285890b1a0aac19f882e806303344398001005e0b440388091166e269c3e8848b1a361c2c39b8c6d0e121a940d086030b36330c1c589a3014a131c1c480311b6232741b58369069e011c23f808500820b3c31689a51b1e2d245468277131900be066887300760844044899703b600bc4d380af1a361c1c65780791246297c0408234815f00ec0448997005e269c10883ef07da248c31089ae811300ec03c892301120fcc00389ae81130334000860310e601e4491812f062e06843e88d1b057a3524382870b010a020c6368089193a268a044c0af07fe045405b862280f300ec000854d058a16bc1598724800f005c000854d10e603341f789a7000e0e044d1836708360224208407183a2000443980cd03b625a405c83d1117100ee0668873034200043e8803b05f20bd417d8923003626bc6fe83f3024a12b405f85831346024c01c403b819a) (ReplayFast.packedGroup 5 0x1fbc000820f05de004c23a80270bc60d2c4e54007828e00746e58001000603340038879040e378c047870710e232bc10782ef00260c6c2648d3b1a7a002c00a801b02b637940368087187d0056110886f02ca0114008c2a90075002e06684ad0956378c38287750bfa0b942d5801b0586088422d886f02ca14cc20e4007819a17f40a3801d1b96000400180070fc2004400984c90146007c011800b138a1614015899b05de00543158221131e040403180d6802b03346e587e10b0a00ac05184c9063617f412f8083010a005401686570e661d5c0ab84df1c5233543b1811908b612ac2a784e5083900b605184c9063632cc37d83ff198e0f7407e849503f900566e580cd0166196c320864301b21bec3a080148057028c264831b0bfa0b7401680b30c82190c65986ab082a0ffc3a081ff01fe00ca005c0a306361f846e580cd0056266c2a0802d0166190400583fe805b0b7405184c9063617f402f802d0d261abc3ae804f03fe00ce3b181cc805b19740ba8115024500ae05180cd0992372c1778b3703a2002c03b402381461f8400e8dcb00020334098812b025a04bc4e2899b05de2cdc01a86931966191c39980b1016638a4042805f0c2e0c8a00fc0a3019a13240a38dcb002e01244da800b003e04bc0a5899b01620bbc3208b37196600d200fc0a30636155c6a780d680170404081800b131d00461078000801737144de4007819a023c01c8de30e161cdc636870519660fcc2fe84c900de07ec6f780a3198e38a40ff843b08be24d434286790c3a2b3c24182990a5e0f440354001803a00040cd8003019a004400589d110f224ac5a886c10d7e191c3758737003e2abc64e8da7000d002e000800b051a0a6c150801b00760112005c0010336033452c86c10e1a008c22c8d1b072e0f34024813f008a0e9c0998e1d0a3e143c07280c3005a0c44076845700c2002c04e4023800203340cd860b040e1032008c0170002000c066802305a2004443c807f04a2026c015819f0d7232cc01a81f48057005c14680330bd500460118003003a0334020802b079a0b14008801b006e2662015c00300461d14000801d072e011404d82d1002e066c066860b1b22103c146829b00b61c1400d8cb3005614fc0e88cc7002606fc10081dd01d60f62020c02305a2005c04d8477042100ce01987e280470334000801d0336355c36086eb00463a2c00b80a106ce0102011c01d019a00040cd8d570d821bac00b80a106ce01041e6801110ee008c4d84041819a010443c403b801a2a1201ac1d103b6331c009401180760042017c92b02ca247a001c71f000500863e580728007008400181390565))) (q (ReplayFast.packedGroup 4 0x7402283d1002a0264157820a802b0074022800700020bfc162802e8027002c003801d0002083c0098015008a0f4411e8028802b00040088001041e004c177800b019a00142fe8007003a372c001801510c61eac0b982590091005611e80008017033400285fd000e0074000800312560694182800b0602184c10784330062358c00d8013051a263c18d84c9020205c41fe80cd002613244c7801b0a9a1f842fe80171336150402b82db042a042404e89bd004a2fec5e684ab095a06e420e400b8002001c495800500060074022800b047a083c2a082c5019a004c264899b062e006c0b184971379002e0018001000e24ac0d282c507fa0412002c00b0002001c0018931034a08f44d08317000a04a4722400b8006001c49883050001001600189d1003a0004002800b0089001600180cd13a218240038931003a372c000800f1ac60fec4ca828d0202005402e80050e9a178c1b08ea6802b21fc0668365069e26e40528471155d002e066887f0fde0f440398018800f000c00e8147000e002c4d08317025e0054001800713a221fc0668d1b0e22002c4d0812f0fde00746e58001003201cc090811703f50056066887f13a218246e580491372029464489c3027e336c1ab8c8b01562654072842b008a1c44665400b8006001c43f80cd13a2) (q (ReplayFast.packedGroup 2 0x7401c80170012007c48f4009803600641e680cd03ee005c00f8863007a24844938215004a0504492800f004211ec006800914d6336c02440218c260cbc19b400f8a9a003c5e68bf5013a06e405a401f860a1f04182809b0591006606685fd005210cc1468019020208ec1944019819a008443740158016) (ReplayFast.packedGroup 1 0x2005c00f800b003a00040038003000a01141e8803e800b184c153853f001a15f2001c001002a004400a80130016001400380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20165 : (runProg 6 (evenMask 217) (s20165,get4 s20165 0) p20165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h76 h82 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s20165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4418,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1156 88),(R Z5574 u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7591 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨Z247,(R Z4814 u72 72),Z247,Z247⟩,⟨Z1377,(R Z5990 u98 98),Z1377,Z1377⟩,(R (R Z2670 u20 20) u36 36),Z3506⟩,⟨⟨(R u15 Z518 15),(R (R Z5030 u76 76) u103 103),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1538,(R Z6412 u98 98),Z1538,Z1538⟩,Z2961,Z3742⟩,⟨⟨(R u79 Z748 79),(R (R Z5230 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6823,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,Z3124,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4538 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1262,(R Z5650 u120 120),Z1262,Z1262⟩,⟨(R u113 Z2526 113),Z7642,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3323⟩,⟨⟨(R u15 Z305 15),(R Z4909 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1413,Z6068,Z1413,Z1413⟩,(R u113 Z2743 113),Z3572⟩,⟨⟨Z585,(R (R Z5061 u20 20) u84 84),Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6492,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u106 Z3008 106),Z3797⟩,⟨⟨(R u15 Z767 15),(R (R Z5257 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2115 106),Z6971,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3166 127),(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4698 u120 120),Z88,Z88⟩,⟨(R u18 Z1299 18),(R (R Z5747 u112 112) u120 120),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7694 u98 98),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3392⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z6168,Z1470,Z1470⟩,(R u102 (R u86 Z2799 86) 102),Z3618⟩,⟨⟨(R u79 Z658 79),Z5127,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6558 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3056 127),Z3847⟩,⟨⟨Z961,(R (R Z5301 u20 20) u84 84),Z961,Z961⟩,⟨(R Z2236 u108 108),(R Z7118 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3216,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨Z152,(R (R Z4749 u72 72) u76 76),Z152,Z152⟩,⟨(R Z1335 u82 82),(R (R Z5869 u112 112) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u49 Z2608 49),(R Z7768 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3460⟩,⟨⟨(R Z481 u42 42),(R Z4978 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1513,Z6286,Z1513,Z1513⟩,(R (R Z2885 u24 24) u40 40),Z3666⟩,⟨⟨Z714,Z5192,Z714,Z714⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6672,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3095,Z3880⟩,⟨⟨(R u86 Z1057 86),(R Z5504 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2340,(R Z7424 u98 98),Z2340,Z2340⟩,(R u127 Z3250 127),(R (R (R Z4239 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4456 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1162 88),(R Z5583 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2476 u40 40),(R Z7607 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4836 u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1392,Z6008,Z1392,Z1392⟩,(R (R Z2695 u84 84) u120 120),Z3522⟩,⟨⟨(R u15 Z531 15),(R Z5045 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1542,Z6428,Z1542,Z1542⟩,(R Z2989 u42 42),Z3760⟩,⟨⟨(R u79 Z753 79),(R (R Z5234 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2002 u40 40),(R Z6834 u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3136 63),(R (R (R Z4054 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4628 u103 103),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1283,Z5662,Z1283,Z1283⟩,⟨(R u113 Z2530 113),(R (R Z7648 u98 98) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327⟩,⟨⟨(R u79 Z340 79),(R (R Z4917 u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1433,Z6108,Z1433,Z1433⟩,Z2753,Z3579⟩,⟨⟨Z618,(R (R Z5068 u20 20) u84 84),Z618,Z618⟩,⟨Z1629,Z6512,Z1629,Z1629⟩,Z3018,Z3811⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5264 u20 20) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R Z6982 u98 98),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,Z3185,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4712 u112 112) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1305 18),(R Z5751 u120 120),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u49 Z2549 49),(R Z7725 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z4958 u76 76) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z6244,Z1495,Z1495⟩,(R u63 Z2815 63),Z3633⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6566 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3063 127),Z3858⟩,⟨⟨(R Z965 u84 84),(R (R Z5305 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2241,(R (R Z7133 u98 98) u110 110),Z2241,Z2241⟩,(R Z3227 u110 110),(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4767 u72 72),Z194,Z194⟩,⟨Z1341,Z5950,Z1341,Z1341⟩,(R u113 Z2622 113),Z3467⟩,⟨⟨(R Z485 u42 42),(R (R Z4987 u76 76) u112 112),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1525 u22 22),Z6300,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u49 Z2921 49),Z3684⟩,⟨⟨(R Z721 u110 110),(R (R Z5211 u20 20) u84 84),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1885,(R Z6700 u110 110),Z1885,Z1885⟩,Z3101,Z3886⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5520,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2345 u110 110),(R (R Z7448 u98 98) u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3254 127),(R (R (R Z4244 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4494,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5605 u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2509 49),(R Z7629 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u102 Z282 102),(R (R Z4881 u72 72) u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1397,Z6024,Z1397,Z1397⟩,(R u49 Z2712 49),Z3540⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1549,Z6448,Z1549,Z1549⟩,(R u106 Z2997 106),Z3764⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5244 u20 20) u84 84) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2099,(R Z6876 u108 108),Z2099,Z2099⟩,(R u127 Z3151 127),(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4646 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1288,(R Z5704 u112 112),Z1288,Z1288⟩,⟨(R u113 Z2534 113),(R (R Z7678 u108 108) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3353⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4922 u20 20) u76 76) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6130 u98 98),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2777 u22 22) u38 38),Z3596⟩,⟨⟨(R u15 Z622 15),(R (R Z5072 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),(R Z6536 u98 98),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u63 Z3030 63),Z3823⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R Z5286 u20 20) u84 84) u103 103),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R Z6996 u98 98) u108 108),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,Z3196,Z4146⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4726 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R (R Z5833 u103 103) u112 112),Z1317,Z1317⟩,⟨(R u113 Z2569 113),(R (R Z7743 u98 98) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3420⟩,⟨⟨(R u65 Z449 65),(R Z4966 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z6252,Z1500,Z1500⟩,(R u127 Z2850 127),Z3641⟩,⟨⟨Z690,Z5146,Z690,Z690⟩,⟨Z1782,(R Z6588 u110 110),Z1782,Z1782⟩,Z3079,Z3864⟩,⟨⟨Z1023,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1023,Z1023⟩,⟨Z2261,(R Z7333 u98 98),Z2261,Z2261⟩,(R u63 Z3233 63),(R (R Z4211 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4772 u20 20) u72 72) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1361,Z5968,Z1361,Z1361⟩,(R u113 Z2633 113),Z3493⟩,⟨⟨Z502,(R Z4997 u76 76),Z502,Z502⟩,⟨Z1529,Z6320,Z1529,Z1529⟩,(R u113 Z2943 113),Z3699⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5218 u20 20) u84 84) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),Z6746,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3112,(R Z3978 u72 72)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z5531,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2358,(R Z7574 u110 110),Z2358,Z2358⟩,(R u127 Z3258 127),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1242,(R Z5643 u112 112),Z1242,Z1242⟩,⟨(R u49 Z2515 49),(R Z7638 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4897 u72 72),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1404,Z6052,Z1404,Z1404⟩,(R u113 Z2731 113),Z3557⟩,⟨⟨Z576,(R (R Z5055 u76 76) u120 120),Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6472,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3004,Z3773⟩,⟨⟨(R u15 Z763 15),(R (R Z5252 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2108 u42 42),Z6959,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3162 127),(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1294,(R Z5730 u103 103),Z1294,Z1294⟩,⟨(R u113 Z2540 113),(R Z7689 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3373⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,Z6148,Z1455,Z1455⟩,(R u86 Z2788 86),Z3614⟩,⟨⟨(R u79 Z646 79),(R Z5111 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6548 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3045 127),Z3830⟩,⟨⟨Z935,(R (R (R Z5291 u20 20) u84 84) u103 103),Z935,Z935⟩,⟨Z2198,Z7107,Z2198,Z2198⟩,Z3201,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4738 u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1326,(R Z5860 u120 120),Z1326,Z1326⟩,⟨(R u49 Z2595 49),(R (R (R Z7759 u98 98) u108 108) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3452⟩,⟨⟨Z459,(R Z4974 u76 76),Z459,Z459⟩,⟨Z1506,Z6272,Z1506,Z1506⟩,(R Z2880 u40 40),Z3649⟩,⟨⟨Z695,(R Z5184 u120 120),Z695,Z695⟩,⟨(R u100 Z1799 100),(R Z6616 u110 110),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3091,Z3874⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5418,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2304,Z7351,Z2304,Z2304⟩,(R u63 Z3241 63),(R (R Z4230 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z4780 u20 20) u72 72) u84 84) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z5980,Z1369,Z1369⟩,Z2645,Z3500⟩,⟨⟨(R Z506 u76 76),(R (R Z5008 u76 76) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u86 Z1534 86),Z6348,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2953 113),Z3724⟩,⟨⟨(R u79 Z743 79),(R (R Z5222 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1923 u103 103),Z6818,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R Z3120 u108 108),(R Z4002 u72 72)⟩,⟨⟨Z1141,Z5540,Z1141,Z1141⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7584 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3264,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),Z5576,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7592 u98 98) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z249,(R Z4820 u72 72),Z249,Z249⟩,⟨Z1388,(R Z5992 u98 98),Z1388,Z1388⟩,(R (R Z2671 u20 20) u36 36),Z3517⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1539,Z6416,Z1539,Z1539⟩,Z2965,Z3756⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5231 u20 20) u84 84) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,(R Z6825 u110 110),Z1990,Z1990⟩,(R u63 Z3125 63),(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4542 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1265,(R Z5659 u112 112),Z1265,Z1265⟩,⟨(R u113 Z2527 113),(R Z7644 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3324⟩,⟨⟨(R u15 Z308 15),(R Z4910 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1421,Z6092,Z1421,Z1421⟩,(R u113 Z2744 113),Z3574⟩,⟨⟨Z586,(R (R Z5062 u20 20) u84 84),Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6494 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u106 Z3010 106),Z3799⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5260 u20 20) u84 84) u103 103),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,(R Z6972 u98 98),Z2135,Z2135⟩,Z3175,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4704,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1302 18),(R Z5748 u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u49 Z2546 49),(R Z7696 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3393⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,Z6234,Z1471,Z1471⟩,Z2806,Z3619⟩,⟨⟨(R u79 Z660 79),(R Z5134 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6560 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3057 127),Z3848⟩,⟨⟨Z962,(R (R Z5302 u20 20) u84 84),Z962,Z962⟩,⟨(R Z2237 u108 108),(R Z7123 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3221,(R (R Z4195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4751 u20 20) u72 72) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1336 u82 82),(R (R Z5870 u112 112) u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u49 Z2609 49),Z3463⟩,⟨⟨(R Z482 u42 42),(R Z4980 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1516,Z6288,Z1516,Z1516⟩,Z2912,Z3668⟩,⟨⟨Z718,(R (R Z5208 u20 20) u84 84),Z718,Z718⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6676 u108 108) u110 110),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3096,Z3881⟩,⟨⟨(R u86 Z1058 86),Z5509,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2342 u110 110),(R Z7430 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3251 127),(R (R (R Z4240 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4458 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1165 88),(R Z5585 u120 120),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2477,(R Z7618 u108 108),Z2477,Z2477⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4855 u72 72) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,(R Z6012 u108 108),Z1393,Z1393⟩,Z2700,Z3524⟩,⟨⟨(R u79 Z550 79),(R (R Z5047 u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1543 86),(R Z6432 u108 108),(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R Z2990 u42 42),Z3761⟩,⟨⟨(R u79 Z755 79),(R (R Z5235 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R Z6835 u110 110),Z2083,Z2083⟩,(R u63 Z3137 63),(R (R (R Z4055 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4636 u103 103) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1285,Z5696,Z1285,Z1285⟩,⟨(R u113 Z2531 113),(R Z7649 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3328⟩,⟨⟨(R u79 Z343 79),(R (R Z4918 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6120,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2755,Z3589⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),Z6528,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3019 63),Z3813⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5265 u20 20) u84 84) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6991,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,Z3186,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4716 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1306 18),Z5752,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7726 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3412⟩,⟨⟨(R u65 Z441 65),(R Z4960 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z6246,Z1496,Z1496⟩,(R u63 Z2824 63),Z3635⟩,⟨⟨Z680,Z5143,Z680,Z680⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6568 u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z3068,Z3860⟩,⟨⟨(R Z966 u84 84),(R (R Z5306 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2248,(R Z7165 u108 108),Z2248,Z2248⟩,(R Z3228 u110 110),(R (R Z4203 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4769 u20 20) u72 72) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z5954,Z1343,Z1343⟩,(R u113 Z2623 113),Z3488⟩,⟨⟨Z491,(R (R Z4988 u76 76) u120 120),Z491,Z491⟩,⟨(R Z1526 u22 22),Z6304,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u49 Z2927 49),Z3686⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5214 u20 20) u84 84) u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1886,Z6712,Z1886,Z1886⟩,Z3106,Z3903⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z5521,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2347,(R Z7450 u98 98),Z2347,Z2347⟩,(R u127 Z3255 127),(R (R Z4247 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4498 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨(R u49 Z2510 49),(R Z7633 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4890 u72 72) u112 112),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1398,Z6028,Z1398,Z1398⟩,(R u49 Z2717 49),Z3542⟩,⟨⟨(R u79 Z557 79),(R (R Z5052 u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,(R Z6456 u98 98),Z1553,Z1553⟩,Z2998,Z3765⟩,⟨⟨(R u15 Z760 15),(R (R Z5245 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2102,Z6889,Z2102,Z2102⟩,(R u127 Z3152 127),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4676,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1290 18),(R Z5706 u120 120),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u113 Z2535 113),(R Z7681 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3357⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6132 u98 98),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R (R Z2778 u22 22) u38 38),Z3598⟩,⟨⟨(R u15 Z630 15),Z5103,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1650 88),(R Z6538 u98 98),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u63 Z3031 63),Z3826⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R (R Z5287 u20 20) u84 84) u103 103),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2189,(R (R Z6997 u98 98) u110 110),Z2189,Z2189⟩,Z3197,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4733 u72 72) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R (R Z5834 u103 103) u112 112),Z1318,Z1318⟩,⟨(R u113 Z2572 113),(R Z7745 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R u65 Z450 65),(R Z4968 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R Z6254 u98 98),Z1501,Z1501⟩,(R (R Z2855 u103 103) u120 120),Z3642⟩,⟨⟨Z691,Z5147,Z691,Z691⟩,⟨Z1783,Z6596,Z1783,Z1783⟩,Z3085,Z3866⟩,⟨⟨Z1037,(R (R (R Z5310 u20 20) u84 84) u120 120),Z1037,Z1037⟩,⟨Z2295,(R Z7339 u110 110),Z2295,Z2295⟩,(R u63 Z3234 63),(R (R Z4212 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4773 u20 20) u72 72) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1363,Z5970,Z1363,Z1363⟩,(R u113 Z2634 113),Z3495⟩,⟨⟨(R u106 Z503 106),(R (R Z4999 u76 76) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1530,Z6328,Z1530,Z1530⟩,(R u113 Z2946 113),Z3703⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5219 u20 20) u84 84) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1906 102),Z6767,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3115,(R (R (R Z3982 u20 20) u72 72) u84 84)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z5536,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2364,Z7577,Z2364,Z2364⟩,(R u127 Z3259 127),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R Z5647 u112 112) u120 120),Z1254,Z1254⟩,⟨(R u49 Z2518 49),(R Z7639 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3319⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4899 u72 72) u112 112),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1406,Z6056,Z1406,Z1406⟩,(R u113 Z2733 113),Z3559⟩,⟨⟨Z579,(R (R Z5058 u20 20) u84 84),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6474 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u106 Z3005 106),Z3774⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2110 106),Z6960,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3163 127),(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1296 18),(R Z5739 u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u49 Z2542 49),(R Z7691 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3375⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4929 u20 20) u76 76) u84 84) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z6152 u108 108),Z1464,Z1464⟩,(R u102 (R u86 Z2789 86) 102),Z3615⟩,⟨⟨(R u79 Z647 79),(R Z5112 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6552 u98 98) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3049 127),Z3831⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5298 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2212,(R Z7108 u98 98),Z2212,Z2212⟩,Z3203,(R Z4178 u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z4740 u72 72) u76 76),Z139,Z139⟩,⟨Z1327,(R (R Z5863 u112 112) u120 120),Z1327,Z1327⟩,⟨(R u49 Z2596 49),(R (R Z7761 u98 98) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3455⟩,⟨⟨Z460,(R (R Z4975 u76 76) u112 112),Z460,Z460⟩,⟨Z1507,(R Z6276 u108 108),Z1507,Z1507⟩,(R (R Z2882 u24 24) u40 40),Z3651⟩,⟨⟨Z697,(R (R Z5187 u112 112) u120 120),Z697,Z697⟩,⟨(R u100 Z1800 100),Z6628,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3092,Z3875⟩,⟨⟨(R u86 Z1051 86),Z5419,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2318,(R Z7365 u108 108),Z2318,Z2318⟩,(R u63 Z3247 63),(R (R Z4231 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z4781 u20 20) u72 72) u84 84) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,Z5981,Z1370,Z1370⟩,Z2647,Z3501⟩,⟨⟨Z512,(R (R Z5009 u76 76) u120 120),Z512,Z512⟩,⟨(R u86 Z1535 86),Z6404,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2955 113),Z3733⟩,⟨⟨(R u79 Z744 79),(R (R Z5223 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6819 u98 98),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R Z3121 u108 108),(R Z4006 u72 72)⟩,⟨⟨Z1142,Z5541,Z1142,Z1142⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7586,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3265 63),(R Z4406 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4446,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),(R Z5577 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2466,(R (R Z7593 u98 98) u110 110),Z2466,Z2466⟩,(R u63 Z3270 63)⟩,⟨⟨Z258,(R (R Z4822 u72 72) u112 112),Z258,Z258⟩,⟨Z1389,Z5996,Z1389,Z1389⟩,(R u100 Z2681 100),Z3519⟩,⟨⟨(R u15 Z524 15),(R (R Z5034 u76 76) u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1540 86),Z6418,(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2978,Z3758⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5232 u20 20) u84 84) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1998 u40 40),Z6827,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u63 Z3127 63),(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨Z35,Z4548,Z35,Z35⟩,⟨Z1268,(R Z5660 u120 120),Z1268,Z1268⟩,⟨(R u113 Z2528 113),(R Z7646 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3325⟩,⟨⟨(R u15 Z309 15),(R Z4915 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1424,Z6100,Z1424,Z1424⟩,(R u113 Z2745 113),Z3575⟩,⟨⟨Z588,(R (R (R Z5065 u20 20) u84 84) u103 103),Z588,Z588⟩,⟨Z1606,(R Z6496 u98 98),Z1606,Z1606⟩,(R u106 Z3011 106),Z3800⟩,⟨⟨(R u79 Z787 79),(R (R Z5262 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2172 106),(R Z6978 u110 110),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3177,(R (R Z4111 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1303 18),(R Z5749 u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u49 Z2547 49),(R Z7700 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,Z6236,Z1492,Z1492⟩,(R u63 Z2811 63),Z3620⟩,⟨⟨Z669,(R Z5135 u120 120),Z669,Z669⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6562 u98 98),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u127 Z3061 127),Z3849⟩,⟨⟨Z963,(R (R (R Z5303 u20 20) u84 84) u112 112),Z963,Z963⟩,⟨(R Z2238 u108 108),Z7127,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3224 u110 110),(R (R Z4198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4763 u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1339 u82 82),(R Z5872 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u49 Z2610 49),Z3464⟩,⟨⟨(R Z483 u42 42),(R (R Z4983 u76 76) u103 103),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1519,Z6290,Z1519,Z1519⟩,(R u49 Z2914 49),Z3670⟩,⟨⟨(R Z719 u110 110),(R (R Z5209 u20 20) u84 84),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6684 u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,Z3097,Z3883⟩,⟨⟨Z1075,Z5510,Z1075,Z1075⟩,⟨(R Z2343 u110 110),(R Z7434 u98 98),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3252 127),(R (R (R Z4242 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4464,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z5600 u103 103),Z1181,Z1181⟩,⟨(R Z2478 u40 40),(R (R Z7623 u108 108) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4857 u72 72),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,(R u49 Z2706 49),Z3525⟩,⟨⟨(R u79 Z551 79),(R Z5049 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1544 86),(R Z6436 u110 110),(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2992,Z3762⟩,⟨⟨(R u79 Z757 79),(R (R Z5236 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2095,(R (R Z6843 u98 98) u108 108),Z2095,Z2095⟩,(R u63 Z3138 63),(R (R (R Z4056 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4638 u103 103) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1286,Z5697,Z1286,Z1286⟩,⟨(R u113 Z2532 113),(R Z7650 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3351⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4919 u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1443 u76 76),Z6124,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2764,Z3593⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1631 u24 24),Z6532,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z3024 63),Z3816⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5266 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6993 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3194,Z4134⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4720 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1308 18),(R Z5826 u103 103),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7728 u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3417⟩,⟨⟨(R u65 Z446 65),(R (R Z4962 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z6248,Z1497,Z1497⟩,(R u63 Z2826 63),Z3637⟩,⟨⟨Z688,(R Z5144 u112 112),Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),Z6580,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3071,Z3861⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2249,Z7321,Z2249,Z2249⟩,(R Z3229 u110 110),(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4770 u20 20) u72 72) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,(R u113 Z2624 113),Z3489⟩,⟨⟨(R u106 Z492 106),(R Z4989 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1527,(R Z6310 u98 98),Z1527,Z1527⟩,(R u49 Z2932 49),Z3688⟩,⟨⟨(R Z723 u110 110),(R (R Z5216 u20 20) u84 84),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1894 u38 38),Z6719,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3108,(R (R Z3907 u20 20) u84 84)⟩,⟨⟨(R u86 Z1111 86),(R Z5528 u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2351,Z7567,Z2351,Z2351⟩,(R u127 Z3256 127),(R (R Z4250 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4500 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1236,(R Z5630 u103 103),Z1236,Z1236⟩,⟨(R u49 Z2511 49),Z7634,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u86 Z290 86),(R Z4892 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1400,Z6038,Z1400,Z1400⟩,(R u49 Z2719 49),Z3543⟩,⟨⟨Z567,(R (R Z5053 u76 76) u112 112),Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6460,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u106 Z3001 106),Z3767⟩,⟨⟨(R u15 Z761 15),(R (R Z5246 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2104 u42 42),(R Z6891 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3153 127),(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4680 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1291,Z5707,Z1291,Z1291⟩,⟨(R u113 Z2537 113),(R Z7683 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3359⟩,⟨⟨Z406,(R (R (R Z4924 u20 20) u76 76) u84 84),Z406,Z406⟩,⟨Z1447,Z6136,Z1447,Z1447⟩,(R (R Z2779 u22 22) u38 38),Z3602⟩,⟨⟨(R u15 Z634 15),Z5104,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,(R Z6540 u98 98),Z1655,Z1655⟩,(R u63 Z3036 63),Z3828⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R (R Z5288 u20 20) u84 84) u103 103) u112 112),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2191,(R Z6998 u98 98),Z2191,Z2191⟩,Z3199,Z4172⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4734 u20 20) u72 72) u76 76) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z5855,Z1321,Z1321⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7754 u98 98) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3437⟩,⟨⟨(R u65 Z452 65),(R (R Z4971 u76 76) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R Z6256 u98 98),Z1503,Z1503⟩,Z2860,Z3644⟩,⟨⟨Z692,(R (R Z5168 u103 103) u112 112),Z692,Z692⟩,⟨(R Z1788 u36 36),Z6600,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3086,Z3868⟩,⟨⟨Z1038,(R (R (R Z5311 u20 20) u84 84) u120 120),Z1038,Z1038⟩,⟨Z2300,(R Z7343 u98 98),Z2300,Z2300⟩,(R u63 Z3237 63),(R (R (R Z4222 u20 20) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R (R Z4776 u20 20) u72 72) u84 84) u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1364,Z5972,Z1364,Z1364⟩,(R u113 Z2635 113),Z3496⟩,⟨⟨(R u106 Z504 106),(R Z5001 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u86 Z1531 86),(R Z6336 u110 110),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u113 Z2947 113),Z3706⟩,⟨⟨(R u15 Z741 15),(R (R Z5220 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1907 102),Z6781,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z3118 u108 108),(R (R (R Z3983 u20 20) u72 72) u84 84)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),Z5537,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7578 u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3260 127),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4522 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1259 u17 17),(R Z5648 u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7640,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3320⟩,⟨⟨Z300,(R (R Z4900 u72 72) u112 112),Z300,Z300⟩,⟨Z1407,(R Z6062 u98 98),Z1407,Z1407⟩,(R u113 Z2738 113),Z3563⟩,⟨⟨Z580,(R (R Z5059 u20 20) u84 84),Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3006,Z3794⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5255 u20 20) u84 84) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2112 106),(R Z6961 u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3164 127),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4695 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1297 18),Z5742,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u49 Z2543 49),(R (R Z7692 u98 98) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3378⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1465,(R Z6156 u110 110),Z1465,Z1465⟩,(R u86 Z2797 86),Z3616⟩,⟨⟨(R u79 Z648 79),Z5114,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6554 u98 98) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3050 127),Z3832⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5299 u20 20) u84 84) u112 112),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2229,(R Z7114 u110 110),Z2229,Z2229⟩,Z3208,Z4182⟩⟩,⟨⟨⟨Z141,(R (R Z4745 u72 72) u76 76),Z141,Z141⟩,⟨Z1330,(R Z5864 u112 112),Z1330,Z1330⟩,⟨(R u49 Z2597 49),(R (R Z7762 u98 98) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨Z470,(R (R Z4976 u76 76) u120 120),Z470,Z470⟩,⟨Z1510,(R Z6280 u110 110),Z1510,Z1510⟩,(R (R Z2883 u24 24) u40 40),Z3661⟩,⟨⟨Z703,(R Z5189 u112 112),Z703,Z703⟩,⟨(R Z1817 u103 103),(R Z6660 u110 110),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3093,Z3878⟩,⟨⟨(R u86 Z1052 86),(R Z5495 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2319,(R Z7413 u98 98),Z2319,Z2319⟩,(R u127 Z3248 127),(R (R Z4234 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4782 u20 20) u72 72) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z5984,Z1371,Z1371⟩,Z2652,Z3503⟩,⟨⟨(R u15 Z513 15),(R Z5010 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1536,Z6408,Z1536,Z1536⟩,(R u113 Z2956 113),Z3735⟩,⟨⟨(R u79 Z746 79),(R (R Z5224 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6820,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R Z3122 u108 108),(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R Z1153 u24 24),(R Z5560 u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7587,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3266 63),(R Z4408 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4454 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1161 88),(R (R Z5581 u112 112) u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2475 u40 40),(R Z7596 u98 98),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4827 u72 72),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1390,Z6000,Z1390,Z1390⟩,(R u100 Z2687 100),Z3521⟩,⟨⟨(R u15 Z525 15),(R (R Z5044 u76 76) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u86 Z1541 86),Z6420,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R Z2986 u42 42),Z3759⟩,⟨⟨(R u79 Z751 79),(R (R Z5233 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2001 u40 40),(R Z6829 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3128 63),(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,Z5661,Z1282,Z1282⟩,⟨(R u113 Z2529 113),(R (R Z7647 u98 98) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3326⟩,⟨⟨(R u15 Z320 15),(R Z4916 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1427,Z6106,Z1427,Z1427⟩,Z2750,Z3578⟩,⟨⟨Z590,(R (R Z5067 u20 20) u84 84),Z590,Z590⟩,⟨(R Z1628 u24 24),Z6500,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3013,Z3810⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5263 u20 20) u84 84),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),Z6981,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,Z3182,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4710 u112 112) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R Z5750 u120 120),Z1304,Z1304⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7724 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3397⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z6242,Z1494,Z1494⟩,(R u63 Z2814 63),Z3632⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6564 u98 98),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u127 Z3062 127),Z3854⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5304 u20 20) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2240 u108 108),(R (R Z7132 u98 98) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3226 u110 110),(R (R Z4199 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4764 u72 72) u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1340 u82 82),(R Z5915 u98 98),(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R u113 Z2621 113),Z3465⟩,⟨⟨(R Z484 u42 42),(R Z4985 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1524 u22 22),Z6292,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u49 Z2920 49),Z3680⟩,⟨⟨(R Z720 u110 110),(R (R Z5210 u20 20) u84 84),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1871,(R Z6688 u108 108),Z1871,Z1871⟩,Z3099,Z3885⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z5519,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2344 u110 110),Z7436,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3253 127),(R (R (R Z4243 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4470,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5604 u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2479 u40 40),(R Z7626 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1395,Z6022,Z1395,Z1395⟩,(R u49 Z2707 49),Z3536⟩,⟨⟨(R u79 Z555 79),(R Z5050 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),Z6444,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u106 Z2994 106),Z3763⟩,⟨⟨Z758,(R (R (R Z5243 u20 20) u84 84) u112 112),Z758,Z758⟩,⟨Z2096,(R (R Z6874 u108 108) u110 110),Z2096,Z2096⟩,(R u63 Z3140 63),(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4644 u103 103),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1287,Z5701,Z1287,Z1287⟩,⟨(R u113 Z2533 113),(R Z7651 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3352⟩,⟨⟨Z354,(R Z4920 u76 76),Z354,Z354⟩,⟨(R (R Z1444 u76 76) u84 84),Z6128,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R Z2776 u22 22) u38 38),Z3595⟩,⟨⟨(R u15 Z621 15),(R (R Z5071 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1643 88),(R Z6534 u98 98),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u63 Z3025 63),Z3817⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R Z5267 u20 20) u84 84),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z6995 u98 98),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,Z3195,Z4142⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4722 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1311,(R (R Z5828 u103 103) u112 112),Z1311,Z1311⟩,⟨(R u113 Z2568 113),(R Z7729 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3418⟩,⟨⟨(R u65 Z447 65),(R Z4964 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z6250,Z1499,Z1499⟩,(R u127 Z2847 127),Z3639⟩,⟨⟨Z689,(R Z5145 u120 120),Z689,Z689⟩,⟨Z1765,(R Z6584 u108 108),Z1765,Z1765⟩,Z3073,Z3863⟩,⟨⟨Z969,(R (R (R Z5308 u20 20) u84 84) u112 112),Z969,Z969⟩,⟨Z2252,Z7332,Z2252,Z2252⟩,(R u63 Z3232 63),(R (R Z4210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4771 u20 20) u72 72) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1356,Z5960,Z1356,Z1356⟩,(R u113 Z2632 113),Z3491⟩,⟨⟨(R u106 Z495 106),(R Z4991 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u86 Z1528 86),(R Z6312 u98 98),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 Z2940 113),Z3697⟩,⟨⟨(R u15 Z731 15),(R (R Z5217 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),Z6737,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3110,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5529 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2352,(R Z7568 u98 98),Z2352,Z2352⟩,(R u127 Z3257 127),(R (R Z4251 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4502 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1239,Z5641,Z1239,Z1239⟩,⟨(R u49 Z2514 49),Z7637,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨(R u102 Z291 102),(R (R Z4894 u72 72) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1401,Z6040,Z1401,Z1401⟩,(R u113 Z2727 113),Z3553⟩,⟨⟨Z574,(R (R Z5054 u76 76) u120 120),Z574,Z574⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6464,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u106 Z3003 106),Z3769⟩,⟨⟨(R u15 Z762 15),(R (R Z5247 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2107 u42 42),(R Z6936 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3154 127),(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4682 u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1293 18),(R (R Z5728 u103 103) u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u113 Z2538 113),(R Z7688 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3372⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1452,Z6140,Z1452,Z1452⟩,(R u102 Z2787 102),Z3613⟩,⟨⟨(R u79 Z645 79),Z5110,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6546 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3037 63),Z3829⟩,⟨⟨Z917,(R (R (R Z5290 u20 20) u84 84) u103 103),Z917,Z917⟩,⟨Z2197,(R Z7097 u98 98),Z2197,Z2197⟩,Z3200,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4737 u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1324,(R (R Z5857 u112 112) u120 120),Z1324,Z1324⟩,⟨Z2594,(R Z7756 u98 98),Z2594,Z2594⟩,Z3451⟩,⟨⟨Z455,(R Z4973 u76 76),Z455,Z455⟩,⟨Z1504,Z6264,Z1504,Z1504⟩,Z2870,Z3647⟩,⟨⟨Z694,Z5182,Z694,Z694⟩,⟨(R Z1789 u36 36),Z6608,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3088,Z3873⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5312 u20 20) u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2303,(R Z7348 u108 108),Z2303,Z2303⟩,(R u63 Z3238 63),(R (R (R Z4224 u20 20) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4778 u20 20) u72 72) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,Z5978,Z1366,Z1366⟩,(R u113 Z2636 113),Z3498⟩,⟨⟨(R u106 Z505 106),(R (R Z5004 u76 76) u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1533,Z6344,Z1533,Z1533⟩,(R u113 Z2952 113),Z3716⟩,⟨⟨(R u79 Z742 79),(R (R Z5221 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1917,Z6806,Z1917,Z1917⟩,Z3119,(R Z3994 u72 72)⟩,⟨⟨Z1129,(R Z5538 u112 112),Z1129,Z1129⟩,⟨Z2401,(R Z7583 u108 108),Z2401,Z2401⟩,(R u127 Z3263 127),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1260 u17 17),(R Z5649 u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u113 Z2525 113),Z7641,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1410,(R Z6064 u98 98),Z1410,Z1410⟩,(R u113 Z2739 113),Z3564⟩,⟨⟨Z581,(R (R Z5060 u20 20) u84 84),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6488,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u106 Z3007 106),Z3795⟩,⟨⟨(R u15 Z766 15),(R (R Z5256 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2113 106),(R Z6966 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3165 127),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4696 u112 112),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1298,(R Z5743 u112 112),Z1298,Z1298⟩,⟨(R u49 Z2544 49),(R (R Z7693 u98 98) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3380⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1467,Z6164,Z1467,Z1467⟩,(R u102 (R u86 Z2798 86) 102),Z3617⟩,⟨⟨(R u79 Z656 79),(R Z5123 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6556 u98 98) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3051 127),Z3842⟩,⟨⟨Z960,(R (R (R Z5300 u20 20) u84 84) u120 120),Z960,Z960⟩,⟨Z2230,Z7117,Z2230,Z2230⟩,Z3210,Z4188⟩⟩,⟨⟨⟨Z146,(R (R (R Z4747 u72 72) u76 76) u112 112),Z146,Z146⟩,⟨Z1333,(R Z5867 u120 120),Z1333,Z1333⟩,⟨(R u49 Z2598 49),(R (R Z7763 u98 98) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨Z471,(R Z4977 u76 76),Z471,Z471⟩,⟨Z1512,Z6284,Z1512,Z1512⟩,(R (R Z2884 u24 24) u40 40),Z3663⟩,⟨⟨Z709,(R Z5191 u120 120),Z709,Z709⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6668,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3094,Z3879⟩,⟨⟨(R u86 Z1053 86),Z5497,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2338,(R Z7418 u108 108),Z2338,Z2338⟩,(R u127 Z3249 127),(R (R (R Z4238 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z244,(R (R (R Z4783 u20 20) u72 72) u84 84),Z244,Z244⟩,⟨Z1376,Z5986,Z1376,Z1376⟩,Z2658,Z3505⟩,⟨⟨(R u15 Z517 15),(R Z5011 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1537 86),(R Z6410 u98 98),(R u86 Z1537 86),(R u86 Z1537 86)⟩,(R u113 Z2958 113),Z3739⟩,⟨⟨(R u79 Z747 79),(R (R Z5229 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6821,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R Z3123 u108 108),(R Z4026 u72 72)⟩,⟨⟨(R Z1154 u24 24),(R Z5573 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7589 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3267 63),(R Z4410 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20165 ok20165)
