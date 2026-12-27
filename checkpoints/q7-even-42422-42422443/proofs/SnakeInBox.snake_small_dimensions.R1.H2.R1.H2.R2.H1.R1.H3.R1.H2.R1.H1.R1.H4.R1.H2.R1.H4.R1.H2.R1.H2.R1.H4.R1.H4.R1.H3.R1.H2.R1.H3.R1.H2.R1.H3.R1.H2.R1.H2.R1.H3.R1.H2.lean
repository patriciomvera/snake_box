import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s33504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 7748515317645549535288) (lf 57349)) (node (lf 778255) (lf 16644595832) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 8043744299713359953998) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1098999268176199772) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83572548509830) (lf 3195211) (lf 9003074076237361938520) (lf 83572548509830)) (node (lf 860217) (lf 85772107743256) (lf 860217) (lf 860217)) (node (lf 1089988771729391762) (lf 828739303625916428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723052) (lf 7969885227341442498568) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 8043744272225569259548) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570648) (lf 1004418176765280294) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445950812216) (lf 8560262104693537964044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119309428007063) (lf 11543273516) (lf 119309428007063) (lf 119309428007063)) (node (lf 9224227823600260169882) (lf 117659958689846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 990899682979577924) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513900345131228) (lf 8560054953404329705510) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3359007) (lf 8560262128882793775160) (lf 1335435)) (node (lf 8191210140627507527822) (lf 1117010366271782998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810635) (lf 9298276025712291807322) (lf 1810635) (lf 1810635)) (node (lf 15906726059) (lf 7453115184498247565320) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8264961083723387158552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852466245) (lf 1044912086343999500) (lf 7852466245) (lf 7852466245)) (node (lf 7852679251) (lf 6124985642184786214924) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 1008895936393117712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 7896026213243641315372) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1004411579963850794) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956054201) (lf 8707610881700160389140) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7969822190145161560200) (lf 963877534318641198) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2072733) (lf 138550948364346) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 1004423676470984774) (lf 1990891) (lf 1990891)) (node (lf 2056415) (lf 9002893904764476096550) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 9002956971651933814852) (lf 10000343173)) (node (lf 10805780625) (lf 8264825971336519286800) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 860280996443275272) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 8707529810309797806088) (lf 16980484331) (lf 16980484331))) (node (node (lf 6346382602072256233604) (lf 3211625) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 9150548914451132366872) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 1004410478975811604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 7969741114352389636108) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 963859940656201752) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 119858310889516) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861148) (lf 1062972119552196658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 9002839851673342902292) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1080971125167358006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253865320480) (lf 8043744292016778559552) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 958565) (lf 1062972121162809418) (lf 958565) (lf 958565)) (node (lf 8657969249) (lf 8560118005998136262698) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8560280153176907939914) (lf 13355835527)) (node (lf 56628540137479) (lf 8043645186436697161744) (lf 56628540137479) (lf 56628540137479)) (node (lf 16174932113) (lf 1004423672310235144) (lf 16174932113) (lf 16174932113)) (node (lf 16175194347) (lf 8707628889501600137224) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953428113) (lf 7084333436405832597532) (lf 12953428113) (lf 12953428113)) (node (lf 5973401625) (lf 1062972117538930708) (lf 5973401625) (lf 5973401625)) (node (lf 16712130803) (lf 8117396131735627300876) (lf 16712130803) (lf 16712130803))) (node (node (lf 48929945346069) (lf 927831143905607708) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184537) (lf 7084387489496965791790) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 1044940129259290680) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227553884) (lf 9002956945263654748180) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813389) (lf 1080969474624847936) (lf 10805813389) (lf 10805813389)) (node (lf 15369543813) (lf 138552290541646) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 1004423677678944344) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 8707836073776157229098) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8707746009480191049784) (lf 155659)) (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 9298167932724164952142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033582820) (lf 1062977062656868447) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033271307) (lf 3342667) (lf 9003074085033454960744) (lf 5033271307)) (node (lf 32438747504683) (lf 9297861658262689251352) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973368901) (lf 1004410478438940684) (lf 5973368901) (lf 5973368901)) (node (lf 16175194345) (lf 8117513223126915891208) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 734172510832263184) (lf 3422724115) (lf 3422724115)) (node (lf 1515699) (lf 9298140883638609985564) (lf 1515699) (lf 1515699)) (node (lf 67626206978123) (lf 990883183862710310) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 8707854071681992327180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715094446217) (lf 963864889196724268) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123835) (lf 138550679928886) (lf 16980123835) (lf 16980123835)) (node (lf 942187) (lf 1044942872669577284) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 9002812839971183280166) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8707854095871248138296) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 15906463941) (lf 9298276037806919712880) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 8559919828922833928200) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315234859) (lf 8265006119719660945432) (lf 7315234859) (lf 7315234859)) (node (lf 6241689621) (lf 1099000914021089292) (lf 6241689621) (lf 6241689621)) (node (lf 16577896691) (lf 7453151215494289850380) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 1116999919636250640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 8264979109117012951084) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812229816) (lf 7969759133148945661972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107127827) (lf 837769597188259894) (lf 6107127827) (lf 6107127827)) (node (lf 532543) (lf 9298167921729048674362) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 8560262118987189125158) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 9002983993249698086980) (lf 13221666949)) (node (lf 15100813457) (lf 8855139796094808195088) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339913230) (lf 828737104602660872) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177901) (lf 7231871349203642138632) (lf 16175177901) (lf 16175177901))) (node (node (lf 3154255887) (lf 3342701) (lf 3154255887) (lf 3154255887)) (node (lf 11745452175) (lf 8855446045267516456984) (lf 11745452175) (lf 11745452175)) (node (lf 119311441649815) (lf 1004413777510744084) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114419) (lf 6789167508031340363788) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838921751) (lf 1116982327987077144) (lf 5838921751) (lf 5838921751)) (node (lf 8120705081) (lf 138550008840236) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 882806688410271800) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 10477894764999764770828) (lf 13087752250) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2105537) (lf 8265123235300205346880) (lf 2105537) (lf 2105537)) (node (lf 15638241477) (lf 1004421478253002834) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 7969876238833885413418) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 8117540285406610391122) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 123154966773776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079569) (lf 1062954524547579912) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 7748461248061741924360) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 105564794618000) (lf 8043645193033766928412) (lf 105564794618000) (lf 105564794618000)) (node (lf 8120967257) (lf 1004396186532397094) (lf 8120967257) (lf 8120967257)) (node (lf 16577880279) (lf 7748515293456293724172) (lf 16577880279) (lf 16577880279))) (node (node (lf 48930482233353) (lf 1008895937198424092) (lf 48930482233353) (lf 48930482233353)) (node (lf 67623924949035) (lf 9298023799943902789678) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 1099000916973879352) (lf 1843297) (lf 1843297)) (node (lf 139105067245789) (lf 9002983966861419020308) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345237) (lf 1135012667535679552) (lf 14832345237) (lf 14832345237)) (node (lf 12027664488512300269574) (lf 136353804124246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1062972122102333528) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 9003001993354556440618) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 8117477220718175928376) (lf 1204357)) (node (lf 1269903) (lf 1080977171206242382) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 9298140915524447191126) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 1099005867393450088) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380184383498) (lf 7600833261072361553944) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7852499027) (lf 945832893937762316) (lf 7852499027) (lf 7852499027)) (node (lf 16175177961) (lf 8707836055084459556872) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 10403094675) (lf 10403094675)) (node (lf 2007219) (lf 6715398563727063498796) (lf 2007219) (lf 2007219)) (node (lf 121510733439179) (lf 1062972118746890278) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 9003074034455920082956) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 119307817394313) (lf 1080958479508570156) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581229) (lf 105565599039546) (lf 1581229) (lf 1581229)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 7969822193439333613606) (lf 909407) (lf 909407)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 9003074058645175894072) (lf 4630585349)) (node (lf 6509830169) (lf 1135030262339436640) (lf 6509830169) (lf 6509830169)) (node (lf 1613965) (lf 860264503768612872) (lf 1613965) (lf 1613965)) (node (lf 68727060930667) (lf 6272559592575707807752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234445) (lf 123155503644696) (lf 11611234445) (lf 11611234445)) (node (lf 12544308438262711205908) (lf 1004396185324437524) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577880243) (lf 8559955859918876213260) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 878296495538143256) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 882810542271004722) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 7231925398996240449556) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 13087719478) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 123158187999296) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 945866978798223434) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 8707854085975643488294) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 9003056050843736145988) (lf 4764803079)) (node (lf 1400995) (lf 7895981161854204739600) (lf 1400995) (lf 1400995)) (node (lf 16040714383) (lf 882780300131205128) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167084) (lf 8707610875103090622472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3441009) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 9298275989428408090648) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 972858889748545556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863588) (lf 7969759128750899150860) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429659287) (lf 878296495806578716) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 8265105209906579554348) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 1004413779926663224) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 7969903248337021779988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164980977407000588) (lf 1080971125435793466) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 9150593972437638709312) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 1044950575089516626) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249018081) (lf 7969903260431649685546) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1140924421) (lf 3293509) (lf 8560280157574954451026) (lf 1140924421)) (node (lf 8486322024707295297670) (lf 7896134284241535614992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7718264915) (lf 1098953083654496264) (lf 7718264915) (lf 7718264915)) (node (lf 16040714415) (lf 8707691939896383438856) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3416479) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 131954281660560) (lf 117658213859356) (lf 131954281660560) (lf 131954281660560)) (node (lf 136904298930391) (lf 1004403883113906214) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 9002893890470824935436) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107210772) (lf 1135014318951071772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550824091) (lf 136351119769646) (lf 12550824091) (lf 12550824091)) (node (lf 12987084341976450695200) (lf 909834883244310596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 8707908119275567382548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 14631329882) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 1099000919121363032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 7231952437086679138354) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 8117513249515194957880) (lf 1204359)) (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 8855446081551400173658) (lf 14698504331) (lf 14698504331)) (node (lf 8255266891) (lf 6124949611188743929864) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3359063) (lf 11476885643) (lf 11476885643)) (node (lf 129204361715851) (lf 7084333434206809341976) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852417045) (lf 1004421473555382284) (lf 7852417045) (lf 7852417045)) (node (lf 17248952553) (lf 9003001974662858768392) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 13087408144) (lf 14161207443) (lf 14161207443)) (node (lf 16443187349) (lf 7895990184446622285868) (lf 16443187349) (lf 16443187349)) (node (lf 138003407855819) (lf 1004403883382341674) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 7231871355800711905300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969714099905612644488) (lf 878301994572759086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980123821) (lf 119859250413626) (lf 16980123821) (lf 16980123821)) (node (lf 1925351) (lf 909835982755938374) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 9002839861568947552294) (lf 2105583) (lf 2105583)))) (node (node (node (lf 172037) (lf 3309867) (lf 7969939303522319876164) (lf 172037)) (node (lf 10805813401) (lf 5756068777307456864272) (lf 10805813401) (lf 10805813401)) (node (lf 14832672909) (lf 1004384089891045384) (lf 14832672909) (lf 14832672909)) (node (lf 110016824881924623630630956) (lf 7748299118475156291592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537279629) (lf 3162467) (lf 10537279629) (lf 10537279629)) (node (lf 1417357) (lf 8265069170114444247064) (lf 1417357) (lf 1417357)) (node (lf 47834326425623) (lf 828743701672427540) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 6567788564747913576460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702645114753925252) (lf 878307490654584856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 972882534818578482) (lf 8389402717) (lf 8389402717)) (node (lf 8255332411) (lf 7969822183543728963604) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111123) (lf 981884785264377910) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 7896134310629814681664) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 7231952432688632627242) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9003002008747719229510) (lf 10134560903)) (node (lf 3691372583) (lf 100065222246416) (lf 3691372583) (lf 3691372583)) (node (lf 1974479) (lf 945860934235734024) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 7453250292487068925960) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 16174669997) (lf 8043555121041219354652) (lf 16174669997) (lf 16174669997)) (node (lf 9076798001593970114710) (lf 1044940126843371540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 8560090967907697573900) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 878304192388087836) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297241) (lf 9298140892434703007788) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1004421476508172344) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 7969939277134040809492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361549) (lf 13087801408) (lf 10537361549) (lf 10537361549)) (node (lf 1663171) (lf 119860592590926) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1062972121699680338) (lf 7449927719) (lf 7449927719)) (node (lf 17248821441) (lf 8117513241818613563434) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 684626317392527492) (lf 3227975) (lf 9003074072938827055186) (lf 684626317392527492)) (node (lf 3825524745) (lf 8265123208911926280208) (lf 3825524745) (lf 3825524745)) (node (lf 133605361377491) (lf 1004384090159480844) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186217) (lf 8117450172732132589576) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (node (lf 63225878470707) (lf 136349911810076) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354476007638) (lf 1004411579695415334) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077785) (lf 7969939272735994298380) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101715094462613) (lf 837764099630121004) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845856923) (lf 9150512897748741242926) (lf 16845856923) (lf 16845856923)) (node (lf 15101304993) (lf 1004418178778546244) (lf 15101304993) (lf 15101304993)) (node (lf 17249050845) (lf 6789167522324991524902) (lf 17249050845) (lf 17249050845))) (node (node (lf 221199) (lf 16107462768) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 138553498501216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 1062970471157170268) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326221) (lf 9002893911361545863218) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 7969876246530466807864) (lf 90117)) (node (lf 86441664369572614215221262) (lf 16912769148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 8265105228598277226574) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 1098999263142862940) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83572548509828) (lf 3244363) (lf 8707908158857985982556) (lf 83572548509828)) (node (lf 860169) (lf 7895909108658213191704) (lf 860169) (lf 860169)) (node (lf 1089990970752647314) (lf 1004403881369075724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723048) (lf 8560199052099731406856) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187977) (lf 3539327) (lf 1187977) (lf 1187977)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 136354476007576) (lf 972882534013272102) (lf 136354476007576) (lf 136354476007576)) (node (lf 113643749955258445145505848) (lf 8707836057283482812428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88520954912905) (lf 13087637548) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581243) (lf 123157516910646) (lf 1581243) (lf 1581243)) (node (lf 843877) (lf 990899676537126980) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 8707628905994274553894) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3408159) (lf 8707836081472738623544) (lf 1597579)) (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 1941707) (lf 9150666047623862812768) (lf 1941707) (lf 1941707)) (node (lf 16040943819) (lf 7748263089678137262088) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3490139) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 102264782405656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973254165) (lf 1044957718492545036) (lf 5973254165) (lf 5973254165)) (node (lf 7852679219) (lf 6272559594774731063308) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 8264961094718503436332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 972882534281707562) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136904835801273) (lf 9002758786880050085908) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 981891932828155950) (lf 1269787) (lf 1269787)) (node (lf 16979959965) (lf 8265105217603160948794) (lf 16979959965) (lf 16979959965)) (node (lf 1925315) (lf 1044943978019749958) (lf 1925315) (lf 1925315)) (node (lf 2056383) (lf 8560199068592405823526) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 8117540277710028996676) (lf 13221568645)) (node (lf 12953329817) (lf 7084252365015470014480) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 1004396184519131144) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 9002677715489687502856) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 9298122867041077215256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 891794096455729172) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 8560036924712169029644) (lf 8389566565) (lf 8389566565))) (node (node (lf 3691175955) (lf 963877532842246168) (lf 3691175955) (lf 3691175955)) (node (lf 3825655833) (lf 123156845821996) (lf 3825655833) (lf 3825655833)) (node (lf 15101305051) (lf 1098983324385181746) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 7453367392674450538516) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 8265105220901695832128) (lf 1581241) (lf 1581241)) (node (lf 827461) (lf 1098989367538212938) (lf 827461) (lf 827461)) (node (lf 8657969217) (lf 8707691958588081111082) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 8707854105766852788298) (lf 11208417415)) (node (lf 100617059360903) (lf 8265006115321614434320) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974497) (lf 1044940126038065160) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 7231952413996934955016) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 16174817453) (lf 95667980976156) (lf 16174817453) (lf 16174817453)) (node (lf 66526963769431) (lf 1098983322371915796) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8560117989505461846028) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 927848736091652124) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 105564793733166) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 1044957721445335096) (lf 1827035) (lf 1827035)) (node (lf 14020088513050675347548) (lf 8117540251321749930004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832378013) (lf 1116998271643877440) (lf 14832378013) (lf 14832378013)) (node (lf 125357547602052) (lf 119861129461846) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 1044957723592818776) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 9002983978956046925866) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375385) (lf 9002893914660080746552) (lf 9518817189505810874372)) (node (lf 1564833) (lf 981897981551394894) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 8265123247394833252438) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355080093924) (lf 1062977070374420584) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033517067) (lf 3359055) (lf 5033517067) (lf 5033517067)) (node (lf 32438747488267) (lf 6715389545532692463640) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852466259) (lf 891789698409218060) (lf 7852466259) (lf 7852466259)) (node (lf 16175194345) (lf 9002956938666584981512) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 5570207763) (lf 5570207763)) (node (lf 12416606357) (lf 8855446047466539712540) (lf 12416606357) (lf 12416606357)) (node (lf 104575551798932480008470554) (lf 1004423674323501094) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456473) (lf 9003001976861882023948) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307280490633) (lf 981891932693938220) (lf 119307280490633) (lf 119307280490633)) (node (lf 1532077) (lf 8265069186607118663734) (lf 1532077) (lf 1532077)) (node (lf 942147) (lf 1044957722250641476) (lf 942147) (lf 942147)) (node (lf 1007727) (lf 7231952430489609371686) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3178789) (lf 9003002001051137835064) (lf 1089541)) (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 15906611403) (lf 122605479125012) (lf 15906611403) (lf 15906611403)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 9298023787849274884120) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852498965) (lf 860278798225293332) (lf 7852498965) (lf 7852498965)) (node (lf 16846332147) (lf 7748299120674179547148) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657363) (lf 1135014318145765392) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 8855274919476792344620) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1044940128319766570) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 8560054943508725055508) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6107127819) (lf 878304194132918326) (lf 6107127819) (lf 6107127819)) (node (lf 516155) (lf 113262583201856) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1062972120894373958) (lf 1597603) (lf 1597603)) (node (lf 1958111) (lf 8707836071577133973542) (lf 1958111) (lf 1958111)))) (node (node (node (lf 882786900221427845) (lf 3277107) (lf 8560280149878373056580) (lf 882786900221427845)) (node (lf 15101075617) (lf 6715389541134645952528) (lf 15101075617) (lf 15101075617)) (node (lf 13893198023) (lf 1004403881100640264) (lf 13893198023) (lf 13893198023)) (node (lf 16980484325) (lf 7969741112153366380552) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 16040452267) (lf 9150593950447406153752) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 945837291984273428) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 7231889365801174908940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 7896134299634698403884) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 1004410481391730744) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 8560172037099036901396) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 927848738104918074) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 8855419045659984740416) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 990907379560972370) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 8560172049193664806954) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3178821) (lf 8560262143176444936274) (lf 1122313)) (node (lf 1035927981531652258) (lf 131951059927056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131956429406352) (lf 1062924286098661384) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 7969822176946659196936) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131954281660588) (lf 8265006121918684200988) (lf 131954281660588) (lf 131954281660588)) (node (lf 6510288921) (lf 860285396503117862) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 7969876222341210996748) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846089) (lf 1080971123422527516) (lf 48932092846089) (lf 48932092846089)) (node (lf 11585104751532957909018) (lf 113261375242286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695256) (lf 891820484734795844) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980599029) (lf 8560280123490093989908) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832345229) (lf 13825761358) (lf 14832345229) (lf 14832345229)) (node (lf 12027736546106338197510) (lf 138552827412566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1098997064119550015) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 8707908131370195288106) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 8560199078488010473528) (lf 1335429)) (node (lf 1564827) (lf 1080977173353726030) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 8855446079352376918102) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 1099008059235991647) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3227987) (lf 13624254603) (lf 13624254603)) (node (lf 102816082665643) (lf 8264916047727113371672) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241804309) (lf 1004418175020449804) (lf 6241804309) (lf 6241804309)) (node (lf 17248952557) (lf 9002983960264349253640) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 878304191582781456) (lf 12013707411) (lf 12013707411)) (node (lf 16443138197) (lf 6862972516317008347180) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 1098983323579875366) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283609) (lf 6272640663966070390804) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119309428072601) (lf 1080971124496269356) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581213) (lf 7896071256936496496698) (lf 1581213) (lf 1581213)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 8117396146029278461990) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 4362346513) (lf 1117024659922944112) (lf 4362346513) (lf 4362346513)) (node (lf 1941725) (lf 630578720997998600) (lf 1941725) (lf 1941725)) (node (lf 68727060930661) (lf 6789068426640514777096) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246859) (lf 3490145) (lf 10537246859) (lf 10537246859)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262711091220) (lf 860285395295158292) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16846315731) (lf 8707529812508821061644) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345173) (lf 819744752580083736) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 8043645201829859950636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 882803389875388466) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 7748434233061047418900) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 927841589735833654) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 131954281152576) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 972888583004946506) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 8707908129171172032550) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 9003074065242245660740) (lf 2617368583)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 1004410478170505224) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 6715389547731715719196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1004421474092253204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8117333081340843999244) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 1004418177973239864) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 8560199058696801173524) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875768844) (lf 1135014320964337722) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 680003) (lf 9298167925027583557696) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1044950569250971730) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 8117477213021594533930) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1677860873) (lf 3342661) (lf 8707854110164899299410) (lf 1677860873)) (node (lf 466983) (lf 8265069165716397735952) (lf 466983) (lf 466983)) (node (lf 6107586579) (lf 1099000913752653832) (lf 6107586579) (lf 6107586579)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956877) (lf 3441021) (lf 9731956877) (lf 9731956877)) (node (lf 131954281644176) (lf 119857237147676) (lf 131954281644176) (lf 131954281644176)) (node (lf 123709622509721) (lf 882810541465698342) (lf 123709622509721) (lf 123709622509721)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210760) (lf 783720897659125804) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856947) (lf 138550143057966) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450662432) (lf 1004413780731969604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224719069) (lf 9003056024455457079316) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 15033720928) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 138553095848026) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 1044956072647655516) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 7969822200036403380274) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 8707809059874974351416) (lf 1335431)) (node (lf 1826967) (lf 1008923975214694486) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 6272523563778688778248) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3408215) (lf 13624369291) (lf 13624369291)) (node (lf 6862972516324592599178) (lf 95667712540696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241853509) (lf 990868890211549196) (lf 6241853509) (lf 6241853509)) (node (lf 1974505) (lf 8707908112678497615880) (lf 1974505) (lf 1974505))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 12013756563) (lf 12013756563)) (node (lf 2007189) (lf 6863008545114027376684) (lf 2007189) (lf 2007189)) (node (lf 120410684874907) (lf 882810541734133802) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641107641) (lf 7748380189865518874644) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576596) (lf 11678277678) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980123805) (lf 123157785346106) (lf 16980123805) (lf 16980123805)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 7748515307749944885286) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 8117513256112264724548) (lf 4630683653)) (node (lf 10805813393) (lf 7084234350616960499728) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 860278797419986952) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 7969660047360073564168) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611021453) (lf 3260771) (lf 11611021453) (lf 11611021453)) (node (lf 1941677) (lf 8043744270026546003992) (lf 1941677) (lf 1941677)) (node (lf 103367511432038939215151174) (lf 1004403881905946644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 6789149493632830849036) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1004421476105519154) (lf 6510321693) (lf 6510321693)) (node (lf 8255266875) (lf 8117396136133673811988) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 12550627467) (lf 12550627467)) (node (lf 1441187619047669792) (lf 8265069192104676802624) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693637) (lf 1044946177043005514) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 7453313361573549899818) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 8117540281008563880010) (lf 11208302727)) (node (lf 3154436103) (lf 102264245534736) (lf 3154436103) (lf 3154436103)) (node (lf 1695889) (lf 1004418174752014344) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 7969759126551875895304) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 12953444497) (lf 8264916049926136627228) (lf 12953444497) (lf 12953444497)) (node (lf 1777753) (lf 1044916484390510612) (lf 1777753) (lf 1777753)) (node (lf 7986896983) (lf 7231952416195958210572) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429905047) (lf 864780749122306076) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 8855446056262632734764) (lf 12953526425) (lf 12953526425)) (node (lf 778331) (lf 990896933730746424) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 8117513229723985657876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345243) (lf 963875884313002048) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1099000918718709842) (lf 7986798631) (lf 7986798631)) (node (lf 9482761497348356702400) (lf 8707809052178392956970) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 684626317392527492) (lf 3293511) (lf 9003002018643323879512) (lf 684626317392527492)) (node (lf 7046897703) (lf 8855446040869469945872) (lf 7046897703) (lf 7046897703)) (node (lf 120410953375891) (lf 860278797688422412) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 8560172030501967134728) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 63225878437907) (lf 138548935098396) (lf 63225878437907) (lf 63225878437907)) (node (lf 123159866687640) (lf 909832139229970470) (lf 123159866687640) (lf 123159866687640)) (node (lf 66528306077753) (lf 8117513225325939146764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119307280507029) (lf 878304193461829676) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816351084699) (lf 8265105211006091182126) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474209) (lf 972885284470063172) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980549869) (lf 7231889380094826070054) (lf 16980549869) (lf 16980549869))) (node (node (lf 778267) (lf 16107044931) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 136355548954736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161893) (lf 1062970465587028060) (lf 7584161893) (lf 7584161893)) (node (lf 3375377) (lf 9002956961756329164850) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548869) (lf 3522833) (lf 8117450199120411656248) (lf 548869)) (node (lf 1319067) (lf 16913031292) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 9298122896727891165262) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465828) (lf 1099000919389798492) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1138699) (lf 3260747) (lf 9003056064037875679324) (lf 1138699)) (node (lf 7046897673) (lf 8043483061248158040088) (lf 7046897673) (lf 7046897673)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200706664) (lf 8707773004689676255240) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1319057) (lf 105564055560256) (lf 1319057) (lf 1319057)) (node (lf 16308986035) (lf 8265123215508996046876) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 1004421475300212774) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 9002983962463372509196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715631349909) (lf 927836092177694764) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953542829) (lf 131953610063926) (lf 12953542829) (lf 12953542829)) (node (lf 876645) (lf 1004423676336767044) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 9002776811174164250662) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3473695) (lf 9002983986652628320312) (lf 1335443)) (node (lf 2214830105) (lf 1008926176385433690) (lf 2214830105) (lf 2214830105)) (node (lf 1663117) (lf 9298240000213807661152) (lf 1663117) (lf 1663117)) (node (lf 16040943787) (lf 7969624018563054534664) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3539291) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 7852466197) (lf 1062926485121916940) (lf 7852466197) (lf 7852466197)) (node (lf 7986896979) (lf 6789068428839538032652) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946329107) (lf 1080971122617221136) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 9150404810258172526636) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004421475568648234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360920) (lf 6789167512429386874900) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 1008913530592428078) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671697289372) (lf 8265123232001670463546) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1925283) (lf 1044943972181205062) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 8560235097389424853030) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 8560262135479863541828) (lf 10000375941)) (node (lf 15100813465) (lf 85771570872336) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 828737102455177224) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 6272640657369000624136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3244397) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594819598) (lf 8265123213309972791320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 1004411578487455764) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250681444) (lf 8707610877302113878028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838659603) (lf 1008895936929988632) (lf 5838659603) (lf 5838659603)) (node (lf 8120639543) (lf 131952938975276) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 1099000916571226162) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 1135007172595253302) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559289) (lf 8855401031261475225664) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 1099000918181838922) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 9002839863767970807850) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9003002010946742485066) (lf 13355901063)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843345) (lf 1044909887320743944) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 7305739390291907379208) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174653585) (lf 100066027552796) (lf 16174653585) (lf 16174653585)) (node (lf 53332287348761) (lf 1099000914557960212) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 8707691942095406694412) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 963877533110681628) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 7896071250339426730030) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1062972119954849848) (lf 1827031) (lf 1827031)) (node (lf 14020102025498824900700) (lf 8560262109091584475156) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537312397) (lf 1116999922857476160) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1062968272133914712) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 8560280135584721895466) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 7969885253729721565240) (lf 1106053)) (node (lf 1826977) (lf 1008919577168183374) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 8855419057754612645974) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136355549880550) (lf 1099005865245966440) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9597722763) (lf 3408207) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380318609451) (lf 7084324427007554584600) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5973368853) (lf 1004411577950584844) (lf 5973368853) (lf 5973368853)) (node (lf 1974511) (lf 8117540244724680163336) (lf 1974511) (lf 1974511))) (node (node (lf 5570453523) (lf 774708755769425936) (lf 5570453523) (lf 5570453523)) (node (lf 16443187379) (lf 9298167905236374257692) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357961242) (lf 1044940128051331110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 8707908114877520871436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119309428007061) (lf 1008900885470511148) (lf 119309428007061) (lf 119309428007061)) (node (lf 1532061) (lf 8265105215404137693238) (lf 1532061) (lf 1532061)) (node (lf 13060808272824844976194) (lf 1062957277017636932) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1007711) (lf 7305739406784581795878) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 8707908139066776682552) (lf 1409359877)) (node (lf 2214797329) (lf 1117015863829921888) (lf 2214797329) (lf 2214797329)) (node (lf 1810629) (lf 118760074371160) (lf 1810629) (lf 1810629)) (node (lf 9224444023324234301610) (lf 9002641686692668473352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315234829) (lf 113259898847256) (lf 7315234829) (lf 7315234829)) (node (lf 7852302357) (lf 1004393986301149204) (lf 7852302357) (lf 7852302357)) (node (lf 16443662547) (lf 7969660049559096819724) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876947) (lf 734172511369134104) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 105564659515436) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1062972119015325738) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302006923448) (lf 8707628896098669903892) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 117660629778496) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 9002983976757023670310) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3309875) (lf 9003002007648207601732) (lf 1105927)) (node (lf 8265006124671490523280) (lf 7084324422609508073488) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893197967) (lf 882780298319224840) (lf 13893197967) (lf 13893197967)) (node (lf 15906676909) (lf 8117315064743311228936) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3375473) (lf 5301985295) (lf 5301985295)) (node (lf 11745419407) (lf 9298167903037351002136) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164759) (lf 1004418175557320724) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980582645) (lf 7305676342096147333132) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 1134996726496591896) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 8265069181109560524844) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 891813887665029176) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 8707745989688981749780) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 963877535123947578) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 565315) (lf 9298140903429819285568) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 990907373118521426) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 8707746001783609655338) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1140924423) (lf 3195205) (lf 8707836095766389784658) (lf 1140924423)) (node (lf 1035923583015338118) (lf 136349106503696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 1062972116733624328) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8117396129536604045320) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784716) (lf 3375485) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 131953073684624) (lf 9298023790048298139676) (lf 131953073684624) (lf 131953073684624)) (node (lf 8120901657) (lf 1004400584578973734) (lf 8120901657) (lf 8120901657)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 1116982328255512604) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957843482) (lf 123156980039726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517664) (lf 1004411581708681284) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980599021) (lf 8707854076080038838292) (lf 16980599021) (lf 16980599021))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 123159932829786) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1098997069152944216) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 9003056036550084984874) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 9002920936257845018680) (lf 1597573)) (node (lf 1826971) (lf 1117005968225271886) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 9150593984532266614870) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 1099008066416705644) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 129204361732267) (lf 8855211858086892765208) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852417093) (lf 972882532268441612) (lf 7852417093) (lf 7852417093)) (node (lf 1974509) (lf 8560280116893024223240) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 864780748316999696) (lf 14161191059) (lf 14161191059)) (node (lf 1515669) (lf 7084333445201925619756) (lf 1515669) (lf 1515669)) (node (lf 121510733439131) (lf 1098969576328912934) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 6567788569145960087572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 119309428007049) (lf 1116987276527599660) (lf 119309428007049) (lf 119309428007049)) (node (lf 2072769) (lf 8043645209526441345082) (lf 2072769) (lf 2072769)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 8560118003799113007142) (lf 2105595) (lf 2105595)))) (node (node (node (lf 106501) (lf 3326245) (lf 7969903274725300846660) (lf 106501)) (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 1810573) (lf 1004379691844468744) (lf 1810573) (lf 1810573)) (node (lf 68727060930605) (lf 7231790284410349322248) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234445) (lf 136349643374616) (lf 11611234445) (lf 11611234445)) (node (lf 1761367) (lf 1004400583371014164) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876933) (lf 837759151089598488) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1004410480989077554) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 136352327729216) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 972888576562495562) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 9003056034351061729318) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 7969939304621831503942) (lf 4765048839)) (node (lf 160535408902148) (lf 9150359758868735950864) (lf 160535408902148) (lf 160535408902148)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 6789167505832317108232) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 12953444525) (lf 7084324429206577840156) (lf 12953444525) (lf 12953444525)) (node (lf 9076798002144061571222) (lf 990873288258060308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 8560054939110678544396) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 819744752848519196) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 9150548925446248644652) (lf 106115288719513) (lf 106115288719513)) (node (lf 1135030266232520860) (lf 972882535221231672) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084845) (lf 8707773011286746021908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 12886237248) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 8560199070791429079082) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 9003002015344788996178) (lf 9739988966106397196292)) (node (lf 319497) (lf 8265105194513416765456) (lf 319497) (lf 319497)) (node (lf 7718199315) (lf 860268902083624972) (lf 7718199315) (lf 7718199315)) (node (lf 1974385) (lf 7748515291257270468616) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 3473789) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 882796792805621798) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 8117477196528920117260) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107194376) (lf 819749701120606252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550758555) (lf 7896134300734210031662) (lf 12550758555) (lf 12550758555)) (node (lf 15101305049) (lf 945863686705791044) (lf 15101305049) (lf 15101305049)) (node (lf 17249050869) (lf 9003074038853966594068) (lf 17249050869) (lf 17249050869))) (node (node (lf 778273) (lf 15033172035) (lf 778273) (lf 778273)) (node (lf 127008023044231) (lf 131956428636256) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642343) (lf 1044956066809110620) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 7748515314347014651954) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 9002956965054864048184) (lf 1597575)) (node (lf 1564815) (lf 1008923977362178134) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 9298167939321234718810) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 6789032397843495747592) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695816810658) (lf 100065759117336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7852499033) (lf 1004423672578670604) (lf 7852499033) (lf 7852499033)) (node (lf 2105585) (lf 9003056017858387312648) (lf 2105585) (lf 2105585))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 14161240211) (lf 14161240211)) (node (lf 134152768077972) (lf 7084369473998944649260) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407855771) (lf 882798991828877354) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185305) (lf 7969741118750436147220) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7969822186296669536392) (lf 13087653934) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1417373) (lf 131953878499386) (lf 1417373) (lf 1417373)) (node (lf 1892547) (lf 1004421477447696454) (lf 1892547) (lf 1892547)) (node (lf 2056439) (lf 7969876236634862157862) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 3359023) (lf 8560235113882099269700) (lf 565253)) (node (lf 12953329821) (lf 83572547584016) (lf 12953329821) (lf 12953329821)) (node (lf 15906611341) (lf 747672311309844488) (lf 15906611341) (lf 15906611341)) (node (lf 13429788191944845590572) (lf 8117233999950018412552) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246853) (lf 3309923) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 882810540257738772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867123) (lf 7305658327697637818380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 13087473688) (lf 1677910023) (lf 1677910023)) (node (lf 4362543159) (lf 113261241024556) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057693) (lf 990896933328093234) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 8560117993903508357140) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1008906383028650038) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320504) (lf 8855365002464456196160) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 893029) (lf 1044957722653294666) (lf 893029) (lf 893029)) (node (lf 8658034785) (lf 7969822195638356869162) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 8560262138778398425162) (lf 13355786375)) (node (lf 6912598055) (lf 105562780467216) (lf 6912598055) (lf 6912598055)) (node (lf 16175079631) (lf 1004421473286946824) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 8117333079141820743688) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 3342709) (lf 13892706439) (lf 13892706439)) (node (lf 16174817455) (lf 8855211860285916020764) (lf 16174817455) (lf 16174817455)) (node (lf 6510288983) (lf 1044957719029415956) (lf 6510288983) (lf 6510288983)) (node (lf 7986798647) (lf 7748461250260765179916) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 990893079467360312) (lf 778327) (lf 778327)) (node (lf 14020102025499227619436) (lf 8560235087493820203028) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88521223348365) (lf 981890282822516800) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 131955220676686) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 990910678095855704) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 8117540263416377835562) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79174032212100) (lf 3342663) (lf 8707908156658962727000) (lf 79174032212100)) (node (lf 7046750217) (lf 9150593946049359642640) (lf 7046750217) (lf 7046750217)) (node (lf 1089990970954113218) (lf 1004393985764278284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132323242088) (lf 8707745983091911983112) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 1378164161762451474) (lf 7896134290838605381660) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1117015867454570648) (lf 909818390569893926) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445950943320) (lf 9002956940865608237068) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101715094462601) (lf 864785697394393132) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 105565330604086) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821465) (lf 972885278027612228) (lf 17248821465) (lf 17248821465)) (node (lf 16980549853) (lf 7453250308979743342630) (lf 16980549853) (lf 16980549853))) (node (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 138554572243056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 1062972122370768988) (lf 8121098345) (lf 8121098345)) (node (lf 3408145) (lf 8707854092572713254962) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 8560172056890246201400) (lf 90119)) (node (lf 1319063) (lf 963883580894396494) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 8265123242996786741326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 1062977068226936936) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3293515) (lf 9003074078436385194076) (lf 2885787659)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 6241853523) (lf 882782499154460684) (lf 6241853523) (lf 6241853523)) (node (lf 132507192107241) (lf 7969939270536971042824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 878285499884830736) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8855419025868775440412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 990896932522786854) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 8560280119092047478796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119307817394325) (lf 927848737165393964) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953542813) (lf 136351656640566) (lf 12953542813) (lf 12953542813)) (node (lf 876647) (lf 1044942878508122180) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 8707664934791293583398) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8560280143281303289912) (lf 1597587)) (node (lf 2214830097) (lf 1080983770423492698) (lf 2214830097) (lf 2214830097)) (node (lf 14832722117) (lf 9298276029010826690656) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 8117197971152999383048) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3277149) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020251149) (lf 8043645190834743672856) (lf 3020251149) (lf 3020251149)) (node (lf 7852499013) (lf 1098955282677751820) (lf 7852499013) (lf 7852499013)) (node (lf 7718199347) (lf 7231790286609372577804) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946361877) (lf 1116982327450206224) (lf 1946361877) (lf 1946361877)) (node (lf 101717107859607) (lf 102266124582956) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 990896932791222314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 7453250299084138692628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 1080971124630487086) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 8855446063959214129210) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1044957722384859206) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 9002956955159259398182) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 8707836088069808390212) (lf 13221601413)) (node (lf 12953329809) (lf 8264843985735028801552) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339945998) (lf 860288693024784392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517101) (lf 6789149491433807593480) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973575) (lf 3309933) (lf 1140973575) (lf 1140973575)) (node (lf 11745452199) (lf 9298140881439586730008) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 909808494965243924) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 9002758782482003574796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691175943) (lf 1008913529116033048) (lf 3691175943) (lf 3691175943)) (node (lf 4362543129) (lf 136350985551916) (lf 4362543129) (lf 4362543129)) (node (lf 123709890977949) (lf 882810542673657912) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 7969876226739257507860) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581217) (lf 9298122889031309770816) (lf 1581217) (lf 1581217)) (node (lf 16443580645) (lf 972892981051457618) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 7453367404769078444074) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8707908148962381332554) (lf 13356032135)) (node (lf 127005875298439) (lf 119856431841296) (lf 127005875298439) (lf 127005875298439)) (node (lf 1974417) (lf 1044957718224109576) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 7453313342881852227592) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16174817425) (lf 105563585773596) (lf 16174817425) (lf 16174817425)) (node (lf 66526426882073) (lf 860280998456541222) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130743) (lf 9002839847275296391180) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846101) (lf 981891931620196380) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 8855301942174068244526) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 1098979471933562936) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 8707836061681529323540) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 1135012670153392192) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 131955757547606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1062968266563772504) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8707854088174666743850) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 7969903268128231079992) (lf 1138821)) (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880548) (lf 1099005860212703327) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 10994736874783114616842) (lf 94568200896536) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6241804357) (lf 909804096918732812) (lf 6241804357) (lf 6241804357)) (node (lf 16175177961) (lf 8560262102494514708488) (lf 16175177961) (lf 16175177961))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 10134659219) (lf 10134659219)) (node (lf 1466517) (lf 9298239962830412316700) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357895706) (lf 1062954526560845862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 9003056020057410568204) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715631349897) (lf 1008913530458210348) (lf 101715631349897) (lf 101715631349897)) (node (lf 2072763) (lf 9298167919530025418806) (lf 2072763) (lf 2072763)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 7453313359374526644262) (lf 974959) (lf 974959)))) (node (node (node (lf 73733) (lf 3227941) (lf 9003056044246666379320) (lf 73733)) (node (lf 4362346521) (lf 1117015865977405536) (lf 4362346521) (lf 4362346521)) (node (lf 1941701) (lf 127558314950719) (lf 1941701) (lf 1941701)) (node (lf 1941613) (lf 6124985639985762959368) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3440993) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417387) (lf 117657945423896) (lf 1417387) (lf 1417387)) (node (lf 12544308438262711205956) (lf 860280997248581652) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577880275) (lf 8117234002149041668108) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 774708756306296856) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 7600923344060025405484) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1098983323848310826) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854496202495295672) (lf 9002776801278559600660) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361555) (lf 12215148598) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 119859653066816) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 8560280133385698639910) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 882810539452432392) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 8560036922513145774088) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3408241) (lf 9731956875) (lf 9731956875)) (node (lf 16040452263) (lf 9150666008041444212760) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 972882532805312532) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 7453250294686092181516) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282175639) (lf 774708756574732316) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 8043744281021662281772) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 1004411580903374904) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875817996) (lf 1008913531397734458) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 581699) (lf 8855446067257749012544) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1004423677276291154) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 8707755008982864412714) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1677795335) (lf 3227973) (lf 9002984000946279481426) (lf 1677795335)) (node (lf 1035927981061849222) (lf 138548129792016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1098983321566609416) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 3391869) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1080969475363537040) (lf 113260167282716) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 66526963769369) (lf 860288695038050342) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054144109948558278664) (lf 1134996726765027356) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550824107) (lf 131953073193006) (lf 12550824107) (lf 12550824107)) (node (lf 106390194929471084095537184) (lf 909834889686761540) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599005) (lf 9003001981259928535060) (lf 16980599005) (lf 16980599005))) (node (node (lf 270363) (lf 14362894422) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 131956025983066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1098997064119607384) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 9003074050948594499626) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 7969939296925250109496) (lf 1138823)) (node (lf 1237135) (lf 1135020368882270286) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 9298167937122211463254) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 5460866824533992112136) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 102816082649227) (lf 9150359763266782461976) (lf 102816082649227) (lf 102816082649227)) (node (lf 5570600981) (lf 972854491702034444) (lf 5570600981) (lf 5570600981)) (node (lf 17248952553) (lf 8707854069482969071624) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013723795) (lf 10939924496) (lf 12013723795) (lf 12013723795)) (node (lf 2007225) (lf 95669054717996) (lf 2007225) (lf 2007225)) (node (lf 138003542139035) (lf 1099000915765919782) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238745) (lf 6789149498030877360148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6789122479188201341064) (lf 1135001675037114412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953428125) (lf 9298023806540972556346) (lf 12953428125) (lf 12953428125)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 8707691956389057855526) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 9002920942854914785348) (lf 4630618117)) (node (lf 6510092321) (lf 1135043456478969976) (lf 6510092321) (lf 6510092321)) (node (lf 1941645) (lf 860268901815189512) (lf 1941645) (lf 1941645)) (node (lf 13429788193594314408036) (lf 7453151213295266594824) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218155) (lf 138548666662936) (lf 15906218155) (lf 15906218155)) (node (lf 48934106587207) (lf 860288693830090772) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 6272640659568023879692) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 864780748853870616) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8855301941074556616748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 7748461254658811691028) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 963877534855512118) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 138551351017536) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 1004421477716131914) (lf 860261) (lf 860261)) (node (lf 8658067553) (lf 9003074048749571244070) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9002983994349209714758) (lf 9597689991)) (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 909801897895477256) (lf 1843407) (lf 1843407)) (node (lf 7584211047) (lf 7231889363602151653384) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 11745468561) (lf 94568469331996) (lf 11745468561) (lf 11745468561)) (node (lf 9076798002144061472918) (lf 1004423673115541524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 9002776796880513089548) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 878301993364799516) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 8265123224305089069100) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 972878680957845560) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 9002920916466635718676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361557) (lf 12885450816) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 117661569302606) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 9002920928561263624234) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 84122371432583) (lf 3211591) (lf 9003056058540317540434) (lf 84122371432583)) (node (lf 860199) (lf 9150548910053085855760) (lf 860199) (lf 860199)) (node (lf 102158438020456222074355730) (lf 666609717040283660) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 7969876220142187741192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3506557) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439284424723) (lf 131951865233436) (lf 32439284424723) (lf 32439284424723)) (node (lf 136904298930329) (lf 1004410480183771174) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440295481) (lf 8560199054298754662412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 84122774184073) (lf 819749694678155308) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845856939) (lf 8265069182209072152622) (lf 16845856939) (lf 16845856939)) (node (lf 123709890961569) (lf 945863680263340100) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050861) (lf 6567806593440074252326) (lf 17249050861) (lf 17249050861))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 136354475212896) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161895) (lf 1044957723861254236) (lf 7584161895) (lf 7584161895)) (node (lf 3293453) (lf 7969876243231931924530) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 8117540271112959230008) (lf 1204363)) (node (lf 1826959) (lf 1080981571400237142) (lf 1826959) (lf 1826959)) (node (lf 1663173) (lf 9298239996915272777818) (lf 1663173) (lf 1663173)) (node (lf 16846266603) (lf 7231754255613330292744) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 7896026202248525037592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241853461) (lf 1044940126306500620) (lf 6241853461) (lf 6241853461)) (node (lf 1990771) (lf 9003074032256896827400) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 1004410480452206634) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956185273) (lf 8560036929110215540756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7969822190145161576584) (lf 927848737299611694) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2072749) (lf 136351925076026) (lf 2072749) (lf 2072749)) (node (lf 1892515) (lf 990900776048754758) (lf 1892515) (lf 1892515)) (node (lf 2056431) (lf 8560172046994641551398) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 8707809066472044118084) (lf 9463472261)) (node (lf 15100813469) (lf 7895891089861657165840) (lf 15100813469) (lf 15100813469)) (node (lf 1062970471896088716) (lf 1004393985495842824) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091627) (lf 8559955857719852957704) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119757) (lf 3342691) (lf 11611119757) (lf 11611119757)) (node (lf 25841409253391) (lf 8855401009271242670104) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 882786897200971796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566579) (lf 7748380185467472363532) (lf 8389566579) (lf 8389566579))) (node (node (lf 3691192343) (lf 927831143637172248) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 117659287601196) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1044940128856637490) (lf 8389369885) (lf 8389369885)) (node (lf 16980599027) (lf 8707691946493453205524) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 9298086860234290741312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 1062960569982378058) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 8117396148228301717546) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 9002983996548232970314) (lf 11208351879)) (node (lf 3691307015) (lf 7896071233846752313360) (lf 3691307015) (lf 3691307015)) (node (lf 15101190289) (lf 990866691188293640) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 8560054936911655288840) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 16174669969) (lf 9297933718055750565916) (lf 16174669969) (lf 16174669969)) (node (lf 8120901719) (lf 1062930883168428052) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 7969822179145682452492) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9298167914032467279916) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 1004423675531460664) (lf 778319) (lf 778319)) (node (lf 14020102025499227619420) (lf 8707809040083765051412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805813397) (lf 1008911880586788928) (lf 10805813397) (lf 10805813397)) (node (lf 1459221259480481796) (lf 136353267253326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 990910671653404760) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 8560262121186212380714) (lf 3187075) (lf 3187075)))) (node (node (node (lf 83572078723204) (lf 3162443) (lf 9003056061838852423768) (lf 83572078723204)) (node (lf 466953) (lf 7084252369413516525592) (lf 466953) (lf 466953)) (node (lf 981902380672499858) (lf 860288693293219852) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657386792662171752) (lf 9002893888271801679880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187981) (lf 3408255) (lf 1187981) (lf 1187981)) (node (lf 12550856883) (lf 8265069172313467502620) (lf 12550856883) (lf 12550856883)) (node (lf 136354006220952) (lf 945860936248999974) (lf 136354006220952) (lf 136354006220952)) (node (lf 113643749955258445950943288) (lf 8117540246923703418892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 119307280507017) (lf 11544059948) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001260044443) (lf 8265006136212335362102) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101272225) (lf 1004421477313478724) (lf 15101272225) (lf 15101272225)) (node (lf 16980484317) (lf 7969759143044550311974) (lf 16980484317) (lf 16980484317))) (node (node (lf 516119) (lf 16644333688) (lf 516119) (lf 516119)) (node (lf 8486466157489704943750) (lf 138555109113976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1098999263142838335) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 7453367412465659838520) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p33504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e63ce87950e5944de3da875ea26b054426a5133840a083c0cc513181160a42438c8a910e144be102820f033d202645488089d331a6434587ae9d133a2474c84951cf144b689684ab09263a2a896ce8909323a62895c5990b361d42894c5910b261d4284bc5ef212d449e2e285e50e7d4496274856ea247196c1d780c905854486340911f91de23c4467511d8cb618d4340511b8f720efa88cc5590f8215c288bc5bd0c2e021c872828f222b42e441551138e7e1f1c3d7511187ae159c2b283fea21f1c3438f87aea21b022c147484991d22122885c27f04ea3e2a0d0c5c10b7a414a0cec19d040e0682884c11f0909422e1d4908aa20f00c41ef426d849e019c167826ca20b159484f8029035e0882880c3a90f82409486c90fb90ba43e647e883ca1ef15642b881cb21df22b440bc8f1102d43b612190eb82a2067a80fc6d9203d43a63e085590cb211243418741a17a222a39fc7410e7e16b2873c24f04d9425e12790969633171c38c860694af07e40764a5194a20b6c1708b1894a3295c16a8a50a1bb069c28750db8cb61a0a86cc65b04b20b1286ac559046e422c2b890c390ca22ce45a88b2a04b0eb419e908aa03f0eb412c865b058a07f4191500f808a044401448eb829e090c1aa819e8e9b0ecc3a686610f5d20b62c691010c791fbe2ee805507d91fb641688eb0fdd1cbe07d807c820316bc08090210b92400c01e87ed04aa040481085c52046171c2e4900321ce3b7c2cb85950b2235546ac82a50552436c39790fb1f7a3e4414f837504ea0b24735803f01ee43dc07c8221213601e23f6c101204220cc3f688710b9243aa080c10110ff0a0c735472f8b2e164415282a921b6430c7de472b8e5e1e5c39548378f921e023efc8c5105d109e3ac863c8203040421390030b9a408c86d887f201e024c76f803521d220ac3ef883721ba43c243fc101084e43648014427a1da409421384a7203d109e2138421201d162e43a886a884f04048769025084e1a8480b858b0b12021400f85af0b2a164c86a886b0fbe21fc20685050905109e87790230b9a400c1e68101010a007c00b90ed204a16bc2ca858f1ab2435443587df10fe22e42138edf012602448078fbd0c361634206840b0bae14142208f910baa40341ff85970b2a164c2c7826f0906433a213c5af21da409408085cd2006435443887ed106643e400b9107201e441443587df106e021400b85970b1e0a9c30d8277051e109c7c85107813a3ef41538254a1ab0f341ef80371dbe023c86a50ef8c5e040487685f30ba243648775101918623a445c50ef820216bc80780931dbe09dc7c890dd106e1f7c41590e4a1bb0404807809d1f7a185c86d8085002e165c2c7828f084f0af41364101a1e243b481290ef0b2e440480181011e7200e42e690230b5e163c86e826d1f7a0af430b82a904aa20ac3ef8837051e12ac045901f084e403a87dc5970b220a9415490fa820343bc2cb858f1aaa356413b8f9104da0b3408050e5806a4392881c6150c7544068769025220201048815101a1de43b481285970b2a44040145105a1ba3ef2881c4ad1e7144062568f39092a045480b50ff8c2e0aac31d50fd8472066a87dc2a11f7943e62e6803d200543de02c8057001a03dc1ba8220a1eb0f7c31e886f118b237c46250f38cea0bb207bc1e101ee0302877c05b21e143b687685cf200600f42d790ef04a9437e86f88368203165c2ca8041020143be87785cb2046165c2c882a505523ef414f82c721e309dc7c850dd8b2e163c13b90dca1df173c801803d079a16bc1ef85cb2046436c04280170b2e163c43587df106e09dc7c8826d058e0af485b8fbc820300a40888183020201ea876c8330fda21c42e790eba00600f41e685af07bd43a62d78254a1cf0ab401a90250b5e09541e685950b2620ac3ef887f095a129c24a8f39203e405c08a84830a0a144480780890c2a1032872c2ad04a9438e378815b06694386081807ca1bf23a443550dd9f220b1c13650db85520ab47de80911dbd43662e690230c2a0f442e790250b5e164c0428023003e10c476f82ad085a407c3ac90c711861f7c43f840d0a0a141c2419016a1af005c007807ca1ab0f342568f39003e003c6aa8d5907be129c01b8031203e3b7c73581e7011a04e4869c18302ee0882868c5c104a9433e378815b09a9201e41888cb100d1fce43f88e90fe5433638287110f5d020e04880c08103020c0068080a1971c2c38e87aea1931794193806304dd431e30a863ca18b0244861c2c7053d0446088810f044142ce2b3867108a900160028003216543060a78351032d21ee454887aa17f1e4c34188fb217b23f446650bb91d221fa43ac7df10e942e64748836a16f185c14750b582a20882460c6170c2a3f1a3f1c7e31181212e34786088fd31fa442548778fc621da859c615081542c644188df112542be31e90ad90fe23a446150ab8f6a1a0a854c69b0c11221e3f68886a14f0f541f150a581e2428e458880191aa2002850c23b016a07b284fc15502b200a284ec15702a600a284dc14d029600a284cc0c901dd425e033826e87830ea41e042d1849e0b4414d4ac189d613a426e8ac0a12b08e40a7819ea127129c247901ca123017c0318220981f303c27484df1815303e60d84dd181d423e244849b1eb542360178039006a385a845c237077d) (ReplayFast.packedGroup 6 0x46fe3b091bd91b622b28ddd1b72373428c07751958022454a8c6c0b903d945fe1e08865116611da8bdc871104d45d60a08170a2c722ec455514780e6029c078512780ae0164110511d8016209a88dc5c50c0d429685291b6a22f080c45e510d81da1a04402c80511b1441e00b8078a1ef17148c250f5819603ba86ec53d0add216642c88b6a1ab1d7c2dc876094af089c52b50d1879a43d2862c24f22e907c636b81f0981f46346075099849e458a812c22b21ed407e1a2901e92973e6c8bd450b8ab6142a49cc7b52239109e2dc842692070ea486a40cf8ac6033a480c55b232923fe49c894a91fb093c8bf48fb875e451a478c24f224d23be1d4911a91d30ab488b48e5879a441a46fc61b221923562ad90dc916b00e486848a98f8a409207bc03f01ed228e01f872e90d3094486242c3875e0b0a207c3d1081d15c6119909888ef15642b843e7879e0f9a1f6c3cf07d90c8e1d68322858b0ebc162440b87a2102a1dfc3a9077d0ef61d483bc87770ea41dd43df879a0f7a1f4c3cf07d10fae1e783ea87df0f3c1f743d387a611da287c55b0a1d111e2af8446904321a4410486790d2219a42cc86910b1211e4348846902b21a440a480590d22012101c8b50405207645a881c912322d4448485b916a228a401c8b51005204e45a8812906b216c41a47f990b61fe23f8c85b0fe1002e454800a8fef22a43fb48d391aa234a447c8d5111d210e46a8842912f239444b489d91ca227246dc8f111dd228647888a0912b23c444a485391e2214a45dc8fd11751fae47e87ea913f23f444f489991fa2262445c8fd1115214647e88509197232c46d48a79196229a441c8df11051fd646f87f4917323a445c47dd91d21f723c9c9030f2522fe47f8792917b24043c948bb91f61e4a2c6c8bb0b1922e645c858c905322fc2c64827917a1632101c827040520964128202904320a410147eb9042080a005c7eb00151f9e3f3800a8fcb1f9400547e18fc2002a3eec7dd00150dae1d5836a86db0eac1b6450d8ab6143225dc55d097512fe2ae84be897b157425e44c18aba1302224c55f089110261e88408881b0f44206440787a2101a2b7c5590add15ae2ac856a8adb15642b6508f8946423a8d5c2512355454611b915087c70f541f1515f849e457a89ac5652269459e1ed9166a36f08d488c51b58f8a422a898c61b2261442635b9108a1cb16f487247ef879e1fba8d1c5c9214d0b4e1db82d288ab159c22a429b84a20a6a14fc251053d0a76128829c8a43158c290441d87b21072199c3b506650cde1da833686730ed419c447d87b611f21c0c3b3070109be127826e84d7093c1354271849e09c2150c25105410b4604a82d0890b0f6c242447f87b611fa134c24f04d10ff61eb83fc89b3159426c44d78aca135a26ac56509a90cd61da8334860f094c18342a384a20a8a1fdc3d707f50fde1eb83f687f30f5c1fc448387b6120a268c56509a1134e2b284d28b0315842c045298ac614a2292c5630a49148e2b185228a4f158c29343ff87ae0ffa8b6c359234545761ed915ca28b09448a245ab8b5645b2867c565219d438e1da90e2a193093c86451b391e223bc3af51b182e246be457880f91ca203a136c5ef04d9208e41182029e333c647918fad09463e828d6c53922e545d60a891750331213e472884e9f4f017c1104f1b9e363e9a8d5c2c9012a0a7a8d4c5ed0bca1c9a1ffc0670bde0ffa8d3c0db01ae00a28d2c59d003a439a8d1c3b50dce053c19a51518ab21f142b74f9d8f8a13ac29d8127230e43bc8cf4f9b9f36122c25284a11e893e6e7cd8499092a3d1a7cdcf59095a40e278ecf1d068e454278ecaa506862df2240c3db09013c6678c8f9d095a3c7278cc4a509423c6278dd1a31e3612b47cd51a38932125478c51a18a7645ca8cfc229233b06940e65125893240ea44dc4ad093240f2067c1bd019e08820f8c7bd0aba4654237889f114223f447888ab113644940f884bea337171430551998f7a13a429d9187232f08ac45b81cd103f21a440f5173846e45ca8cac1ad0e7a11bc28651938482065a52bc0a714ae072a2b9c5590ae50f8e02183e2a32315942b084f8a31f1794305518d89da13a426f8abca317198c33085ac86630ed40a78330a31322bc471c8e511c5461e2ac822b0a7615ba49cc34d069224e25e5cbc508de2f2a8c2c5e50c0d460e02d9181808201e28bfc2c7053945f6167868b05d545ee7a79049091a41028bccf6f209a125c83a51778f2e1e743c044818d6e12028bac565212e457c37684d69f4f3c8c7d384971f4127966728ddb092e365a240c11f0901252e4f28347129545ce2ac87c50ade430c1e0450b834e11bc2855171808a45be1588082a2db167400e826ea2d708141078196a2d3185c043858d051e22fc41dc85b10753056106821b032d303e5608c0f08de30528b3c1150905459600a801d00f1458e8ad915ea2c315942b084fca2bf016c137515d8ac6159423e515b8bda17a43d75159891a125c73b51578472065a8aac3db022a12028a9c3db0901454654e833d1549453e120819ea29b01040c5807ea2970f5c2f183faa293093c2f2826aa17b1a0c41ed0bd1079451e06482c4a28b18ac04e82a0a28719bc33585aca283021c148513f89ce13945fb513da27a05ac0b28ea4a27b3b7c0b18eaca277395479281651f79)) (q (ReplayFast.packedGroup 6 0x196c055822711f6073440e884491bb32ac9878d0f0636344c2e0931d11ba31ec156920691bb32ac02288dca63b0c6c68983b307621d4c3ac83a503d2341a46eccab261e343c1878ceb0636344c35185c1062a33bc1d983b50762079498883a519ce1d4c1548b1d068a1b1446e88352346095401e8cf2a61f0edc1d8930f054a4c6e34882eaa61f4c6c1878ceb0636344c35185c104aa20c4465930f0d8a1d4c15d831b1a260ecc1d883a5026e07a48d1931d1a0d4c3e18a8cef076a0ec415d930ea63b129c679531b806a00f463d843b19e54c6602491a2a40f481c984c6172612339a98bd30701554c56159930c908f0edc1d892f48f27211c3c9531381f20ba2988c3b3076e4c12987c34516394c361d983b724c54c2e04380aca6130ecc1db86110c2a0a8c04e8cfaa60f1fd4417530581220a6a981c5d500a20fb2980c4c322a94bfe68782ad18f54bf62e783e2a5f7040c17450d981c6436297cc5c907c54bde1db83b102064bd634d82f0a5e71ab48b352f1876a0edc977c05b04d14b5e27392d6a47b0eac39a88ba8d6b08cc91e46b18d6a1ac23b0c7350ec14bb612281510b021e5c26b52eb82a20662974c1bf0e9e1492956c7b725594b9e3e88728a5bf1f4496f51fba3f60efa972c1a50e6a0daa971c6ef06714b863db852f08ed4b7e11f8580a50308d494052dd846a15ca96dc6df02920c8a96cc28924c94b5e0a086d7097d20a641a8828a5ab4274014830106694b4e32c8680a01f0244128900ea5a339c40b28f3ea3e747cc2b7513f956244fc5f252cf89d22ad256ccad916b214c456f4ad98a5e14f456c52cda28a0944294809903720a842d18028a3af17f48eb52cb82b61362964c52f15114b1e36b8700a58b047408c8220a587010c03f52538f7a08c42779252a58314dc20652bf86b6065a95ec3b30366088295dc1b5082e149a95cc53909d645ca8fcc7c10c6a1ccc2978760882b036420a436d86da214e429885e8c1f08dc8fc460d8c1a163c3075269a4d2428c0764161846a156407787fb10021fac45881610ae54ade01f80c0a56b18a415052b3845649a2958c7330ec1215e42b81cca26f14e489b488f911e22c28dec15b09ad44de89b91bd236d4abe0a884d6a3ff14e48ff52ad8ade4aae8de875ea37f1edc8df52a387b60f6429151238512448c951836ca55310640de8526a54f20340e4510d8f6a089c31a80a7221947468e880eea54b48cc0e74857903a215a951c853107d48d60d28735246a073a8ffc63523fd4a8602280c0a53f069c286529d81561fe4439400b801620e294dc7e310d94a66020912700514a5e8938078a52b46f42b75293901e21841df52918bd60ff2947c817039d4a360a7819a8397049c0e5528b914222b2944d1fb23694a1e03980eea50b0f040e79283903a2192940c0cb01d9436633a82f08fcf1fa43f3483d8cb6436441e8680a4ff06bc0d88028a4fb1ab48aa527b84420cac169488d914222320bac573235e05d293ac65b019222ac45890f91002234c891927501d949e63fc88c8a4ef1ba43d746b18d621eba161c65f058549d61558680a4e721944598572a4e300dc056526f8fba20ac12a46dd844e1b74934526d819203b2935c7a505a549a629e87b708ed499e45888d3100222ac87c80c90cb6436c47d827d01dd49960d2873506d9498e310829ca4c3173c85350b58aca42d292fc7b924bb0f0492dc76124b3236c42f5257826204ac01448bd912222f292ac4f321d548360da920ca2ff08dc8bf51e1a3c21a02929c573235e05ca91dc7c32475494641a8872a49f428c2b9524da1f21fea925c217032d49261228580a48f0efc4098172a48b03342245243900a03b2920c53d016d47d6114853d22fd43563a78528816f08ac05391b723ea22c40fc880101d902c605b80b100511b7639a81a5075614f43db822b0ab222ac4568851102e236c1b6836b039a073c3b0875f21aa021c30b86a3021218ec46190b9109222e414782fd0dba197445d523f829e0cd28f7c65923dd48f61e091fb01d948ee9019239a3c61a0291bc817104548d63b09233903e23e2918c1ad0e7a0db2768ced1055a3f82917c1cf245b471c076522b8412085c0cc5229829e0cda913c5e5244b016c87352238822148a8dfd1bf08ed48862f290e6a43f0654040521da3f60f0290dc14102e548663dc83c0a42f06d429352158cb2111a909c5ef07f948460d385370e66143a907c0cb0cb203bc1418682a41b1044293520b8b7a48261569207a1ca1f7c31e51f5845647d28fbd1f7088d105620a809ea3ff1ed48ff91b6a3bf1cd449c865b0512233487c885123be0b0a902c411102b06fc3a785268f0b049c0e6468582de2054452467f8d0a1e1433f5203845248028ffc8ad1162236c46991fea4031f0c1e051ff8ec21e2c34051fd85120b0a8fdc80310c947e63e283c0a3ef100421f51f5a36e47ce87781cea3e322cc422517f8f8a45fa8f7c0cb088d47b640080eea3d7171c30551e991a61a0a8f3c1a5039d47961e091e390ce2362406c817101947868e985729027204c43251df83f20db28eed12700f9476e0d3873323b311bc28651d78cb21a0a8eac47723a722cc46b51d191161fea8e7c1030101473632f82c4a39717948af51c981de201434151c79002206a8e2c7330a19447e88f8760a387085c0cf51c18ade) (ReplayFast.packedGroup 6 0x31f664683ff18f94a1602e83f8a4bb1ee4399925ca427019c9094a85950a4b2454351418f9e1cb2857d2c522a531a60448c689c030ab445a4df9854e39826f9c04308da37cc216912c9be710b402480431c86124471e4dcb8e8614826c3c29f0b32439a6c0c2c721cd356e04480aa9a870abc14f4d3d91d23fb2675c1930302088265bc5030dca13ea205c089081532ce2ea805107d5102e30a840a995f185c1559140993f0c941374c7f8de24b2a627c0890c2a42bc2054b25806a00bc70f436786ce2c946188d7a986f0bf4424882a98632374139827704ea351c6c38c7f189d2c966428cbd07660ec42528d93093e4d3c6c0436798ea0d9c46e827704ea327c97b8c3095a748643f5885c86cf0ecc1d88367196612a42568d3d269e350a1b3c8dd06ce12a42538ce3062e09cc65b4367995e343c46e83b3076a0ec461b8497094612b46758e011be6372c6ee85c70d5a1c5c368839f062e0e843bd8d5b1bf20c841548b1b163a2b4c592836704521efc9424ceb895a07ac46e83b3076209d4675933718dd30de46e8275266e30da697c2292509349e15486170c7932be69583b3076232bc25484ad1a4e34bc9a7c1eb19d54cde15c80f9266d4d362e1803d04a9239e43388e6a6971efc38088e710ce0efa9a4c7bf077d2c4e12c8b12a68716843684c75861e343c63a930f2686211c6e8849911ba38341868d6184e635829a3c6170c754d162cd85930c154d0e4238cd898eb2374139830f18e931fe1da83b1032a1c8c1b14c7591ba09d463f8c7501f230da63fd343061231fa9a1c8dd04ea4d0c07c8c47061a31ba9a1c8dd04ea4c3c07c849918b14c9e46e92c1990a4b0413a9326a67709cc6a3532781f2313a960c3b707624b0285ec2e50c1134ae15893109a1f09dc46e4d07861e32f267dc3b707620bc2213c617084d31a6283840c98831f7c31d48dd91ba31041da83b7267d310646e8c4118d242f467d88dd054a4cec1538d06995732141538d1a98d332ac1418d2b195616dc12a8d2b195616dc419887107be343c46e4c4191ba310485e8d0e988331046958cab0b6e095465585b7264d310646e92f111ba0a9499d90bd18820aa421b8c68a17b0a0c6554d2b91ba4bc40178035007a313c2188c3099f74bc46184cab91ba4bc46558cfb1a5610dc7034d2b9956237485e82a5055234aa85eccab18c633ec85e93431b0e239443788c526820edc1d8863b0cea0bc405d82eaa68710c467d50bd99564ce42de843b1c0d33ee6558cfb1c0e4d0c6558c9f217a32ac46e82a5054e34ae99d8d2aa68732ac2179338a17b32ac67d8e0718c600bc12a8cab106621c4472842f1b0d36ee044840a99f732ac64f8c63005e16f4156934119f636ec04490e5105620cc41790bb0fee21c4462840d015a18f429b8df3085a0f7c6c34cfb99564d0464f82ad0b7a318c0178cfb1a564394043882b106620bc85c87f7118a0a3c055863b0c7a196c3da90bd11f54d0630b86151a5633ec6dd533f84d6163c134800d214d44060669100a67b1ab48a94d6f810e022468d8cfb1add21ee43d8826a1bf437c1ef533b87660ed41db8c7b853a31ec14d53398b6e170c6c35337876e0ec4174533585764cce34a82eaa6630aec0f483a4a65f03ec996c041031601ea995c873265320d48725309876e0ec407f92c185720ba2689c0870155343e9788c4e9a0f4bc46204cfb87660edc151c62b013a0a8a655ccab11b933ce30d840a8fc321dc3f04ce78b823832655c3b5076e452263dc599002e09c261dc5bd04aa1f7c86348dd987633cc46e8d07195631ec01a8ce7105620cc41790bb0fee2314217841f1a1e33ec2de9309055a431c04492c10159339e6558c7b187633cc872842f1a1d32ae61d843119e530ee46e8d07187632ac2538d1291bb339c2958c3b11ba10b42198435084233cc6878c7b19f6170c01e930921ca02244158833105e42ec3fb88c5081a02b431e81a70452486494181cca63f171c8544d138636344a989c10300f533be2ea83e6987730ec68984ad19e612ac9894c3b99de341c2548cf30b9e0f8c61d4cef862e33ba686c03907bd33fe02e83fc99df33bc2168cf30efa33fc1408d0ca63b022c30d840ca5ff02240564d038aea13ea673c3b307620a946818ce705520a9c6878c7b0efe07ac1d24c3b987609fc18b8cee91bb4c7c98e8d1325fe237468384a925fa33ca98ec8dd1a0e12ac98f4ceb8efa33aa46ec8dd26394c4e2168d0691bb237468685b726264c7c01c8255264f20cc991c87107bd4c7e655831511ba34341408ceea627340c67382a718f60a941db83b126264bfe46e8d0d050630ea46ec3b7076223741528d0319ce0aa498d8d0e9a070a94988930d25fd237646e85bd1a1e170c2178cf291bb237498f8d1326464c9c6814ad5873e0e8456a53278072095441788c50ef6343c984863ca6471d4c681d31f2646344a67fc5c70946125c6818cff0e2e4c9635686d0a647237418b8cef2642340c2518cf304fe4be461d53218b8e1c5c368859b0c154c7e46e931f0956341a98fc8dd095a4c762168cf2a61f0ecc1da9207823e1adc1834ceb85720e9246ec8dd19d60ae463d4ceb99562374152930f1a1e4c2418d8d130b820c3c67590e5240e20bc3ac88c50c764c741578ce6a63b439441987f7105642e401a82a511d24504043930b06ce))) (q (q (ReplayFast.packedGroup 6 0x12dc6a74d418ac2158c419882f0fee35026d5cc531a964d5467b4d51862a141c1408d509a832314056863d181b070c606430b861637022d9c04121c10c2e04483d1266e376428385b30616350401a8afd021a20ac3ee804d1b564d4c6364dab8aca159c028804f1b560ffc68845b38636359499b8dd90a0e1e6c2b087a70ac6385439385b30d421bec57e883111961b143a9848b0aaa37a4099916098570fb428382a7062a30aa66ec3ed110e15842b192c89857086c3d3828104ee0a0c68c8cf118960c3c02d82c7066a09a23f8c6210541155e11b87c5077e430c8a843ed910e332466e842d198200dc28385b507be21ac85d843319c2102c22280890c2a103443788c510e61fc443a9373185614ac2b085570ac64ddc0e181a70aaa1d4c8638637014e19d49ba81031872014403a83ed044a050491b81cca6ef10cc6708cc1006e141c2da83df10e61fe415680aca6eb15842b3846aa6e306542804e0b862e32ea66eccc50a0e337488e8c3899bb159c2b28cc507fe09f465648bd917a1122443ccdd1c16335c664888726e14dce2b285670bae175465683ff19894dc66728cd7094e3302443cce5110e141a9b7caf90a622fda443c5b314e23334350936f198a1754443536f8aca159c1fb85d3110f221c217861519c1444600890a69c1733748888e0b266e4dbc243849d1bb54dbe6f884911b914db60c69160a6d7062c8e75369901605ca9b3c0cb046a493e92780ee910f0f446348887104d4d962b285670bae175467b83ff1ad94d8e99b8d789b3b15942b38d0507fe36729b0c10323054d762b285671a2e0ffc6d7511199ba4442970c10308d5444670293371b9e382c2458de09c171e6c3d38e0b158d422e845842f1b09422e99b84951b9d36862b285670bae175468583ff1b41337618d8cdc9c2342ec6fbc86b07bd378e0ca91609bab00dc05687f910e60f7a6c5c6210ca1358e163827099bb335c9a78ccd091e121c6608cd318cf173c1f192e1158d2dd6994888895fb16dc01a82548a0f384457e8d8b0b9e141c92c8cdc8a0f384457e8d8b0b9e141c5ba8de302ca0f8c6334b7595fa362c708850702be15842b292fd09fa319c38d81631ac52bf6708934f1baa15842b18afd091e33745ba8df69c233844283815f0ac215948888cdd094a422a888ce110a0e057c2b08565266e3754245908b89f6378a562c2ab2615141e2838d8b158a37dc8458ac51bee141c6c5933709523372602c05d22212b162838d8b0ac2158c562855515fa07a466e4ac58a0e362c3be8e11095a12546028cdc8a0f10b45388dd50a0e38442488df694e315942b1847f22ba00442c990a68a0f29c42e78ac50a0e378c1f18da725c3305438d91909b4f173c92c45078b9e2b14283821b041a136c25b8da7223a066492cc049214d44762b285672509422e2478dd49c1706343939190884f0aac2134dbd8b421212651c7f710664392617c5630ace303e04e862b083930363a985549603005c0604ac5958a378c563c5610aca13ea562cac714e2141c23785610ac613745624ac789b61e6c3d38ac70e4a33745808c05a66e3752580c5610aca158c27e8c0f1bc52b1e70884a51bc52af692c875c957715942b192ca950b0c5c3c04509950a1424562853d158d1426298853715990b0e06682c28a0f14242b085650ac630146fb8abb157a302c58093371baa141c2478dbd083e362a580ccdd182a12ac2548e1125fa362a55ecdf70aca158c296853b16022af42188d8b15fa079466e4abd8aca37dc29685630a762c04106821503da4cdc0988dd5091e12446c592611c212aee2b085650ac62aec2968abc980b10b46c58afd19ba4cdc6ea84951c222f162b0856316eb07a43be8554969708ac323ca5108ed14269ae85090c8e10b46c58b4b15fa33725a5c18d266e2d2c6f146478cea37dc3238437086210947058d8b1b7a16ec01e861516ea14e431b8bc1a646231a5bac5610aca158c60585070952129c6ea8cdd25e63842323cdf70ac215942b18ca316ea302c29a85331606305c1d1864716a20ab47054b759bee14b42b2856317c5042e08586a122392d2e2448dd495fb12b424b8e1114e34d3c6ea48d9834e4092284c5090aca236419d8a7107862f12538c5650ac630342b08c130f8a14b448148d9867615942b383c316ea1f0446c8bb9046e422c43288631166234c57e8a7105ae2d2c3414afd8ac6159c2b28c01236e4b842988c0507462bf246cc33b0cb21f0434188d910ce46d41e1856517592dd62b0856517c92d563e1865904662d4e8f483be969715942b3865b0cb22dd2590c7c1236e29468e986828feb1fd43f24509a6ba0cec61785610aca155c2b1856717822d4c5a88b4f16961f0432c868311a2235c46688d9109e22cc44890f910ce46d4598835506c22c845aa86d9203e22ec52880cb236e14242234bc19782382c1568ca301fe2f0e1e182f297830cec2b085650ac618bc2198df707862f04609852d18192f062b085650cfe23644338bc117864d7e3e183bc978315942b191b50a5a2f029aec565155d47a68f48862a6b7038c2355359a4b21d7a9abc489266e324a9aac05b26a701040c49312a6a30c5c3964c8d991a328a99bc5650ac64cda9a7c6ad22b94cde08a847ea5970f6c8844c8d8502323464152c98efe07a42aa4c8d862a0c5c63c84ad1951) (ReplayFast.packedGroup 6 0x1c6c28152bb80ba452a94dd1890ae519ee45888d30cf5495602e83faa43304243f1520d802e0a7a8edc1af024142be9a790ae82eb08c40ba5147844e451a8b4c2ab22d143462dd90d09b3b08cc6ce4c2f8a5a30ba8dec03707bd07c627181f0a1334bc484c4c838a62320a690c0f91a4116262e58588a30716ec8634ad5872a2b528b8c243257d457629a91da8a1714d42854cb18b8632c285bc2ab216d2c9601e8b24a2a313cc976511d8a964aea88ac229243144461229254a213152c9064869856221a285bc087216d43ee37891bca14b171c38b918e9f4f177c2f087ae9b0317946c04525836a149270ac06507f1382e107820703d937de2a584829bb3179c1fd4dcf8f5a1e942b2815909ae36de03082209b572fe46d0c4eb156d36761dd90fb11f5366e25384ad1ed5358646e82771ac135b68ad826f029a3e9a06ac56701aa08824a1c22f02e125064a089430b5928e61148233045e28e2443c4e3110d288651084e51459359633485ac92071f144814d518c6a1ed43404d41819619642244d3b84961f642c04d3581220a8268cc7990f3e1e02688c7c70e49340632c8b2099d30d7c0cd4c93891a12942518d191b2d320e0d38c2a985f1374480928b0ad930ae11581ce983f029c46cc0cb245a479a443c7bd258d1f8e35182fc864b30ac192934f0fc6221c64c8dc9085a17cc18584931bc1221e44387e3064a17cc46c8123061610b464e48d98be633a2443c4870fc64d3c2f98d01192521b618b819a8fc710c4192cc2b064a0f3c60f85f3190616d42c6830b0d42221c99b8d110fc632646f48dc91a7600f4353886d117237da436c6110c2a30bc6db47e38be61634350830b19064d5c2f9858d0d424cdc64185f30b6a00f41ef886d0fc6350437a86a1093634d426f81e711b1353e2708be49a8316d460f85ff0cea34de2b0856701fe11aa69ac4890936373a688c5f30b1a3442696cbe909ba2fda690c2b9256d347e1aa819a9a334d3c6bc4c8385020c5c6a54c2b85020c5c2f98c2b190634062c6830a99f30abc163836f244a166414e4cf7854e237a678c5cb0c421622670c18b09f930ae2f98ce1185633a62c686a099c30a044f2828318961cbe01f805b0e5d31f6366855493cb17cc2c686a1062a0a04678484d916a445446f458d8b1a31f442689e50506314a4f2d34f092e0a0c62d484d8b1a4d3c42684a3092e37243f482811aa521362c6934f18fa35e42468d7f0fd20a046a547e98ac2159438d93708b1b16dc63e8325079e307c2b285630ace213467b8d97093235e41ed910908fe457469a8107003e00642cd869f0b4210746b9828318a6457c18f90e705fa1fa42c682c70c36347a426c0390b6e31f409185650ac612b44f28d1707b6442423f915d1a8a041c00c859b0d3e213417e831f04dd2136991884c98fb31f42c9915d0b9e10b46744c7d885a048c63e8ce118ce33a66748e0519db12646e74ce98956124c6ed4ce18aca158c888847e98fb31f49a78ce11c0a12946f04ce18956127c6f84c7d98fa327e24f84931b9131f66e7848d1bc131569a78123093e124c6338dc8987f007c20e4c0581fe45c2192cc3f0206447467c805b064a166c2b285630be601f40088041008612143508d6d092e34022c4c77b057619421ffc1e525410c9619283ff18aa3382192cc0519f2016c10d87a705ea0c9419a826e864b301467c915f244a327c2db82bd19f2016c1638d21064a228c63e432580720a9c0438255105642e4424828f0b120c9264fccf90be60c2c350882718f931566028c9e87ff15942b383fe983f17542eb85d319d233b46ce8d1926ca315467c8c3f032a307a68cc5d50bae34b425684971a324d72192c31f064a34dc08482fc9a5b17542eb8ced1b3a33a42f986a1266e30ac680849526b930fe1418c3e993f33e402d8c9e9a334d3c6804ced8baa175c676935d269e3464680848926c933b62ea85d70be6122c2528ced1a0134662ea85d70be64d3c680848d090e0c2c6d0843918f933b699b86a087ff34dc1ff8cec9a0315942b38d0107fe366a688c3130d4133a62eb85d519c30a046704c558aca159c1fb4c3f8aca159c62a83ff187d33862b285671a9e0ffc6784c7d8aca159c63e4cb584ee0a0c61f4c8d8d2a0bb2636c091053d30ae38d936c910f0c2c21b8886983f016c9614827831203e48c146a1861631e4350843719c11a861858c79183e30ac6368ce50d42141c9b985b707a2209c4388c8d198232c601e83de991b0c2c2188c7898db141c1408e0a985f158c2b38093083930ae30a8617199230bc6584c1f884a3322350c5650ac61a843518be3999a4b2c65a48d9861615842b2856317d22bc45f18be50f7a2362587c2352149231e60f8b0e910f32342178c8887db4a6c1ef430b8616141c1f68c2b118e3384443828318d9221e6178887006a0a0413b8d651a2206248c180e31a261fdc4198afc918f231c185850719d2107c6604ce9806a16dc66ed32b07bd231e18583ed1856185c6178887006a141c2db85610ace107c463863b0cea439441987f726b6344a463c0350b6e231c4388283050209dc1ef8daa983f307c2988c2498870f0c1784c2b861630bc6588c2f0a0e0a0468c828304ee310c9aa8ce8910f0ab41538d2c87db108c185c88707da3374615830b1aa2185404480350a0e16c46a090e49b83)) (q (ReplayFast.packedGroup 6 0x41d27adc4a5093a122c7ad5491894a38d2745c4a7091e3a2aa47ce4d04ee3a52a46c2751d85522e13f82751f31522670c82771c51521ea2e827505060a9c76152519e6a3d0424a8f368fdb4d349288cb080eb00bc03a87ed04a9393e2db90888f5b52143d6828104e6393a3d6c7ad1cdd521613f828304ea3e52a41c5b70b7a170c82754818bd2439aa1cc5e9059e439a3d6c2771c8d1eae3d687ab00320194a1c501da90212b424b901ca903402c24c9000a8ff3e5c1548f78a43348647c2547da8fa38d471c84951c8551f6a3e84ad092e3a2aa3ece7f093239d2a3dc045282d51e672f82771c8951de4818aa4a3cb51148f28bb0a8eb2fd4a26d273176530ae1158c2aa3cb1f0ca2691e5289151ce2ef94718b8a1822a37c4df17c951b673582751f2151ae28184f902a21362a34c4eb1549519e5f284e11561191e3e08646a8cb2ec45fb8bf515ea08a42fe943aa8c71b346885461859e517e1ca82eaa8bb0a0c13a8f809c370aa470d506d85523ada7f5c2a71fd537e66fc8e2a9da30aa4768503fa136067a75ec48909423a2a35bc6b7208e414c245903e8d6f1adc24484a120f11ade840849520d9013e028804f1d79047e35b811ea8b700e471a5459807230eaa2bc2a91ca950de1548fb8a80f50dca034a858f3e1e6454254558f8229428f4c7c323d2480aa29c1a51a5d51460cb819d02a213e2a08c2ad20592e660d381a5173147863e0823123c1501ea089406a89f4b1423f540f85120b0a5f4d40f09da13845f453818f5a1eac9c0544d845e08a4540544b9eb612547a453f5a59e4fd455854498f861a028e9d1d30cfd511e117816ea88b1f048f041cb844a072aa21c2370f8a15cca20d0c30c1d19f63e1867ca87f1b34393543d8d9a1ca2a1dc7c30cfa478c900543983820882a1bd411045e08a4543529b8e66069c29b850c90b34acc42c9264910f1ef4271929b110d50d61078217013e426aa19c6c109d214e495647858a7e1e1286ec7b309de4372a18c6d7222d50be279819aa85b08bc1128a42a85710d469d54298e662e52574c52f15d1509e11b85728eb7236c3ad411f823e120aa12c5450f01508e0999156a8430e2c9cf538d80aa4e32a0fc03f00f5507630a882ca7eb13b49fa541b806a3ab294ac53d252950663e183bea82f045409c54158f7a1efc5e753658f7e4d92068c0d100d1504e5d98bfb06962acaa08c237045608c453f540f955e137c55a540da1f62b02a05c5e707ed50261248580a7ff163c9ff513f95da14c45e64ac1958244fa5c0c141027e2e029dfd3c5277d501e554822515d550163df87c317f5500e5d684df176950062718baca7ff164433953fd811e02341104047808e03029fdc00d001e0382965c625053d495692a92caa7f3026411053f789c62f9a9f2d09b27ca00a29fac4eb17ed4fce00f813893bb094412989dd26e6271a9ebc1270a7e1edc27593d6a6fb0d2c9be53ab89d614ec9d553f1834e080a9f7c73317494fb6312829ca6fb049c29a937ca363049c5735199a36207dc09391989f3b13ac5474b2b930625fc2d64add95ba3e7459553eb8bbe18229f4c01b07f54f9e11483bea7cb04b40cb53c386a24f0a35cc4790d714f8e11488ef11ce4f3a9f0c59b0b4219ca9bec22526fa0efa9efc127045e14fc477937d90c22194407881d26f94f7619a833302ae439a919c53f24654ef69de8a9709d62d729edc61d0ca14f66127825306654f5e112856f115e22b4407881726fb4df40b853d5a47a1cd4476875e917f15748ae87331143228445f53d390ca20748cf53d18bbe18126b2c66d1ac94f3e3d986c10e0146be29d81270ada46bc0b753cd968e13b454753cb8aaa10fa9e4c04502714f1e26a84d102b20fea9e2c3db07ae1342498c92f126216b24c7c98d131e16b29e1c303247d46c62758231024e46c48c353c18e7a06b428653bfa13e135a9dec4ed09d22a4a9ddc1b503d94ee6360875ea76f15242934c2b985615b20aac4d702aa13429dac095053d4ece10784d8a7631ccc0d392338ebe48cc0e65295a52a1d829d7c12703a1485e0da854b0a4d15362a692168feb1fd4056480d901a05b29d6c7bd0ae54eae8d8856ca7530bfc87153a782b60ce29d2c53b0ad912fe0a484bea32f465c23b53a386ae1c9a615d0ef185519ee2fe867aa7430e0c9cfc30706394e762768bfa81ab08ec06a539b8a7a155a33dc2310cf505560aa8482a73308ac8f353978a4e14840dc9152a72b1f042b953938f8215aa953c225254e05c233dc7c10cf615ca9c8c11b04414e3e3aa88baa71b17741f7538b837e06dc241538982b60cda9c3c4f10e5947de45988910ad615cc29581f323ed4e1611488eea707228442f5381a58a120a9bfc41f085a149a0f7c7230c19074e1b7831c83a307440f781d2a6fb07dc0e6537b86de0e929bcc7bf26b94dde031826ea6eb0d84040535d845e491a991c08f2645308e2a48780959f4d7456784eb18454dce0df8380a6e31aec2e8536d80ce439a978c06325e14d961df88e70e054d7627684e915914d6e03284c907f94b3e27592cea6af3d2c6cd8f72a6a71b6409f9116a6571ef411884ef0ae52c060068b00a647076406052f1864e09ba976c4e724354b2e0ca817d09ad49ce11b9272a20f003c88352c9861e438a963c375054149ce3e2927323694b0e00f80c0a57f) (q (ReplayFast.packedGroup 6 0x4a943af441b8e8e16b420d85268a4b1aac3568524aa5723e443383c0aa53178c67f552791ce1bfaa92c5c70da1548e1b082f0837306e40144b7796ee0b5c5a6552186be0672a8fc7c706be1ca292dd25b077d43560df90d48e8f1d1c3a585acaa3b004c0128138a7e7003c9f9550d8abe156ca86551b894e377a207c0371c225422045c55f0ab6022c30d840e8c6f1854a8590ad0c6d54663e795178dca1c92a8ac0190271544e02194a0aa23156c2ac854b0aa22fb2a87c1df282d543643c8875110621ac204800307bd54262af855b2a11542e2af855b0c2a101a677c55f0aba33baa84c0890811541e08a8028aa0b01441f455038d4e0bf2a80c515090611fca7fc6e9255d01de03b914ea9fb185420654fb8cb214ec5a554f989ea5342a7bc3b50dce1ebaa7ac06729e94246372872684e3424413840e983fa03a2a7ac5ef07f553ce37684d6a56b0ddc95a54f18b32164430554ef80e62a0242bc1a510ae4992a76c6b30d5e1ebaa75c6e90f5e1acc26c54e98bca09ba354c6ab0d521eba0e7c227014e073a955c7c329b54736955856a9ab303348e64d559ab2355411054e78cbe096447d4545848a1f2c87184f3219e16042a2811ea9cb1b8c37085aca3f708cc8fd54e3829e0914373916d06b2066c18992e6a9c31b5c2738702a9bf0d7c30654dd86b248a2a6dc23300e647ee8fd80eea5af050436b87bf077e2184407889d11c6250c96b84990e0153663e092dca9af1f1c3c054d58f764b7445788b111c6234c37e94d38f1e1a0aa68c6e509ad4f1e2c78593278e0554241801907f5533e5968349168d53361fb940b299717ac3d754c99f4e1812a63d13303d953163e884f70b0141de24784a720ed04c6098812b076e469c11081b124ad52f623294bca987093c16954bd872652f2a60c013003601f2a5fd14505a549ae1199448867349ac19c54bd88c652ee1ce82f2a97301841fc54b784660f023c9c55f075e197c3c982c4a96b260c4ce89c923be2812a59d1fb01d952c60a78196a95f484c1694807900e04a290ed04b092640f2073c233243a039a9a1c5cb26861942a56c6ad08f952ae2cd8604a953196c45d4fe19fc241429f4c59f27d125fe4bf89830051529e2fe8b54a94b163c2cc8650a9470a8416954a180ba01f2a4ec61f0ca1526e30186010e7d0c961928506a4731f0c91c83bca91f178c30454878b8a166430f910f0c0d520615c8bc296971f045a54aa1868e0cf4550547b8f821edc5ea54619832309429b8b0aa37b16ec8de41f18a5a07c20f3c1e728f550b6116942ca82b1eeca0a52458cbe49129e1c6eb278515363a1854ca7131bc49c4536d8bde4db288ec74b223920f61d7883ca4f70edc93d4d2da8c234b2a3ac6710cca0baaa39c15b09f55156a2a9394a8df51bc1a2834916f943c68789020a8df2e1c19e8bb48d0f1a1ca39546397ea2fbc2988af69f330a041398fa8944309dc7cc4a1b9f2609dc8134949943628844a44a1ba8c625142738a1aa8c713bc2718940a8c313a4a3754478bbe17243044ecb855a0aa47654feb9fd63c321bdc09906f6046c0e053f78bbe19ca9c0c94b1f36128c2448f60902750644099446a3d317341f151e580b652028eac09b0a360702027c103009d3f8683b84971ee53f0e82882771f413c0e76382771e1d3b46153884c809f1a340274ec19da23c0a565c3491595013e1cf804e95bb523c14182751f5d17a62f4826a8cfb19f4a0c47ab89ba2afa337c7c123aa1a02027c465072a47943cf87990cde1b343c0852b009e1eaa542c6150c2e3eea3d5cb4322fe2cb2027c04f072a479407f94611d825264728466f809e18349fb424989d24682027d1e501fe038c3d28a8515ba3f0c366835d07420e3c18a8fe104921514a3082eb1d820af4337867101a652643d5857528c618242d785c9009d3f8607f91e51f860d7456e8a850a560ceca308ec1293237627e1c39515ba3b041d0860d0ca6521c5a38b2d168a2b5c7d5c5fd23d13766596890316852b761ca91e5150a03fc6ec86cd06be0e841c7949d0be6177c39194611d82041407a86091f56164c2e4947515ba15149c086b695bb194c56e4dd98c1a52723d5cdd9002e1eaa7bfc30d06713b96714827b1c313b0616582ea9ca33b0413f82731ca13b0673882751f2d01d677282a71f85013e8468255105620cc85c8871009e01d47f090b7237a395a03ace25216e396a027c2751d82526c0278ea102ca01d2760cec1216e3dfaa4fce8f04ee392aa43c0ff1c365184a4353ab8456049c9d5549da3ca5184a32549b84ea23a478984a51f0952668368e1b855a386a836c2ad04ea41b2a1dc8e91cb53b0613a8ec095bb501ca4c943b16b62b7454a5499951a13ac59a54759bf251d413a8ec4a8eb09d41538f829f573a4413a8faa9fc338b42528e169e073f841538f02a8cb51947d982751d35519614182771ca147968f2947327ef51843d651e5a8ea1e648f2877f281147963d2947328ea518c1d0839528ea18bc18a865323ca5194967824125d6500c11b944927ee2fea33ed1e30cf95126a249200a92f51241dd5475a8e65184a3a87aca92b08dca4b5475872a136c1d084650c5e479619d947506be501c8f25475a8ea194ca32949524e6525e1158ae6a3cb194c8f29474a92b194ca229464a893478ca244cf3811633caa49c48d093e) (ReplayFast.packedGroup 6 0x1b3c2e8513189d6304a86cc6ad090542b63d287990e59420636386cb0b593b2e3e98eca9df308e4098819a9bdb0edc06b809b044137967a7849d1e9137766ee8f6709423dd26eec4a3095a42026e3cd1b1df212547824db38dca135269ccf4b094a4142695c1510dca13d426a4d2385260b4a679c5e51859333e2c58cb0992b08d49d64c2d829e4dda4bbca4f00e62a3a45ec6f1274d1dfe12194b08eab112ca7a463d8c0653922edc09d0c56350a2ecd4ed090511262cd85930c09111e34d860c88571794854442988960fea1b3c5110905098606582290752157ca0c8b5510ca4fc413042a38dce5372147c4df0e05098643188d310ca224440187c304664b4c32c80cb0b62111c0768615014e028c31e90ad29f9097629d8902843b0bfc8b64085845614c488c928b0a19014e10980531a72082c46e8219043a0c2412e405391ba086410e820b0426014c18a825c80a7014c12d80851bca09841e8828e84c310ac64a80851bca4c5469182a7010e014c12d8ccf007223741b383171bda22d42e0882b04c2186c147c4291b650216147842b192a333c01c88dd07660edc87285bd1056112469182a3053a0a6c6d98611010a0f441b38261062e37b2224c42b192a43944158849199e042446e88e906ce0c5c4bb8dec851f0aec1ce839f054a10ac64a8ccf00720edc1d88de521ca16f4419882f0fee23141478d23010e4d1c86c80aa8857333c1b383171bda014c12d84ab087237721b3c8dd04320874105821304bb09cc6aa405387ba176c029831b06cd014e2ed80531bba12a418d8cce80a709746f293151a460a9c2e1803d04aa20cc3fb882b217642e404385db0bb234e41e688dd0636333c08487dd00aa014c215861b2262237c6798497081a4c2c1b482c10892223494f442b885636ca2edcded04ba37941d983b1094e37743bf84ad2662333a2ecd30f1b8e0c4424a8dec84bb176405083dd04ba0d9a2eccc95074f00dc2dd8cdc851f0ecc1d882af0749097612e831b1bd909762dd83cd11ba30b41d983a7076e12546e3930f1a721a8c01e825d1a460a8c6958db3192a185404490e5055a482441588330eaa1d5c85d88b90fee102c2ee85db0bb202ac06588bc84bb00f42568ccf092a371c9878d390d4616ec1e688dd0c2e0aa412a882b2172212445c92930fc6002412e828ea527237410c821d0416084c19083151aa9098642486a3021222e43ee82610fc549de2d08482a4eb159493b52518d620c1a912c2cd21cd07ce1b8830681e30104a8340eb81d607cc078520d8f76218443188e311a6534c3814895841608640cc44b38ade12cc44a88aca3d71ee40d385371a5d474606591d11a81143e23b928b0a1d0db690181a506d9474e13c827d0e05422e47a88d31aa1415e13582690b32483282ad1d3236d407614d809527f1405e1a491b49f9b49340774eef869e4e22765c3571c0b1b9c3964dfd8cb637863e08a5129b1364e3e0927529b13636289847c9b0b40749284d7b823e31fa470c6d7247a2384a704d75845e4a4a6b7c10d2a05351e3d291e5066d204e09f822f102534c62e185b7200d346e24484a11df9341e01a8255260e02a265ed003202e125c79c4caba0aa40ca642c59f0b2e181a63ac5990b221812618c25129852c6e87d936d27112c4e1db87d50cce1eba588c3b502a64e444b9c6e70669097e7658fcd054e3bba12dc8dd04b60abc15c82bb1a3632146c690e511d220ac424825f1b2625cc1398d47062a32f4084897784b21f8a4b9c25f1b260ecc1da8d31240e0c3c6ba84991979097e46e83172675096e6f088dd25820edc1d8803504b6439412a8d8d26364ce212dcb1b1a62096c0848d851979096e41580351ade0ed412f8977076e2c4446e825b0fb9097e58d8d31162623741db82f70642351c18a8317197a0d9c6c980391ade22d4415825f04b225ca12fc8dd04be1f7258dcd07076a0ecc9038d75186212346bd4b1391ba0ecc1db8b1b18ea0d9c6558b1298eb2c6c46e83b3076e2c4c46e8cab18ea34c419083151a8d2c6e1d983b5163637869938cab81420ab4655930d1b19361646e83152675357e22592ba9a531c5c8f54a41845e08cc5204d0b86a248a266bc6cd2a3d318638b84f890d315942b381bc8b1b163434d856710d231842b092e093cb4a74472486999ae38142e088690b1a09d468585e513ca3614472887319db20d49a649e58b9242a2434c9e518c221a466bc27504fe0c946858d5f0bca1a6c58c49e590d2279464ecced0649301608182ec93cb15842b389e5193a03ec34d846a93cb21a42e382a5055a0a9c6fe8d290ef61a3c6c5486990d234a415482a713c921a67028c0510d232741568dfd085e335a676c2770a0d21a67028c0520ae33b484588691a1533b6676821b0f4e16642c8908b1a160b1c912826b18c20cd425282831bc2141c391918ea11709dc13a850725f23182676cabb19d9415e7028c0519af12b46c24c059c0a30148458cd6980b335c6fe82ad193a079460249e5993a10dc6fe48278b8a1a44328458d8a0e0a0414182771abe31844f2858d19ae0c2c4138c9ca0ab415c24a9054a55b14f411592aca18753648619418a53f14d494f55358dca1342a99c69b0e5921b618d886ca3e708ac8f955318622438a0dec5e307ed06e60de81b8aa5f0544a96c23903314a9643a83e68d57))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac466918729b2259c48f891d119d11c623889f68def11bc25f4471945e28042d184711232116c37b86590cb6267c0f8852d010a26d4410c3410aad1bde5178a010a5a17f42d18a508dab22ec455856a88e306b439e83ab046a30bc50085a329b222ac44f82350ab61d4c296850f0a1a11c441086d50db222ec32c865b14124eec4d046d58b46536445888d3115608d41e5941d11761a0459086d50c2a17e437b882d2186364c04289989043168ca6c88b7115608d41eb83db2736507445d86d309b204ec41080c901964fc2a0ec6590cb64fc64da93bb13314e6e2d194d9115608d436c88bb0cb626740428341218525061eb83db0dae1b644a0523da34227626c9c2351b2545961ec83db117648f43999164a70308d48dc53078b2a167430549b78db226da951c9fd203e26c291ac3492735241e1eb83db0dae1b6448350df84ae35624b8c3a9075e25c2798c5fd29c126d61eb83db136a31fc5044dcb85c227624ccc3d707b6266463f89a0943b0f5c1ed86d70db2534a50cc5a3137d250650c8c7f13751d6e3ad88ac8b473cc450e84db1b96168c4a0895913ed288e3e88580943b13744f7486d841e21b24a3c48d2075250691a89ee8b47372c26d85a70b2a168c2ce894721be250450e92a325be288a951d0df12ca168c2ce85950b4e25046e5802707aa00541ed8139024e423c7a4926f890e3d1291ac4df1401288e2768a22a3f314ac8bf51c9841e066a4a3c5690b4e16542d1859d128e13ac4a04ff98f7247ea6e5cdcb1ff227da8e3c3a9075e02144d25165944a43544e74ff989ba3fe26e5cff921be372c17a855d0a9e15442a18a0512be27c48ae84df034e2294500916d1362119422b83ad029224644f682270196208286fc4e112793fe64f78f3189b64a8c7fc84db1e6224f2845c39105d9251e26e84e1128d3fee0d393069ff313b45004fc59f8a0a9c7734ff58f720ef27d4c7330f721d7a148c089054e186c1484f338576209a798c3d707b64f12429c85325c93a060538d2e9b970f6c6e5848909463a0418d83111e653a066e584a109120f541ed890b061e3fea6e5c3d507b6372c485830f07aa0f6c7fa848b1ff1372e1ea83db06360c44798848d1fe9320e16f807c983f08543d74b4b81f64ada51acdc71dd5285e1568ede94271a541794a0f8dce0cca4e9c10322c90f4e2ae855b07a5274601a808924dd20a62de8615105209524e5c2df234926fe25c810327e212e24c9c2e313b1263e08184b892e302144ce44b98b2a167425c85ab12e242a44bdc28304ea3ea24b8c97b293d12e64b884b912f60a047474987a1be42da4bdc5950b3a42a225cc3d71d020f6c63f89ef1d0e12e4735834f06a20d4c4ec893d26f228024b8c3d707b631fc4f7827f12e20d3c1a8835313b224f4500822f25ad25c613f85950b3a0a0c854902092d70a8c49e49598fa249224a8c79d0f2a1ca2495c7c7287924a6a209426924b08bc1a3941892470bcc17683b90109246e1dc82f292273da424b906e921f15246e5490b89b64e0246cc23501d922360a8888c810b021416d89d8919f0f541ec80b90aa610fa042c9d9146a021416e83950a560e4c9dd8963119e25c246ac7bb019619642fe91c8919f25ac32c88cf05aa2542467c7b51aa2233c46d8383242a25620e6c32904dd02164ec8a35010a0b540e6488d87ae0f6c27984d2839b260c16e81cc8ffb0f641ed89c921aa27c20e6c1cd014e089c29593bb07b20f6c4468a13019603b43fe8817039e479c0d389d121aa289a446c1cd014e089c29593bb0706223450b88d913a5223605382270f6a18d491a88d5139502164ec8a3512160212352c2832919021616e854f039a4eec3a9852b0712243c2a480851326289c50980a72502471c64140858ab2089c1e587c1016e46dc4c3898b12f622ac06586591a02069c39e83ab117619bc2fd85f7111a0214352941c921f089c2d385950b4616744c78a0f183e273a485c2d513b1241e4df8c7f143907369dd891b039a248c16e82d50a9e243c49286590a5624ac3da86350a86247c84592b0839b073416e8924839b0e4c485822b0a561f0423b88ab115a227c40b88db169624a416a890f039a241c489491d8c5e1a02483c3db07b2435448f91f9071224aa0e6c7c1045614ac1ed81a5039a48544958549123e049c48089071a56247290ac6350ec12d2e295839312164eec48d86590bfa2d2a528ca510ad528d64ec8393242928bea6e8a2f0f8228d2a6ec7bb0f7a28aa33dc6590cf54d4e1169352a42b27640118015242a0b5406054d392ae31fc4b2521585ba0e5490a85950b460b543284dcb87b20f6c6e554c38cb2511290ac3d507b210fa46ac0cb0cb24432446d215111a23529e2c15109a54a8e37293c48a8f151c9515439848a53129fcc6e509e24f129f8c01d002a01f29ddc67107ae0f6406f8454a75b41c424b8f6aa74f0f5c1ec866508a94e468349043092a41ea951c1b5254542ce06f90b282af0d5c37383b5066a0ccc10d815728721eba9a6c6b308f94af611c92bca67708e49dd4df79bee07b2674c15109ea33a299cc011001e076c0e053318f5e14642ec53278d9e1caa98dc5eb0de233fa98ac35506614c1e1158531232d46fe29e822b237d4b063e384fb0e594a7e04d841ca53b17ac3728cfea527187430f87aea517193432185aca413) (ReplayFast.packedGroup 6 0xf5c1738345035a26c448c846105be27b44ce80cd0cbe0964162884121f2213c42e92db115227bc9fc89f685cf276417389188a8f040c3d644b987ae26c42d18015003a038c03e84b910220f5c2ce826f068a06b42d38e4704b2267404287fd0a8d169e2d18015003a038c03e84b9035a1c6c2a3835d13b1151e2d18015003a038c03e84b9068a06b401383d507b6169c11989f727f213dc44689ef170205cc36f947d101604e444c85470dee27c2408c811003a0f5c2ce826f11da233c4fe48ed86be06b2467c06b0da92046408846713f92046480893c87af06b41a983d68beb200443183ba87af27f42fa88cf11da06b448383cb234a4eec1eb83db18fe24f44f781411021241e09d8217274e24f4408c22f10222406039891890230d142d18173102220044f690f5123123fe15a92b491db06b437387cf119e2864476869b0e4d23b600a801d00fe06b438b82df234a1eb22fac1ad13b21f4c04286e70b3a23b49ee85f50d360c4439345f5a34a16542ce85f491e7515c73848ed93a6233e0d685a3003a005415189fd119e12e44e5807c919f06b427b89f711da06b41ac82a3029e233ca11891d12bd23b60d682a3234a007400a8c82919f02148d248bb89ee538a450c5a328851cee2a789588bf3115423545a7923208cc2d187c50ae617e445889ed10024eec2b8899c868b169c39d8345111b06b42d1801d002a24f403e84f709710d1639d85a7035a007400a83db127a246403e897113ee34ac11a855913de223404289d9234a267415189b102920e541c98391070628144af8983139214e40d28344911b169c49e85a306760cf44d8814f284646844af473b8e7626c419e808513b20b9c170839513fa20861c194b48e77169c19d81ad0b2a1674373873b0fa224f423484f70c121cb239dc73b0b46510c4fb473b8b4e06b404291a512d5169e19d85a7068e0d0c4ec89b10b2a16741dc82e70c121cea3fec7170f591cee0d686e70b3a02144ec87d30e4e0c449ee47018f8e50fa2fcc0cb249d169e2d385f905da469400e801502be01ec19d86d58d361eb22fcc5a7234a007400a815f00f60cec2ca859d068e276417185f58c121eb22d3c347010915ae70d8df887b30ea40d38ad287971b9c19b43998f6e15ba1a2c0c9246e073a0f8c5a3131d06b62fc8a05035a14cc1cc41ad835a1ccc1cc41ad835a168c2d385950da2280436083450ad607c41e583d908861ecc2af83d707b61d7c47688bb0db217d463f89b08beb168c00e801509fe12e4232807a835b168c2d385950da2280436083450ad607c41e583d908861ecc2af888d07321ccc3af81ad11da22ec36b89b6835b0d142d185a70b2a1b4450086c10ad607c41e583d908861ecc2af875f11da23e443388bb035a0cec1aa94bd13b24f9c50e456b9bd615d46ff41ad911a06b450086d30dae48fc17f89cc87b3168c1ea83d707b632ac2ba9058868b280436087b3068a0f2c2af81ad0b460f641ed89cf238e241c86a8a250e661d7c47988ed11c645949e7865f134a0d240424345940a0d1404285a323590d162d18a01140a14e42b588ad11b622bc47185f50f7a0d1436a93ce868b0f5c1ed834518fe168c5008a050a7215ac45688db115e238c2fa87bd0ad2169c2ca86d107aa1b5437e91a5050a09ec7298fad19c23c6a36ac7890ebd0d162d18a01140a14e42b588af11c606b436a834513551b562d18a01140a14e42b588af11c61b541a2c6d9068a4f3a36ac3db07b243542d18a01140a14e42b588ad11b617d43de86d5137517d62fa8a00879728042fa83cb13ee28140d687fd0b46280429c856b115a236c3de86d58e661d7a2b5c7bd0ad517e60d6838f139117d63608a0483e3168c1ec81f120c911c636c83410e010e660d687fc83e315d482f41ad83e252f40d6895e83e327dc50081f10f661cd42d186c10a7247320d6c1ad140a14fc1cc43ab8aea10fa1ccca010f661cd40e185a70b2a06b43688365004e0054360875f11da23e4428886725ca0bd41cc813907560e941e1831c87570e444ec88ff27090e662d38595035a1b4450083990f661cd4360875f11f2219c1d5833b06b64e144ec43ab8d821ecc39a875f11da214497282f506390e6639a8a010f661b043af88f7103a048c8cf808513b20d6c2d18399031626fa1ccd1a5260e1eb20f8ca05035b243c0f889f1073228041d5873d08ca17d423181ad0a6a11c439e855b075627f44f787bb0cb21b5c45089008beb07c4a5e895e88e3156c50083d707b631fc446893d13fa24644d887bb0cb2032c9a943cb88ae27b21ccc9ed08ae07c650085a3073207c451287bd0796262c172891f046a15cc45b8867202e264a1e5c7bd08b2282c1e58467123d0f2e2d192dd115622dc87c8867296e0214a0789a283e30e644fb83a10a5a28040f887bd08b21cf42ad83ab0b460f5c1ed83cb143a258c4b28c7f12ae208404289530cbe1b521e5c5a3072a48f21ccca010b460f5c1ed8a2f073228ac51381f10a5a287c63f89c10ad622bc455884f21f20f2c04292a3134d0f2e2d18820873328bc3a983ab1402168c1e58471144a25042ac839914164eec22d89a3123e196c11a94d91b2637f445594450bea17e445d87390e7620b21ccc8cf21f20e6248ec5a323410e6632c83990b4624a21ccc08513b2268c1cc80cd23fa262a467c6590b46)) (q (ReplayFast.packedGroup 6 0xf5c15282df057a0084128801305d20e0c1e18393123203044918259122226a44aa8289014e09cc7644923854a008400982df057a0ba41c980c10786248c4f789cc9247093c128892314030aa41568eb693d727f408189ea93fb0a9416f82bd13fa0f0c99949fd854a0b7c15e8c8d0206165c127859f10961eb24fbc59f0c1111a6234894892bf26a41c789c487af0a941eb89ef05be0af400d801312be0ba403c83c313d5257e15283d713de0b7c15e895f01f227ac1e189f188ce0baa4f5c24f04a2394415489eb04ea09fca3f49eb849e094472a82731c89257e15283d713de27ac081895e93df0b7c15e85a50d22517c799492384a2248c4f6c24f04a227724f5c24f04a209d483689dd9f060a9c76249d9849e09444e9d45d28f10f5e15282df057a0f5c1e182e901fe0f5c16f82a5057a0f0c175824f04a2274ca4c869528c9274e16f82a5057a0f0c97d49cf845214dc8f582ab24b90f5e127801b00260f5a4e6c24f04a2273414082731d860a9c7c049cd849e09444e482a713973de413b8fc093933aec13b8ee29383084c60f49a78456269a4d2c4eb13490b9e24e82e682af1f4c0ab49bf846e430a359c6b31b1907ce08d81f28eff1d0c9db435586aa1dfa03bc14d00ed26f611b8a409377158458949b78f8a51ea4dacda718cd23fe04888fe9363005415e82df234d26ae1159196934f1edc94a49a5844a46ba4d1c53727611e16112878493431ef48cc499f86964de24cec6ad215d266e25294929333089486e49938552396a4c7c33d1205262e4e381a512b51f9646287e4930708ac88c497f8e621ccc39a89dc9253165c2cf90bc9243119423182f0923700dc985491984a6093c98a460f857a43ca16fc9290c1e0b7c4ef83950c1e24a416f89df1336246450682db1242032c16a898d05ba28a432c8a31221a0e4c4b442df9252266c48c860f141a006c127801312360b7c34d8921019608cc4bf80a101da200403e88630f5a0cec1dd497f9306093c4cd891b05be25fc00d8251002601f4a4c4983849e266c48d82df0d361a5400d801300fa519248dc97f1252266c48c860f141a094c1278a290cb2246c08180ff130608bc4a2898b24720cec19e83311379262e12782512931260e494899b1232183c506865912fe093c12894992891246e4bf82a5123525fe494899b1232183c506898d05ae248411982d914521f0c900886510c6200c469920e8c1f266c30782d70b52165c2d2859f1656183c4cd82db13aa266c307823701a630c407f810305be194c1278251293251244fc49719f3243c24b5c5fd0d0512e612784b8929316a412985970b4a093c2cf88bd12d60d441a9894892d7094c12788bd0b52165c2d2859f0662283c4a4491f82a253e2307c60f13aa266c16e891e8c1f183c4b5491f923224a4235460f8c1e219440182371336093c128866705b21a5434d82d3018625c44bf891f01dd25fe00d8013121a247c03e895e92e3093c128899b0cce0b4c06187c501421ad448b491f80d6247a4b5c929133624642354967857610fa4b2c0cb23f5258e32c949692833e5c13b902c92531194a5e899b12520b54a6084630b2e167c3048013004203042d485970b4a167c48b895d1656029c4a0495f84a215aa4abc5a90b2e16942cf8b2a9253266c231891912ae1f444cd891908c624a44ab85970b3e1824009801b00fa429c9f485a9049e257c4b187ad0b5200948a98709062a16524b1d3510e49257e37294d102aa081c2a18580925324642ba857f1252255e2cb859f0c12004c00d807d049e1eb419d895692b308cca0c495793d6245c4fc89d5294e27fa494c919298a254c4f5891713f2275449d8f1d1251254e129824f06a6283a4a5c3490bfa00724a0c24f0d4b1a94a44493d9d7609d470e492981964aaa491c27300e9247e2d485970b4a093c2cf825128ca5264595491d868e536a48cc0df0ce230c2489c659046e5122487c8f910ce4452483c22d00e605b2480c7b524292036112880d2339009e0df80268cd719ac1694765846213ac2b947638eca1e0c3b148ed8986484a467c62918d922a611b88a18cb2007244cc2c705d5223638387130f5d21062c583de90432fe457a853717d9204e9098811a63648a23fec4a9092e40622d5c6671a8d168e3d287990e49167637185f08b2b3e6c4a5890b12250f6e021807c87ab1ee49ac83bc868b14f448142e78942122c81d41f1893a126c2439040835b14d429f853b183902161158229044e298a013c25304a21d3c1c040238a0643ea00ec7c316a500560f883d50b4602144df82e7068a06b4013801d004600544bf89f727f213dc4f7893d028208bca0c8861101e05c4093839d12bd07c60f8808513050f5e98987ac87ab02141eb41f187222762042c085035a27dc2b087d103e220443fe41f18ffa057c00a801d00fe16542ce82e70cea18241528345035a07c43d685ab234a0b3c16386e729ee23cc380949c83e31ff40af8015003a01fc0f882e7068a06b42d183d507b61c6c1ae835328fa27644d881231025204623289008ffb021449e81f1035a13dc4fb4085914202144ec82a505ce0e5441041f1854a0b9c33a81f112451cee08182f28def408c1548fbc8b4f13dc39d44b987861eb21ebc2e70f82168c1eb88a112320214a6c823524ce26721ebc9831142372a173c9fd0972) (q (ReplayFast.packedGroup 6 0xad615a81e1010524be0539268925b1d0c61149298dca1ca21f5c3cf07d5249e7b1908f1e91245e064880c839f205c0e7491580fe0662465c54b036a232a488c5c50ca124360328db69213029c35a49058b5a07b2478c09d0c560a7a465c23b231921ee06e802690870d4494648318ac6152486691770f5d209611a9432901b08d48dd43eb90f60faa2cfc59f0bca178c034802690131e943cc87268e8f1374a21473f8bca18222f3c5e72995005600a8ef88d8b0054840465d802a4a2a31ec0150c7903c600a80f08837005420d4639802a1d1a0dcc015037116b600a927e8b4b0054a4d44b9802a5392098c0150261118600a903e88bf0054a1a445d802a4f92213c0151ac90f5e00a92d4875f005492b4369802a403a191c01522850be600a92988163005405842f7802a462a172c01511e10b0600a9112857f00548824129802a1cfa054c015213901fe00a909a8053005484f4027802a00a200dc0150b59004e00983170035008629594388037006c18f801307860cec1eb82b9057601fc0108253049e09440138363073e0c540af80a91f123b1c7db8d151f0a3c8c01c90e5021216f430b882b106620bc85c8809118a32bc09482f906d2071c15f89e307aa28da15fc2df0db20afc48289e711721ecc32e93d4857f0b7c1d787bf077a0f5442e94a90c7102a605480130786009c1eb839f067601fc25284ab057e1b0450142bf85be278c15f855710ba28b487c8d5908ae2852054c0130786009c18a83d7073a0cec15c82bb00fe093c1288f211d423c4c30b90e5105620bc85c88c5195e109c05489e312da4f4c15f40a9a1ca20bc46285b907ae0e741cf80130786008416f86c10c7225bc4f3865b1f5501be9e983bc804f006c00983d700fe009c03783c306760b7c1cf838b06be02a4160892d12de04fc11792b9077625a4430885d109e43e41918d590f1e258422f8d9d12110b0616f82290776217487c8d59024e24d44a6893f0e6a14fc1ea84a50aae115c4a240a9926e049c4ad406f804e1bd400d801307860cec1eb82b9057601fc129824f04a20c541af8f211e463c547508f1321ca16e435180351946021c4158831105e42e446588c5195e1b1421382f70eae02a4482893712b61f7409f806f101902a600d8013067600841de886110ca203c40e919f125a02a409f8906804f0e741eb401b8036004c1eb807f00420ae415d8953004d006e00d89fe857f4d7c1dd8a3304660b94493401b80260f5c15c82bb00fe008400d8027862a0c5c160845d004d006e00983c307ae0ae415d807f00420b7c15e801b05e219d418a831705820afc013c253049e3ae475080271d8d0b06129824f1f0e3c847db80278212009c45a42bf84a6093c12885bd21ca20ac4178849118a4d1c7bb92191e25009e3518c368037009c1eb82e5049e094c45e801307860cec03f82df073e0e741c582c1057e1efc1de886110ba238c87c8d5908be28445038f31127d004e1eb824f00361184009401b84a6093c507801b135d11762de803521ca0e7c1ce8391071620cc41789c512aa26b44d487f7118a445442e885124ca11740718d1288bb0b7c15e82f10cea4d1a00dc3d705720aec03f8021049e094400d845d1ef23aec7cb80351946344a22ec01b07ae0cf422e83d7049e24a42a3445d8722245200dc0e30027006c009807d049e24643d643d780fe008416f82bd0036093c00983d709720ba448683c3104a265422e892f00f20d0c2d24825804212e448682df057a0ba41c18979072a265c39a80c905da0f5c03f86d90f661e4c22c898488bb008425c890d05be0af41748393129e089c1c18979034a0e544cb80c9078e0f0c1e482ed07ae0ebc47089890aba05243f588251156210ca73898508ba4acc4c648e18dca33a427a831b0e5112e625c8021072a265c03f82df0726253c232898d11c221146ac845b1309238645992b289730b7c15e89f087af0084127897500fe0b7c15e801b00260f5c0138953132a0d3425c846705d2243403c83c30b4b01cc72344b98042265403f82df057a093c4c882eb190a17f41e18f9487af16a42cb85a50b3e25d4013893085830b7c4f089e7138e24dc4f189db0cb61eec2fe855d11c10afe1278253117a0b7c1d7894912fa27844f3895b126e278c4ed89df0cb61eec4bf855d0dae458c4cc407f85be0af4127891900fe0afc1eb854705d90afe03f891905be0af41ce839105e2040c4ea82df049e1eb412c89af06a60b7c4ec82c113f227fc7d5895c80ff246416f82590042093c03f87ad097227641eb82c1057e0e7c1ce838b05ca244401389ae92230b7c1d78253049e244445e8353122e276c49b89e713c6262c4bf855d028250b43d99430922f24ec50187b9123a245a488c933135a271448887b9123901fe00d801300fe01f401382e512e925f6a218a29145a4d7c4afc5fd2419248e13b8f3c92331a6c234c59713ed11861728c850a8d0f5e010824f04a60b7c12c8975117a2624013892f02820af419d83c306a60bac174897d132a11a4117899f0dae09f49b2402784a6093c1a883308043008407f82df057a0a9448c83c305d600841eb89fd004e09641278251140227b2013c35106be0cec16f8027138626b43df83bd10ba43e41618461136524664f58020804f0b7c14489a912be0e34013838312aa26e44e789ac8043) (ReplayFast.packedGroup 6 0x6ec0db8026899f133c94849ff8412492a4fec3b5029e08824fcc12d026a26c24fbc24101a608824f7c68f13db1714a4749eb8f96153c2c049e78a7e0c2a3b1c6c10a7e1d8a4f1c24502a250ba4f0c9b105a523c616388f093bf018c02f822093b74e2424049d983aa08824eac6e509ea1ca24e7c9cf13aa3d842538f4493ab123c2488f4e939f512c7b749cd813208824e3c6e72745271639a92ac85cb1714172949c9387172c3bd82bb0d223ccca4e93db0a0e31d2486d4ab0da1041e083890c9373041c94b45e7820e179a446c107111926d60838dec9367041c94949af820e4cc22ecc1070bb126b608392bc802b041c00a49a9820e432a4cfc10719d52666083901c932b041c9284991820e2c424c6c107289d262608394ea92ff041ca644131820e04c24bac10727f9258608394ec8d53041c354494d820e5332138c10704e11f9e08391dc8fc7041ca4347af820e53da3d3c10721a51e6e0838d6c8e9b041c7d346b1820e3a62355c1070d610da608383688d43041c96242f9820e0be234fc10724f5159e08391268acb041c8ad4563820e42622b0c107221d0b0608382c08a0f041c8664487820e1d32088c10702210c8608387ae8443041c110430b8f664ee210fc1a50e6a1aaa10dc2391c16066a10ac4b90e5108363e884f12a2d041e2438107042a15842b284f9041a086c10f8123033625fa10fc9991932111c1854215820e121c10a8321043e334c192c10312e90c866f18214843f087c0838487042a378c19084ad1be10c8610f934f092e372217ec15f239d041e4bf835f12fe087c10a879b0f4e0c94394818b020e125c10f849519c9041e10a897f0f4e1e6c192872903161c9c2b38565250a121c10f83cd0436158c2838abb08fe11f419a8107003e1a7c2d091cb083a0bf4672894d198a26446568cc913320c8402a8c790fc600dc35042fd8ace159410a9285043e0f3401d84ad1b5e35a46a28d171b8a2664190805519520bf4350c0890fcd141e10f8ddb095a3332192c97f043e08543cd87a7269e2584283872d064a062c350849704f6354a4b0c71712c125fe8e782148b1b1a6ca6f4487843e0f74243858d12fe1224649934f178a33324b0c4870b1a086c2b0820d0f4e158c66b835f0aaa2576099819a843f26244cc8c89043e365c243858d0ac2159c2e0895d08d6108421986751ae6364487282ad0fbe440a4aec1030429256e98b8afc92ab0e0c14e4953a1ca00d498b47e98b36164c30447a18bba22e210fc98912ba262410f8c931afd087e4c4821512aa1fa46a582810a0d085610f82151312314a10ac21f0f42317410a833b043608340cf879b0ac215943d38961043e1e8462e934f0912316a3d0d1910ac2159427d821f042a0cec60a93370f421c5c98c898c8f43085419d879b0f4e1e84393421f84fe085610f821512a64644391899492a7121c2c68953085a314a4a9c953133230d410f821518720c2c0c6895a9333121c21a858c92a712b424b8c73269e316a10fc95318ba00bc1418507131235fc2e182751a0a179434d821f0c1232642e28cdd1bd1265e1e18362932315942b18be292ff324c4bf8d9719ca122499b8dda92ff324c250848b26c633024a9c2150ac21594696835f10d3519c26e84eb155d13965d684e51549087e34d8d36842b083410d89910246065c625821f0aca08545638d5512fe254c9a78995155e354c4348dc09323312c10f821b0ac215941068215197626446aa84f919764cdc6a989950e2e4c646b484951a95265614185069323121c2c6821b0f3615842b2820d0f4e136c0cf8ac1178a1ca24bfc21f04361e6c2b08565041a08543d3872912fd26366398c5b092a314a4c5d22105b246124c4c487085a16324c2c01f054125fe5608d54909321246b7497d9b7a10724bcd36f17e112de25b87ee92eb0624040496f872a0bba4adc5610aca256a4b6c0ff05d925a617982f1055e0b4a3d0c5070f420c924a9c16502ce312a3d0c2571969121e3d085610aca254c249848712d225b463085cf24b2334a4b6c7a112d2254c2438493061626d42188c9892d3254c24784930f42257618d8cc092a71e849a789531af212a418d8ccc92a71e849a785cf12a64964666495398aa1e863cd87a10a56254c4ae878092a7254c2b08563035a25a42968533161925a62b18561035a2c2429c8b0492bb25bc4b4933712da12ac4ae496d99ca12a44b6496f8922123c4b6c42f1b2d25a66ed84a7085e35e24a9c95312d24d3c4b68c9f19a6121c666496d92d2255464e49698a560854106895303da257425584a90862365a4aecce50922129c6668a711981254e4a982a50f3615842b287a7024607941d0831502660c6c4ae8969158e1ca456082ad054e37a46928621104d25a62b0856509f61e6c2b085650f4e32644b0c729158125763cd85610aca1e9c18587271582458464c49558e2e46424a9c56112a62554299839d07422d7a4adc72309f925564a985610ac60e745ab49538ac614e429689530e8e25545ac8397179925561d1839b1665254e2b2856318220e8c5a7494f8a7214b45ac494d99761a843918cd29293154496f49458f4a1e643368669127f24c4394493b862e54c225fc6df097d24de78882a71fdd24d62b1804f0d9a1f1c3a187810f5e24ce320864b09710bae1ce839305d524c636786c90035)))) (q (q (ReplayFast.packedGroup 6 0x41242558f46891b3cdc79a848d200135fe0098d7e9ad312846b44f378912128c79b504183e60c72646c493191a41025e8c599002e439a565cacb068e0d345e8411b8236088249fcd5b24f2440a31ec6010f9e18f449f50cb8f9e1c9a5d2d2b117492af63dc925a91df1ee455e88eea18713a45da50bd92c228a2857c02909a935fe17b8d7ea13f2d8c12c8b7ca13b2dc412c8b86851f1b5c1474c89a2f2322489289ce80d300a42618068a1371a842ec475b8f6e1d6c23b5099968e2cb41a08b1e990b32141905081985a09044ef89f721cd41b633385e8a0cb0c741c78306816b02bc05a802695170d1c19e8a8a9f3b3e745a1505987ca4912823cb4309d22d1a81fc743064140ee9398b5ca05304bc09b802692f725eca4f50278f7e0ef280ec135025a009a807c4db21d6280a7f7c31128e625ca623c8dd04e6237413a8c46952f442c731487f90fe40824adc03512b516b62d68b39068e2a5a2d6c349069a2a320dbc5ad036d392e13f82731c953f3e596944316853eb65968b430e8e2cfa7d5c6610cc624c44044fa78de213e27cdcad70a762d0a7ccc25704d6159646e8564890f16642d086f3090d3e567ca8b429f2f179c664482987a220a27cad27316593e362998b569d933b24552834915693e2e29388208f47084c3d140a9841e027c0544f898b961b427bbc5cb1eed1e4e06687929f0f39b47c2c283204d17fe3db91c087db16d41f685fe9f07044409c4f7f86f20e940da91289ef709646ac4ca985fe32a27bbc6a90da13dbe7e082a71dc51bb637685f09ecf3e2c13b90069ec309cc7da4f499f720a9c76d4f459ef609dc7e54821904206ec29d8afa9e573cac7f684ab1fc90e061d282ff07013b5615482ad1da93cc697e87269e2b04449e44f1383b20dc41d24f11815201fc1b141b7836e0e9277cc58f0b361b42779c09b037210726b7cd6f08c13b3676285549d930d341a38bb49d8f0d245ef4ec5874a0c246744eb78a2e155274cc0751c8b09fc2b54e1b8c520c8270bc27f1d212b2e5658aa89bff37e47288275055a3aea6fcce1d055a39c26f8c2ad201125363e787250f522532264c107099208824a6c7cf0e4a54644a643b387660dbc2838561063937b65fc8deba8862eda6f4d0fb1a5925363ce894c9bc753d41fb8e1525c5376e45e94f521f5372e5608c9f29ea22f26e4ce91050641f26e2c20f09b214742414dc1a8de01d26dec995063901d603a82ad05523b2250bca17204536de0a886f29b5f1eb46b0856504d536762f086f29b2f090422e919298b74fcc1ff4c3998b630e230fc61f0ea1364e0d289aa9b23082410b80db033e066c020807c9b1b02649634271a2d652c41384d7f8c5a006a105c20b0432065a68bcd17074935e6209862c9ae717146754d6f808a0672569c5e513be2b4a6b6c7bb0e0535a66118f6e84e31794138445d826a11726b2c5c5223652943bb876d12fd2c1e17f83a4918f231c29e852f160d35563d287990e51354e3a183a49a97178ca794749890e1d226a2c7a90432135a5f1cbe3133134de25c87249a4b0de428b93389a2f0c241c04ae98a7a2ba2682c77b0b9633ae4d9865099c318a46704ce98e9e4dca2ebc5d70baa3e32672c64b0c821baa670c377053933764b0915299af0e041d24cd38fa61eba4e3c7d3138d33363e991a89993041c1fe4cc593be09a2660c23b03d9312e3b78c4a99774e5c23e4cb5809e0e92656c6e706a61c02655c7c70f5d32a61a8923e993f136ca064c9d8aca09ba64cc3290641324e1268363064e0882646c4a9139d32264e784ad22f11d263a4801a990b49d4376801a946729745198c79a4e629a2639c4ad1e092e56281909109f51d863b092b1172931b62998bc898cf14b429c8bcc98c308c451d4c5d8d8a20220b1c1631c82059c7484c5ba27a385c0b38e248d7318e435c4c5592c2314e350915298971de41904c39a27a38722bbc1e30aee093261bcc37095212ac8054c37a00a12b48154c35894e3cea618c4ad0956410a611c4a3094a127c82646ef8bce0fea375c6ef0dd6006a14bc2bd05be0edc14b837500fe0882313c6270641307e498831c982b377482347158f761ef45fa47098e121c541904c1186ea02643f84be386ea0882272c4e517612f163b6877706412d66387872106412d4e1db807f13ed133e03284ce969f12e43934b33814e2b9a595c17b030e0882589c6e70e4d07362f681cc96230b04328416382d6058c7b34b0da0463cfc24f90289613095c46e86ab065a26cc00d4ad384de16b40548220958f1e743ca8726957708e485a42c189720b02264c4c907f129c60c7817d044129560bf8191044129462d682208227044c0134a4b81fa03cc11044bb915e22ac44e889f097612f43c481f70a19290611d81b303d928de03f90fc94672964536834114b928c65268a4b06822952517d37b063928b61d9838f06ee1f6c3a64a2b80521362514c6390a41289e1e583370bc21812512c75928b1182e38c860b06c617847bf47a38f46149a50fc5bd0b823dd250ec0351ab5254e1568952812f026c04b87a69433286477982a71f9d286615482ad1d99285634593ea9423189c20e4a0d8a3a27021bfc37f0541282e31c85269413118ca1c860c940f02244a944198372106404f4a0586c21f4c3944a03968e2cfc2718b42837714f42978af2836f) (ReplayFast.packedGroup 6 0x28b6139827f055a3862495c27f04e6393233eca83147e2afc9208ac28c0f16d42dd902c8a131834583912512210ece25084a31e8105a655985fd1569055e0ab913b00de0ecc284843702d22acc31a8ab70d9a4fd2284d1990f5a0b4403a8f6f0ef6529455985fd156a19f455043b382ae0bae39593f482af2dfc6ff815705d631d469a838303a628b42e3860685d702448dd919911fe0ecc2838d35260a0c742d082c923f62e3a0abcdff02ae1124284892b0b8e4f4417583952a4924ae6b2850902ae48546ff913b00de2b3c17982eb009e24aa567c395125514260ab91850b8e48546b28dff227601bc284892b959e13a45c6863515a114261ca8b8e82af48546b280131bfe2dfc0ab8e510a12171c364892b15a70c8c4b6492ba3323de42834509863a25446aa82eb0fa60e0c2ca87af240d0bae17482f301e60b4a0abcd65002637fc5bf913b2332179449585c70d9a0c44057850919d218e41d2850702ae0b3c2f440af87260bac0f581e103b20bcc16690a1015e2b4a284c5550a122c341548fbe925717940098dff16fe44ec0379199063a25446aa81f3125632ac033806329a22a82655d13d239a53a2495c39305d607840ec82f3059a045c4ef80b483e70e544958cab05e61b849bb81f3149548562188dff9aca37fa4edc9db240d3aee7718e1d04fa3aea5bfd19923ba46645bf87ad05a20c6c90a913b1ede3f1437c8ab4a42b2dfc1a151fd83ca47868cc80fc96ff183490a91e103ca0114041919916fd47868fe919923c148568fe92152276466403a82d11ca248665598635156d485618d895129ae10d46ffd19900ea0b446ff51fda3320c6c8fe4d65a33235944e1c9c323fb35542f042d191320b1c1c183c9078e338463d93ed05a20c841978be2a3f71f4c1e387af022e0c1a49ec075127a22641c188fca3c301d48eec1e501fb011462d813901e603f4088493d855a24f28ebc2c700e947363e98ac8a38f0e54669c2f319a60ba289dc4eb00dd3c5631a8bf89a9f1dec9a14cd381ea0b4a037c06f27e9305e9bb84d6971f03fc1794b7f81fa03cc78a4a87a3323592037c06f156119f639587ad12762af20b4d02d02c70a0c738406f82d201bc31a8bf480df01bc395867d0636058a33ec72b0636139439586cd264e362c89d82a7086e30e2272c16b02ce0a0471f416382c64b421a1c31b0e5505a6037872b0d9a36aa037cab100de2c1c6d5891117ea18d40b48347068613948bc8a8682d301bc6d58bf50c6a2c1c48885f31a9e1b948bc8bf50c6a1ca43e98e71206205a45fa8bb1093a19f2543c6e512a235543948b8f0fa62f3c5bf863521c60c3c0b144e586860d1c60b8163063625446aa84e50fa61ebc5434c178f5618d42708c16971b40c4250900880df2ac449586e70dca1b8c3ce86cd0f5618242e294d707420e3c1ca852b15ea2a7c27287c3024e01ba543c4e1171901be2708a8700de2e8a5c7cbd319a62e3a8e0c2dd26d93a3e13f8e8ea3770b2c965499384fe264a8d7cf1704ea38ca8d6d48b1ce546a61398e2e957b425c9bb94d08cfb19f43c58abca34f433c84b84d109a617b49bb4f939cda09d47c94f79a34e0ab41548275127a23fc7bc51a78c5e23cc15688ff1c3946963729140a3330ec41db82e8a32f1f3c3d691391d960b747cc51918dce45028b2c7ad227245928c6c0ff1d31462e2e3873ea2f3311c2e387110e0a4fac30483210bca1d9c72851658fa63b2c16d8f9882b32c6c134936d04d60564a7951638cb651124f8c7d313e1458673687591ce143562e4948e8bc32c1c2e286510c1217845e2508f81a64ed24f8c7cf05e5251e34d82f285d327c41744927a11e249c24f926e924f423c4a389269ad335a46114bf39e020ab483e4ba98b4243525d3cbb50bfa2eca5d2cbb7176214bc5d74b298a5a14e45f94b0384ee3eda480c85f11b621744288b03165224045d392311831240631a890117492ca65d4923118392c0e5ab923116512a1e58184e1150d3ba62458ee8991b3a9c12a41e383c6076c1104c898ed61d3208dc1e103b2088208bc117023517c633185f0939f32244e784ab191938163e88e04a2b71b9c3925143968e17f45a247678b9626cc3b38650a1a7283484d503f8f8e1d32402d0f5100a4b4a6cdc7c70e4d1f369ab8d9b21a5189e3e6903e8c47188c313441da4ee107289ec7af193944c623f85949d4f00f47534d9ba6ae366c2549084a24f1e2c92f5125897224aa58ec20908a90f5e37383d6960f16642c88608954313745574a9f89ca2a841a3833d09ba2a7a545ca8b163a0d0c5464ac9960e0c723d5d1250f562b22892c4e12261444e8228f65095a41fa887c53b0a722bea753c03500723a9a886c815074944163cf8d17809e345a87ec79d0f2a1c92879c48f20dd437632d91e0a1ab164c32850d3a0a212ac82543d182120f42672cce5009e2f12866c7b912c93f8e1c88362918f15a446348e186be23821ecc22907b104c611c81309a4f08bc7f14c31894a30c2608c5bd1a4d11c63df847093ef0edc4fb4645856e304231fc6450c7e2796009801a8acb095c2b249d18bda0c82018c03113c90f461e889d087b3156c1ec5043820625ea7f1c4df25ad3d1e3dd91d69e6f0474a804de58472531a3f1c61d0fc50f5e9ec83d69ad3126c6b44c239e6e308c6f24f299e5212b47f14f37a086)) (q (ReplayFast.packedGroup 6 0x142439686e5128e1bdc7354947951e138459f450982324f3428489c28f3732ac223806f0d362afc69d83c7023246642f989eb08ae150c5c792e70da61b9c5a48b41168a2cf458f855b0e661ed432c83ad217d046608c8b0d00dd04663cd8aa102322a441744119971a2a843cd811915224594176479b80de251c54f869b160e0274897824513fa067c0a694e90f35251e03781190fa22f442168d3b2812251a5e8c06f17a231d2655c06f18eb1a6c5694bd180de1a6c3f48b0702322afca158d3b233225242a78543171e4b9c372847d0b2a4fcc1c182a11d312e3e2e385070c120e0c895411980de2c3455081191d312e36231806e8233111c08c806f013a44bc12289fd16ff1eac3d6411980de0464586cacf0d2a2b4e23282f2959f10cc69d411995423a64223887f088e1eb408c8be89587504477144cd899a314a550c06f153f50ac07f846305e52a0ea7a8a8295231eb41638e98945b19c4a5790b292ab133c22a493d86360672475c15121f653cc13745e18bc611521b4c79d0dc235fa1a1c3c919c20c8204ec2092385020e099819c80df020c037819d06862a42041ca912332020c31785c50d2245e4583860912a240fc413408380de02748cc912f154201bc0ce809d15220da4099808286d317842338abf19a5020e041806f1522027417482c906d2119c03b914f04821fa40a8814b033a048c09a831b052e454c4a892cd1585178617482f31b221782041c06f23320674548809d01060da42338b070f373944516893c86d302744a3408385d20114041846700ee09040698abf06d1020e17482f31b22020c2f0c68b05a50276548919900de44bc12188eb0fa6027489c879b0f590276037819d263201bc8cc824321da17840ce88eb033e053454f809d070e07940f489551686137459f49559d32451421f409da33217844aa8acf01392b462f18cc8959f119c2f9845b168a2b5c5a194fb167902768cc8a9100de23ac121819f029a53a410b80130d360bb455f809d05a52b0e5a28ad716862d043e08ffa8bc31a4434385e092ab2b0c23382db231a2c1c4aa4ac380de090c0cf814d11d653a40ce82171522004c5618e992542024c18d89511aaa18b4169863d05d92b0e0378a910026466434d82ed013b090c0cf814d0fa643b40ce912f08ba0c6c04e89511f2e2b0a55fcd550b8e4faa55dd44317ed2a46037912f23322a441748abf15760b3c5678467210217b45684acf9522284c55dc44710fe411c548806f1576053c8a782f305d22afc1329095088e21fc1638e9912da37a255dc44710fe411c037912f2332111c54882e9157e0b3443f8abb058e46345674abb957634b2567ca9105d22afc16384471d32425c43f806f160209bc2f692af1a592a460098447233201bc897824311d6067c0a68a91157e1eac84b8cc526ee0b6c16785ed159e2b465e294a4959f21fc8078e991ade024c561d0b308d52afe22387ac95272a4c70e4aa18bca42044a3436986d2334a54fd4e905d52a561398e4885330a641694a9385063b8a548c2dd070309a43d6406f80de0e0443f4a4b8ce242cc06f94be9387450c81049578fda401a284ca8f069a2d1a272c7c7227a334a037c4e50d22171403789570a1113961c0869b09ca172430485e505d513961c08a4b08b60e0452580ff0d36183403785f313860bac4c985e509c9292e34d87e90c1a01bc4ab897705e60bb42358e770fa619c452590b308421044746848f09523a1c8b38e3a94972c1c30680530bc624c43948e930dca0ff424a801919ba3a1a272c34705d6139459649c395262a5454887c10cb21a0c8fb88d693271fb480144e58fa60b6c8a486e727ba0c4439443b3a1a608821c0c06f1f3902be1d98f35094a402a037c06f10fe01bc2728a4b015e014c4e140af93260e040a9806f1d8201bc1c085e51496139402980af0d9e1822057c24f23ba02ba19bc6eb066d2a0e9c483f71c2a17ac19b4a4b93261394306467d8ce219f24c9c06f10fd25b62338b0108b20fea43fc87f0def0a0474744e589ca054c03786950dee264c70b467d81be0b4a272c06f0d3625ea1c0c06f05d7392ca36406f80de4fd20f9ca69014e2bd20abcebb1dca0a1413c8ec282a70b1c1748383053a2f4414d4119858e2c6c3d540f3872a19f205acb0104d101be079806f016a450437286e7232e2a7a079c06f002603cc36486cf05ee02d48a091390dce12e43d687ab0d2a01d4212862c81e71cac05ac69b00df4fd417580f3227225b40ab87ad00de3b2c179889905d2098c3668013062225cc1078153070202d47228433198101be079815712da13943d682eb0d9a44e4009806f0f56425c0f986e5157a469ca68872d294a083c03181190fa6391417980b50622335a0f9ca9f072645940f9467d87060e4c33e496d86360baa3d5c2c720ad19f61e483c70cfa1aae00b81c113bd0bae07982ea8cfb09bc8958c9c85a30034a8a40f38c1a0b446b2806f01e6171c366918b1ca219f43cf88ff1b42182431a85e30f56534410b82d312d919f68cc80130d92171c569850683e7137433e40f3a33225446aa91fd063a2e3c3e9839307061ebc355899501e6023400880c0815f0c746aa89510bca07cc0578cab00be018c5808a4b06e23c4c355d1fb0fa61aaa168ca831aca055c8cc82d1145b28b47284a839aca3a6251fd3dd2291) (q (ReplayFast.packedGroup 6 0xa162338395009e334a0d6c6110482065c0a694b108ce06b41428b0729d21a1c8e38826850b1844120819702a206b4a28814d0296119c4048ac709ca10cc5d4842f22a6273a0d6c6110482065c0a8814b08ce06b43f49153233245aca2894b1063a419418383731a7a26a42aa9447139d06b61209451032e05440a6814b22d6119c4048ac709ca36f4616859b199a454c1d28d3d0aaa0a140d68f8704fe44b471e428580ea3b54142856a9b7b119c120819728a220240a594b12332334c3e983831b7913968cc839509c934f63a78d3c9d9b3b3457a4ee3a1323e52766d44315cd2b56a218ad50a7626aa69ed2e9084214a24fbc04b08bd1846232818106b60ba44fb824101ea0d441af9199031a0c5c3088d3d0f560b2c1ba8d8d074a16642d08779189610b437983b31dc534f6120835b08ce18441a891991d9a0e3c027876f0ef2334c64e80190a921aaa308c18106b60ba44fb8b0906a234f43d5864506ea36341d286110ea61a9490594649a7b0c5c0c0835b05d227dc07a835f2332063469e90bf059e119c86983a5175210bc79550d38eee090427c842f0766273a85fc31708ce0b4c217804f196a42f65d48f2ba716273a69ec18d062e06041ad82e913ee0af41208b0901ea0d441af91990676119c07190bd217e425c1678d3d078a3b1484d81ad2096450c20f90809a7b0e3c8bb846701c6450ca358f2b1a7a385c84084ab1d6223a47b850bf85a62b740278ec5035942f626d846720ee3b5264cc2cf193113663d484d8a1432ec45ed8b6d15ea2fb48508bf8a15f09cc7cf497d80ce17bc22d83fa8ecf119c22d843f160e4a7a08ed21305a619f4a05409b823a026a28dc79d0f2a1d9a04dc09b0a3625f27d7cfaf1435428606683d88e7b2bd45fa8bed17622e6c39e836ca12b0f0c1745081a1023c1a842d2e9228a0a843a58520a103420c5039060a0ef41d49398ba6a0eb2fdc2fe8bf49fd7240c5db4d3d9e1e34f48444ed59daa3faa7d7c2731f5d19de33b938e98c326f46304a63937a41d41168a628243085c090887a9daf0aa476b5075937a318455450698f6e15ca574cae9227d318611a8c6099d746646755057811a0382828cf070506389a826c2bb1fdf1a545e14a39947229fa745c4932001300e2ac855d0abe300a633d27318cd371639a93ee93a33c041418e248bd309ac2f4912b13a10b9e1738e8a9ad3082410b89f90335349e13f82811d2909c69138270866f1efc19b4c4189b635a2493c4db124d0f5e1a983d6940f0ab4503434b8696349a584c69b03dd189e3e88c4085330ec431340d781ae0a62089c25302252b661a98fee80d30034034460b8b8e182a418c7c7106124d6113922e8cbb1e746e24271841609c2326c253161113b62a48934866f13b49be41ad95b206b456d42678c9a190c181826701520cda133c2670cb93b9610782171dc93bee7578f0b09323bea674d47d050a33a2805d1bb06413ab6849900a9d1f3a3c75682e686fb0df4190504b99d20a0ca3e4ee39dc651f2744c11f08fa120c45e82cd0d411ea63cb87a89c9b3934744409f8362027a824c59b0f4642f27eec05b07b53b4683d8eff1ec63f74768905aa07f3d8c83d849920d140f60ef903983ae159a81bc57d0fb50ece26384c50765221e11a88869e873d0c2529036a01f4fcca0b90ae9ff700440209130878b0f143ed4fe181e6439a7dace93092a3a1a610c78b0cdd306e6108c270a66306a7d0c47d0b293e5e3dd86809e273c4c5db4f79837e1552789cbb11e262b9a148c82b21720a423c9ce9d04ea3ed212cc2590f2519ce339832090f7036443d4f6f822e2652339c5650ce53c4e4d38b909dcb027c0144ee384ea3c6a765c74d22353aee9d985229d5b0a0c7264e8f9d120a0c7454e8d92c24552173d0771d1907c60f882e69d1b40f4248905094b32a740398a589d174214825849520e139367458e75092239fa6b7cd9105e107c60f88e4d094e35ba726c1f121e6412270ace1528310b9e9c882e7209a122483a467f8bfa19fa636cc6d17a517e621185f89c9739fc13a8fa09c8b4db41358cc50bd217b4107821121a6136270dc3f308d5386611a92669c2f04748ea4e15a3c619fa6ffc35f239d1ea63ce87a50f5232126f4c351239d364633e9097216535be2489038978347c46ac463b978218ea6b2c1d722d534d622c83f699d33f8444dc89b1eba12547a5498581320dfa1bec62906fa26144ca49b193620ba2497c235125d07ce599917f03e53226174868d05a5308629c852d184126260a88988964732246944341966a2d741a08b228dd71bac9144cd780fe455a4e6c095139932ae00892c298eb02f4059807e98e705ec62ec975254131063729386986f13144d74c358ed62232330c0130cc2198c62e4b339666297259dcb3b24e62d7a1b4c6e306d1305e30b89c297a338ec2568e92971f31cc7564b8d986e3cd461a8f40961b4c4470d8d348153085c0544aa1a86e402254fd0070506398a548c2d926d929f6171946e94ef0b8c76449c38b7a310412a494792c211f23cdc6a92a49046608c8a7509be29f237bd0fb182d14265d8834917ed046627484dd14ed03ce00c86aa80df2e3428481190f3606740378d3b048a02748cc8111225e27f42a1919901e61eb208ccb8d02321426179846500dd04665c6879b00de1f6408c846512ee) (ReplayFast.packedGroup 6 0x1a40c080f503c5117e3c486fe81af0af416f859d01ae24c21c0c48d1979082e2e88d3680ef237413a8c6e80d3040c1208077043201a40cf8315112901de08180768163371c7744077841601a40378241041601a40cf814b21d6027403b846707021fa46298469016201a40ce9319123201a4120819f033a0c6c0ce8135055e117c21081f08703082c03480770482067c0a782d70701082e23394df0206082c493843108ca10bc20f831500d2090423392eb06be0d6c4d58767113234b482149ab88ce038c82391431b9210644e8495788ce4414669492780d2249c18a9132924f03d41a882d706be11941208221029a09a485a80691a5a25ea105c10308ce537c1e1820a9243454479b93c48417119410549158bce0ff2105c20b01fe0c5419d806904824bac0cc814f2a421ea62338d2d1dc6410c83b89d111320a9c7ef47799a5a41dc889420b820603fc18a820a8833281c82e420b88ce537c157806904820664975804b0026082c48a814f05ae44cc662922b029a25ec20c8421131a249a245c48b1ce91d9e6968ec088bb003c0e0420b82f227da0dec27f1c99044e3bc83c481a346246b640cfa5f23cc205dc28104fe39ea034c24100d2040c05d87a9019d01a6089817b019e13d456f806905ae0b84490810301fe116c07a80bb0482082c48c81bd2292034409a845d055e0aec1cf8419188e1d9c595420b8226048c0678adf00d20b5c1708921020603d405d82a509b6119c3d68c4704d62cac2f681a30e02082c13389b7221e26ac766426797620cf45c1420b8fda2a7a089c0cf00d20b5c08180bb0482464c8b5820b0296331423387ad0fd21c5ca1040cf95be01a416b82e11242040c07f845b01ea02ec120801309f251440a88957076a438c54184ed13fa31fc06781bf026a385c28a8113087e0acc133495780d20b84a3784670c1a2b7c03482d705c2248405d82a509b641dc4ab4adf820602ec1208adf16821ea63d494b096832b7c03481030176119c5a087e926321c5c8c9814b28412d06081806905ae090405d87ad188e3314135916b0b1e496256fc06905ae0b8449081030176090427c9451259202ec120945124b2163c233860d04d61eb205dc35f0175284604494fc81770c5c05d497d94224f2a05dc4650175254e57c85fd15ed02ee05d806905c2119c30681950676136c07a9077133e23740c6c27518c502ee03482bb032a01a405d82d7031a0d441348952831b0654120806905ae0b8449084f904260604233818d01a20d44722839f206d0636233860d12fa065403482d705c2248427c818d0986412a4bec00d032a090403482d703020634853858f12fa0344860826a92fb01a40ca80bb12fa254e157895291cf239c813495388ce183407186a528ca274c043895295b7120418e4ad59b0a27061398f1a93073c7c7d284971f3d1ec61408ed480d3040c03444ed9af6438a0d6c1ad0a7614e456f406981fe01a21bfc7730ed227020d0c5c303410df61278067004d06b65af853f15b502661418e4080d3119c034809909ee183204cc069035a03d4233837d02f61844385871d01320ec42764099a3320ba45838b2b059602641bf83208c23119c306437d80d206b4308824128a21c5c385871d08ce082c22d837d05b60d0c3a2d3ff27d50df6120820b29620ba4165837d063901a6232806882230dd40e0406980d246640d680f50e8a05ec595811109db090416d8be2822309048cc8111013209441ba81c109da0e923a2c611035a0904a588b7e896740143fe8f3a80d346640d680f50c220904a2884f902222cac25982db058e02641288375074a070422e854900d24212259d19909651aae5d9944317e912ce0bd8be2835b11940d6440393ee065a142cf6f063906b623381ad050a1c5c3064285835a119c1428d4f23321c4c3838d04850b06b48cc80f50c220a14595845b09b63a640d181230d76100c5a18ad7169214fc4e286731ef22c9a201c4db1d32119c3a98b43168a2b5c59e94fb045614ec3e089832286530c33984b3204a22ac27a8549006e434444f8b3f1682100c28542858c22466414246739a4e3e1a142c241032e05448b594b11d321eb466282db1f5906b68cc80f5035a2cac23382850ce6183439f86ab0bca1c2c8cc861104821d143d882db07063f823d8d17d1efe26a23a2c1bf074a0c3c16d923f22911aae233860d0bca466407a824102220e548be89a90e861d14355826f0f530c3c8b64673835a119c3d8842f0ce610cc5d487a909ea455474747a989f20a1423387b10ce6529421981ad085e03d430882410f520b6c964826a8f53466427c82e9206e0b3c1d98e8e8ce706b43d8842f2332184433984f50f8e202474684331d1d19ce3d8828508ce116c27c824f2332192c32087a90eee1db45e282cf0ce51ec623387b1233203d40d68b2b0346048c3088e9916922d0c5a28ad70f6a14e44d547b1850a466407a81ad0c22116c12094f50f62093c26d85d1169e13e49648ad4969f1f1c4048ac7169e1e04210862c95ab0e546e08ee28f632cac0d1812309b610b468c9177072a0c3c91f870109f251ac1d987b11b822b545a14285a33203d40d68b2b02f6184423382851b7a3cac3068b07123213d4413845b048206f40688767019e365a3b3c5550ecd3cae30887ac9b7b18440d693190f5913969c482a309f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20403e8f6912161a6c3068103010227bca50929d1eea00fc5028eb51abe0bca485c3dd123e454c4854f0f8d3618343f48103010201f41ee84f509ee454ca94846b216610844e74f0184e63c8a778c4212165357e081951301023d3c7808f730d36111c95d8d5f08823d5c205929d1112281441d8ef09e0332c413b886b1e4642eca7a87550882102c7ab4eff858e0af485b8f2e9de30bc415e90b7055e3cba774d04d1e811f8627894d080a301443f093029d673fb41538f0e8d731ba435c45ff8e6614bc2ff48c7842208240f6411da42619f4a5c811c89b300a426c4605918e51822f0d3d10bc218126e7c027020e00a46e78b389d5b3acc756902a9d673acc80c849520093ace849849120013a763e787289d0701a41784e07a682381a486c7171219322664482f29c2f1714a528d730c0937c65ff8bfb0c6a2d1a6e5c06908ce48645474dc985a60abc1794dc780d2548a6e2cdc507a937061398281130536f6164909488c3004c17c84609ae71c743858d729b370a047b34be385964fda109c20f04262f8a6cbc1b90905344e01a82a71a250a163e983b11012271c1424d7b80d2120c23e916700fa4baa44ac79d0f2e159444a46858282089429a8aaf024e1a12606d139215a44f207ecc6d01f910361588152815b439441987f7105642ec01a86150112103490580ad0a0a30324f0c2d313c2082410b8b3a9adb082410b819a93d7166c2cc89eb0b02150c3a84d6580b6353e02190e09a6f0a0c72c4d279a6e353c7be827f05063eec6938fd49a9f040c13a8e589a8b1c643064d3782063962693c4670bca2c647eb8d2716a63f1a693c4a103de3f4268dc60d231e1b52674cde922bd32f608194a0990b01040c594168853019c2144c7381fe52023f1c6910b8a1f8c8cd4c6d830e31b2637c6e71b3504ae034812b195531b60348c7298cf4dac3954c278206413207bc03f2646435c07b87e687ff00fc99183ff011a1e9c8834915990a245260dc735237d2e068e786d496ff04ac8ed4b798cb651525afc9bd077d25fe3b987690d9a25fa2cfc1551f4106be10881af0b3d06661d1819896a7172439f4b4f807e03ec3f34b4186460bba234c46904412b06563878092ab085c4aa4a358262413456040b1816228d259cc4d709a61e5c3ce85270bb12b0609886950b1e01bc0408423167211ac560824305da42cc67f94a102a22cee020819a967304c45678a12958304c450944cd899a088250dca1b05023eba3bcc3830381191632c865b16f104c6081806f1582040c09885cd0b9617142c9858f0866192c21184650ef20ba406982e906a6168c87e864504de2af400c8adfa2a607c2322c2d315ba19147c5477988ca116c56086950b9a172c2e2833b00d20d8c18a83091bb61de2098c13115e204c456f8433047617342e58593162206d40d7848303e12c4618a81ec95e3040c0374adf81fe04c2560c10312730f0c03741318d2a0bcc1e1869505da284c21b843300de165c098821b129d04c611e83b1207201e6020813100f105de32d89391f2e309a098c17702612abe0d391d889a313446a283210a26426a0ffc467010105d645881fd23d90586929817503fa07dc0ff816089c7138c64a47e38fc62c42515c0691f39282e6f88eda93ef4ad480549d19d460aa4759485390a644524d5c6e5145524362e3890c932f0f0c7a04957a14603aa4a7c08100dd10a62f184288d2f1c7c34b860c924f29b40538af8923306548e7407d8022006403e40e180ae0382376c4c30dd904861088120917b0eb41d48b7c912b0ca413540b19a3602c4778484d82a625ea3e6cbdb019a2db219cc45b08ca0cec0348309129e0d3c6e580ff0f9a425407a8105112a012c48c83a1071e213445e89270671213619d8467113253d4426491980d2246445e84ff12f5246615e82df064e098c0db8220912b116c03484651b96255a3e6c33b0612253c1a780ff08b601a42328dcb08ce0b5c83b8957112a10843e6489580d2225448c495788ce119483b806901c6107c2818418929f01a44cb4927a28a2462426c06908ce327c83b8ed510990ce684a83c306120ce248cc06908ce038c2808ac111cf41dc20c433992ae083c19c489580464db445e484d9f361ea65a1855716591dfe3c493ce883341f420c8f008ecf40ec59c47039cbe3a0c71f884d1d39139e57c8af109ce2a0237fc6e51a211bce77f8a0720b513263bf94a5141512364e785750b2911a62638c5288072e0455781491539035e26585eb0d5e1bca034c0d700d20e748cc4241875e066a06bc10300d2090406b839d00dd035e23394df01ad090623380d70c1a1fa403482410e461c5c6b280f5165608840a589fd071a4e7a0ccc39b05d1035e08180ff00d204cc0cc952108d2066427a8069048212344ff916b1982116c465842d0842132437f839300960904a58916b05d20af416f840316a61eac16580d68dff09044ff898d19d23612246c35f033111a61ce8068833301a41208469033a4bac0cc833b029e0f0ca5e839d0f5111a6034824108d245aca288575198111a61ad80690676136c2338317297a41dc234848d085e1f32246c069073a0d6c12094bd08d207b417481b108ce136c19d907711960e8481b831701c61f3420f9081091a3b5416592b506421b4c60d8c67282a1c0c4738c6c891b2cec4a78f8c88d3) (ReplayFast.packedGroup 6 0xb0e6118c31188212a483d4247a9de29120fbc5fd14d5072e1e787a082ef1a6438f844882af07dc45688170395008e232815700460d74170810300de01a41d88177196e1de20bbc15700460d7408187d305b605dc4e38ac71b5d05de0ab802306ba0e0c170810300de0e541c987d301fe0b6c123806907621c1c18884fb02d2438c74c87ad035a3e6466285e90a2e19ca0b4d3ed0685055e011835d07060b84081806f0726116c07f82db08ce0ec450f8467160e0a742f984651d322b5c2338b3d168a53ec5a140cd9aa218d43da911e8047119422d82db00d2055c161802316e22f7c5fb8ab50c8a03343e082310d0220f48b188d71d962e1a011c4670e2a0b0c0ab82db08b601a433f88d111ae233442788e3112243e40b485fd17b62ac45b6834d29c2407c9228be517060f94011416982ae0b0c33f88d71166119c38a82db02ee116c03481692656461c1cd8a8085870b8416d82c502ee116c034846715662f745fa8b6f17f64cac45590f905860a241c48b9c82af0b8416d82c5088e116c07f810300d2119c0ab8ab317ba2fd45b78bfb265622ac87c87cc858b01a49de8b7882af116c22380ff02060b6c034867b0f8213bc5b88bdf156a19140668157058a2114459876482af2ad41188b7104ae42740ab82c3108a22cc4488c9f272913be2fe8df116d62ab432d823109de51526f8cf4711ae233445990f926562a6c6ac82c304ae0a1ca4c467b88b60b6c034846717b641d45fb8ab116da3d1c1a6871511a2233442788e321f2407ca708d5917062f9412b8eee82ef0b8423381770cf62d0c78a8bf48cf70b8423381771be2372c223845b01fe040c16d932b09de22ac4588b7921f2234c33d8bdd16de1f366ac82c304ae055e15583c302ad19ee31a8f4717c105de22d82db05c201a4233817717f62dc45fb8ab517fe2d1c32291df04622e7c337853d070e2be20bbc45b05b60b8403484670e2a19ec9de816917b62fd45b687cd02ee20f446b8b831d97224464fd059193d05a6233871500d213bc54d8aad156605a406690e9107a0f9464f8a9c8cf7116c03484671d962f845fe8bf90cf62ada765c2e105b63b2c22d806908ce3ba477e8ab317ba2dbc99588ab21f20b0c1448efa9dfb19fc46b88b30a724e4a774c2e105b63b2c2338bf51dd22db25bcc06908ce2d0c5478b45162e450c1188b789df70e0c5ce4ee9a3be0e0c5cd4ecb80d2119c5a18a8f168a437458b496b8cb60b123ddc7bb12d5117e3c1845e9d7b166c9e1826e9d6b45dc6884dbd803200448704343855e0d0a5f1c2af1b79084e10882128c4b18945f14c6da61231b2557c5bb220528ee29a8aae945b037c516492189e6248235cc5a90d711f2e3e58a3a873314e41cc4b7f82962dfa630c05f244925563d2895494c7298c2b48c60978718845e1413188ce04c2744c045018227660ee930913b10ed61da8e889d5754748074c37986e3372591c775164518ee2dd863a86870ec41a148318e8620c2741cebd1f6931769848c5c8d73166c35c4d8b84fe3e12362c6c529ad33c600d84171afd339654190fa94771d0ca124399846213ac1cc417582ea494a49cc7bb0f6a2ffa413c225044e08a451d42b79df60adc01884931df90ade24884ab1d55074e2488e388263040c0e982b312720ba40e982b30c4224e4986806904a20b2c03781311b162f1467284b906c504c6159813103a70adc0e982c705960edc0818cf10eda209a678c1d302060b1c678860d0f5933c60e982db00d20edc15b825119ca0d8a413c9a916b21eb215bc1030866074c1598621104e0b1c56e8465056e208421982b703a60b6c15984232219074e0e982b32129074e31082b3053e498c15b8cf100d24fcc0e942b78742188474182b71b1a244421980b902060b6c44c823b16221eb2741c2b7071a498a3bcc4670fa6341439344d589b6491a269c3930ef10fee26a84d30bd60fea721d327214d32c611c890497870acc8d54997932e1ef43df8bb0932f2fdc3e28bb4921740748c04839933640fa3f1d139215a18b2018c7e300623dca3f1c7e305060a0413b8e431e823c8c41c91cf07863a0a41cc9971e9e2f0c41c8f750b76242c75a83df10d642e477f490b996200c648580311c8532c67b98cb10fc60a0c72180f929012f0e4cb803d1e9d00c613a827f1e4600c47a04a1f9c2e0e543bb876d07420e3c1798cb513523b2a41ccbc30206390c41c8bc30206390c3f185c5143d338e15d806e97873ba45e1827f1c852f0e4858f7305761f8c5e18cb185023d024cbc9971216390c2e487e3143f09d439f8f22932f20e472181031072390c7b982771fba3c8a41cc2831ee51f8e3f188390506390a41cc90b1ee620e402d82771e4520e66a7890b1ee609dc791805b21c200fc75a8f4f196221cc41a869521ca3dd23f1c69b1ee500c6018869b0fc500c62f2826b00623dd43488f0f21ed00c634d9095055e3cbc15c8eb5010e16f415283c31216390c39f82f10b92038c0188f4e8fc70cec67182bd058e0b3c79789970fc63dd441c82f311d203fc75a483999c60b3c1638f2f0fc63dd415e890b1c860ae475a8a1f216e20e45a9887111ca3d3a3f1c5e5049e0aec3f14f0f86ae4cd2780c2b92129357e02d90e093df26a42b0806e9217242c97c8f4e9217040c485921f1e1e3d049138f0092171a6c30687e90206)) (q (ReplayFast.packedGroup 6 0x329c65f84331b0654244408877058212446bb42c1858235ac23f85c519de362223fc2c11ad6157c2ae8cef07ce36242e9884a87ef1cfc67a42c1822a4c042618ced0b3616842c985a907ee11fc2279049058215f427c4d459a2a10a42df840f1a8935869b58c5e9a8b10dc21484a70866326a543c42f085210cc5438d358942546a543cd7d093a360a347c68f150d34562178423085235c425384331b7133b698084c30b3634d45d44ca7885210bc25684ab0866360a2c5c58b19dd24a627887d1125131c625384ad19a910a62148e13085e365421b8423194e370c2e1840e8bbb16ec1ef44298bba33b46ca84291b5a333c69f442998e2329c6768d950bba16f420782750506370c68a84291c1d34fe2af855d2a0931c66388e0f0bba03fc34d827f2902359a676cc711c1e17242ee869b0e7e09d468a4c7185061776638810318e2177465382ad0abe34fc70792f91b2a35142108dc3081633b44444d45a5f236547018d45093637ba6a2d36b095200c269fcd451b2a09dc69f4d458bba329c2de8d451c0610842078dc29a8b09dc1408d151ace4d5412d4d3f9fba34522eec5dd084a370a2eec03f01f6157c2ad855d0c2a101c44088772942228c6d6804d00b60fbc2ee8d149a4f1cd4a14436f86de0cc20b4c29d02d226642cc85a1029e36da1e5c103079631fe03480231e390f2e1ce83ca88f3021c0448d2687970f2c07a833b00de116c23294f5047601a427d84ed18fe11e40da846887970e7419d87ad06764e2422383cb141e03fc19d806f00d20c3c6818e0a9a1f2adc682c347176d201e01c880704a9090611994b281b308e4009821700ae03641204b3b82a208e440d8b3b21d533ee26d9442936726cc4f7466f8c6a19ba67cc2d700dd339e34d8d44999b1dac19044ef999a13bc7ad803099bb0ab44e84ad388c60e7c1ca8ad28d0339043408e2a83a744b401881d31c79332615b82a7055a332266ccad7164e2d141b68b2c999b13bc81f803109223d624e6c9cd256933267968fe709263f6a625c77b1895272664e89c8998b3d9c6cd90ae993f09cc1408fb2993b09cc1408ec2935f083c0bf89ae85c33a8413b8eb080a7014c170433980a60ce2538c05314e132660298d729927014c6e740d580a60352631c0531f0511860298460943f014c50f4c5980a6385a04bc053012d0ffe02983fe98ab014c81e40fd80a603f2266c0530999273602989cc922b014c48a4b4f80a62d3a59cc053167125fe029897e981b014c60640f780a603da4fbc05313ed314e0298c989897014c7bb45e980a617a21d9c0530765311e0298e8c986f014c7224c3580a63dba618c053186d26260298988981f014c61a494780a6251a591c05316451e6e029879a978b014c66e4ad180a62b42079c05301e5045e029811683c7014c0f1451b80a6146a5e0c05318a5046e029811a8c47014c3114b8780a644f25bcc0531a092dc6029909a96b3014c5e24b2b80a6312a52ac053199129460298c92947f014c5954a3980a62952377c0530ddd27be0298c9c8e13014c38449df80a62d624dcc05319890b0602982c09367014c4ef483180a620c2083c053020d26be02989b88bcf014c2f3488d80a622324d4c0531365267e02989ae8bb3014c2ec499d80a626a24cdc053133d26660298998932b014c4ca498d80a626324bac05312e9258602989608d53014c35447e780a61f9a4a1c05321691e9e02987a68e9b014c3a646b180a61ac2491c05313391a8602986a085f3014c17c456780a6159a2b0c0530ac10afe02982be8a0f014c283432180a60c82110c0530441241616493fa91df0b3c8f248e180a63152234c05308d1237620890b291af017445148cd80a6075481481dd020d211e29e822b256643bc8f3425b8952096a41ed15300a64f844b04839968a029c57b451f829e0a8c8b6835900d222ec18088390fa6090c4708311061e271c666917104e2318467c90d7059e1a7c16e87af09a6147c516846a907345b418886e706b201a4179869b2195209e02989ee8e931e743a4413980a6010417c81830271206e029823914a100560a78014867f0cfc47747cd808632f23d1c05300d206443f347a1882211523bcc4a1094600c21dbc4ad1c7d0ec634d8b5284b7129c0184219859e48820fbc2e900460bb2074c22703a2206440d880f100203a40b7418da286254c05381f7124d014e10c8d61062e014c10c8d0f1c19014e12d80531a1e063410c88dd076e0ec48e7832505d201a466c82a5197a33ec24c88b51b4619246e8882b079e1774703930f11721a8c69f47739aea250a305c0a30fb9014e02980430319096e10c85b719cd063610c88dd04ee063210cc8dd04ae08641d892f7108e01a43b987790c161e8413a825a8f43468c0294779a5ee311a3b9c773108e119c02985c9214e107c00887a30fd2120a3b9c42d00a5096e0298df318b101de413942d1471014e02980771a1e318c12d8cd9064a358212dc25b1a1e014c2568e0d062e358203bc27511b9014e3b992f704b6311c5848053094201da3b9d2f7062e311a3b4c7690ee6159238ac5e5147d1ace261933c825f248c78b4025804a006409789048d03071c74b433988ce183419c467ba13e2d8c5e08baa8c8b10fc22c8c0e8a2f1acc2ca44ef9072266c255849320dd0b8603494a11e6e1f9a162c2292691) (q (ReplayFast.packedGroup 6 0x49ac57541f580b207d422c83f7072e44742c4439780b20fdc3bd862f03ea116422d86bb0f221e342ad87870ab2306453c8c1d24d61d745e488f5072e234c6a88b5687ef54440fa80d507ba156c2ac8c47087d0cfe34e832083eb15642af855b180e0b040fa84210846300c06a8059047a0cfc66a848f0936332c668847b0d66330c1d083f72642336a19fc5590abe156c6038c0301aa016425484a3092e37346ef847b0d660e846cf932107ee37d211ec2c101aa337c2548dfa83eb156c2ac855f180e06d460182c101aa0f7402c86bb0f1a07d42a68c090a9610fc99d81ed0c5e2ae411e893b17760cfc5c545258ab2157c02c86bb0f1a07ec0fa8787036a48cc57f4511a162043220dc55b0ab22fb20efc1df04410fde05680d5006e16a21f8d3db111a4d0a100c76b0e1103561fb83f1197e02b406a82011b06071c23f42018abe156c10084570a862f62100c0d50ab201641f883f7015a2bd43be8bf90abe2f6c2108d710866116422d95091b1e2fd44448a7b0c6620d464640d5aa220fdc2af855b01aa08fc0f681b50b7d03561fb8e0b0abe156c10087870ab22fb45ed81b5267603540f68ab114d208f448e8bb087e30fdc02c855f0ab615742ac85cf0a22161c295841f0c6e2fb45ed8be513e614940da841b084e07b41f88b1c8c6f144411f81ed036a17862af855b0b7f115c5ec458787ee10b428881c3015a3354019842f083e37ec6dc82ad2a121fcc97f4511815a10bc20f842d0a2211fc0e38dfb0cca36e2288c42d083e10bc2af8cd519be331c23f853f0b7a144223fc55f0ab22bbc22b8af487ef0fdc23f45418abe157469f83e918a201342d943f780b2171c214854118a20c946a482730d360fda2a0c42900b21a6c13f82751a9233d42f28b1888ff10a46c4847f0506314223fcd8904ee33d414093551a9110a66d3805887df33bc69f8c6487a7178c98f8058821b1a9c08683d2815b02b463b82c186360162056c12300b202b464d82c107de32842e393210e2e1d4c3bd8ca50952321c97e841f15a6323c28185bd0c6e01a433a846b0bc2537c4ff43ef815a326c1f78c8b085212a4643442980b2157c97e8c33085e107c6598ca5191e21e4441950a87df0b040568c9b00b2124c2548c91190e1ab4261919524c10b0664b80ad093e326a056c0ad085a321a056c0590076128c64b80ad19421df499040ad8b6a10cc2108ca5191e3844a854059815a01641f782c1085a326a160c0ad07de0b0463b84ab08510b061f780ad0582324402c8429085a124464d42c180b202b416083ef194a10a42ad855908fe30cc216841f1936323c24e87592a16325c4428c85114e070c2a0447f815a0fbc02c9319050632821f7c43100b310a41f7805908fe360c2558cbf04fe0c546a44495aa1635c223fc05907de10a42538c7104fe0c546ae4059892a31441f78d83015a321c23f8429093a12ac2488d7d197e01646bb449588fe0fbc2148587094e12546388d3518be373402cd32d190a016402b89d88b0f10a41f780ad094e326a23fc3ef015a11fc0568429094e03fc64d447f81fe321a045c0930122022a1f7c0ad085210d464384ad18ee02b421484950942324464b80ad062a07a46408c8504fe30ca056c3ef0852157c2c380ad08fe34d42df8d8288ff02b41f7842908fe10b433284211ae119962af85dd96ea102a23fc5b9094210842078db4815b10a41f785b90abe1774056884108fe10842888d7088ff02b4420842907de16e424a84ad0cca108423f840f198d19962ba8665194e154c2af855b0ab2108422d85491b6229e458280a7189d329e2ba8ca692df157c2ae938c88ff02b442081150aea19942ad855908fe004c09a887b147e14545f6447f8aea199468184c308fd19962af855b0ab230242a48c0688ff15d421090b308fe11543328ca7073e013c4b74ca78ab22fe223fc5750a061564228847f0f8e2fe2420c5dd0b0e10a41f785b91b0631c424a8dcd1ac200dc20783df1b7221ac04d88751a7e367a056c5dd0b0e10a41f785b901420b040568d8318e200dc24a88411b9931560818c549083360c21f809b1b3e31ac2328c5518be210469f4c55802632140c5910718aa03c2635c55b0ab22a1c623c41117d92a1e2af855917b502b62af85590aea2f6c1f785dd0842116c22c95110aea15640568af5168629ee31a80a714f502b62ba82a50fda0a940568d70909728e48e745dd8b0e0fbc216855f0b7f439441590bb0816107c6dc458788520fbc2dc855f0eb2129c24884ab0b7e161c6bb841f0a2236c22dfc49d094e1d642dc855f1afa107c2888db48b0f0fbc21487590a5616e4050855f0b0e1774425841f0b7d212e2af841f24b2164c98085111b3117761608d6b013610fa2c3c7590abe1574872920b1056161c95245c5855e054a2dfccc70a230ab462743ef858210a42af855b0aba14446c785bf1bce10b46fd84910956375c66f9259083e4c642c98dbf1c124c0404484091b5222042ea887707de4c0c026914d18d516fe16085111b1e0b04214849d085a37ea288c2c1085214442508de68137130c22583f91806026c2bf81068a230b0421485bf081e12546df8dd70a22129c6fd45118ab615642ba851117d916a62c585dc811734740458d7088ff25846239167098a144c19042c1885e351454384290576108c68a8437190e) (ReplayFast.packedGroup 6 0x2b4218843508b211fc1fc806100ca10a41fa811b092510a6214846309f510a621483170159124e15c896c87f3235ca7a914b12f60fe4261871b062a273a21cd4650552274a056c45929ea119c36a92bb015a4a1427a843888ff1164a7a84db08fe1b5495d843888ff136c18b842988b210a221cd141253a1b52214c69b1299109e97e872a883718fc3c0441182b21eb204bc05708a901ee0078017012e01ea204c3cd079e40ca1f7c02f28b50ebe2488493006105ee0bd818712ea004c6368e8900be0eba1f4cb4315ae2c9c36e8b4887a709144fe439794960bb2196cc0500dd0c8e2bf824c85ef28fc51c804a8587171c3a686088583159487342bf85920a6a15ac4e510850ac619685ed04de00644ca425ba14653620f3ccd303ce0ba211ec2bd05be0c8a03cc07905d1000600086768407000488b42018002208a0fdc001040507d600087ea83e71dd466641e798a60d8a0f0cc4118460b0c12d8f6283bb2b1c5c3410d8a02253a083c08503e645fc5db8a5d256624bc45681f9251d03ee22c8aee81ab2fe45348af517622d0c3dc809b921207e47404093a21e2fe429f8af48123004c36386cb05ee08043b586950f9e1b2c23380130d8e0bdc44683210f5e1b8c25c809b084a18b4158809116024adc049409b8f9e004c17b83210dc61a5404d84251afd026e23382b1017a4c8c15a8b4f00dd024e6b186d4811f0a0c719408d82360e92045c0bd0166078415f84fa80b3171c354801a800300041e9808a8003000404d80930002026c2188d6b00b212a418d8cc281170004045808d1b49022e046808b1ba603541f4848f1be90236141808c81170234047806b011621fc47687ac81ab02340fa82831b11023e18b8058811b016418b808d0116000404d808f1aae31246a683e900ba357499784a91971023e140808e812710d46cf408f8002026c6d288d718c90236000809b00b2023404792fd1ad603ec05681951a920a046c4408f813610c4628408d8116026c2188d7c8117022c251800101360e5c0fa809b011a235c628408d83ea0a0c1e98d888117026c16080d50582026c04581dd011a4fcc0c181850852314413f8d48811b026c0ee8059047a026c022805900d2060c12281850026023c01381151b4e0232047c0591b4e0fbc0338059011a1b543568e1b22a9022e16083ef01361024009808b011e075408383ae811f0b0420480690026026c02284db011601fc1f7805918ba0a941f48429011a10940fd84370d5a4554979811503ce35c485d8d8f1926009c46185bd218e0fcc292408d821a0162045c09b00b20234049808f12860c4c93e84110872022c6bb85111a6510462af855b0aba15642918c0108ae302a204c059081208f66d3805901360114a0b810d9aee0c4c699810d047a224a204c1e501350fbe000809b072f10c46b542c185820e5a0f3c09b008a01641f786ad22aa004c08a80270632079c875846100ba24820f3c013008a0fbc0f394170b0223343cb93be87df091411f941687d310d404d4397813610d41cb43e788ae2ab2056c05d283d001e009890a800302b40fa809b086a00046be8d8303f6220443b8541093e32fa000c09b084a10d4056800107ce001c6da43e790f2220c2af855b2a1a16142034007893636e2000c09b084a157c2ad855d1a7e25bc1f483e7000e00042c183df10d642ec2048c570e5e33f211ec88303f7026c21b8425092a363a056c0ad03ea026c02c8437084a363c6b8950b110221dc4b78cef19ea42946c440ad999e026c2af855d07d2013445180ac83eb10c404d40d5886232fa056c96f1a7e30f41f790a500b1026e0fa842101aa1044254809b1bea02b41418c5e815b035420884a903f6377c04d8df5050224646ae409b81aa104425481fb1bbe125c6e6809b1b3e016405693210ef608f420d932910f9106e02c896f214a3422208c1fb0582035466a8cd1091e332c04d8cc30836104466d409b813607d220dc0d50b6a02b401b858b07bd104602c82c103f63344207cb23264107ee160839701a907d616080d503ea07ec1cbc4a3093633520fdc1f5058203540fd8db90952331a0fdc1f5082202b4a8490bb10d60b0406a81fb072e336c2da840e872f0164990877b072d07ee0fa80d507ba016425481fb1bea4c843bd843e88230b0406a8ddf095233420fdc0d50b6a34320fac1f50a8617840fac41b03ea11fc0fd85490a56016435d87910f1a157c3c3855917b62fe422c8bf50ebe033447c8b4310ce44541c88bb0872f0b0406a80ad198e337c2dd840e83f703541ee81fb0abe11642ac81f515fe02b42338a73014e2d343248c6b087d07ee0fa80d507ba01641cb82a5150e4814208845b087e004c2e5851b09924aa429082110fe21ab421384550a9a07ec265934319d61f4c1d241fb8f1a07ec2ae8559174629d46098a2d22462dea2a6c5cb0ee219042f3801a872f0e5c2af855907ef116c5ed439781aa0f7402c855d0ab20e5c2358411087e172c1fb8b510a361484356877b1f12194437287d313510fde23580d507ba10444b3439781aa0f743c8855f0ab20e5c5a68b5b166a294c208843f0c5e49aa1cbc397082211aa1cbc1f501aa0f7402c86bb0f1a1e1c2ac843f0c5e193c1cb83f7184a2f3c487875c87ef1e4491d80590d761e443c687870ab22f4c890875c872f1e442ac8a471616)))) (q (q (ReplayFast.packedGroup 6 0x42b42ce42fba3461caa172d0e1012f017404b424f97fe2fdc57c924117f503c60a880f109ad052e3b48ef88253140c9fa8058820352540428aea80b30164735810100b6353c02c8e6b0202016c451814b00b239ac09481010206093c17682c71f7a0af481190030b8600f44c38ede8297040402c8e6b0252040c509814b129d093e34a84672006016473581290202016c34d869d181a093c020803f011e285c256894f08c61164a7a88eb16862d1c5278887167d093e08080591abe39aa080c12900b239ac080810321e20866009869b239e111c50a8b0700fa435c17689f1097227dc4f0412985720abc76f803500b239ac0808fbd0206004c09490210d36473c97c807d0e7e18243f48b070dd6523c8018f910ba6403420485c300aa0aec81182191056439210cc617010e42e445c87dd195e0bec1b283071fe504a62f982a500b239ac878805b1a9e264a054c7d11819016603582eb00b24084080842a80b317cc035887e808b12cc3fe8e8a804f0114013806321920c7419594e8808b0164022806324420b645a9405980c653a403182190b8e011403180590e22262a02cc32f0642179412780590c52188c09480a905720112094c045004e33cc15c91cf009501160228cf32192043e8e7806e808b1794864802700c634a4137832b0639009e34d860d0d3633cc0319221059e1794137815b065e4d84864847b00de04a4195831f1b02043c127882705ca1cfc2c9915506e6011407f80270166316a1b9d319034201d459283728253179412785c70e2e13f48c287d5137604a43cd447b80c6488416c918b0bca018c91082d905760a94137832b02b60c7c679936121920ae498c81a1164a1fa48aa837384aa1fb44158ff1109240020efc8dd08d5075e0eb81de860b11ec5bf42538e2e1c8c34d93190b920c7412985a907060dcc182899d01822d022d4c7230e2e4c6418e871d0d36107c21685c90e7e276c2d485bf8c1216d6895874c8b530c741298a290a46166c1078a272081169670591568b1724ac7c945878f7e1ee4614458599ba27441538f2c8b07119c86a412580660494305458194da29bc5348a5d246a29121e2c72107890ebe1d7907909563d7a2bfc2af13ed15961548c168abf2c74235455b872a0ba22acc0f304dd153627a9152825f28044ee402d886200b40818fdd25f22722016c1031fba4be48f492fd005a10b420f8941011e00cc1568e0110661fdc09792ff09564042097c08f038e286a016c02d1ce64be40818fdd08f100b6047802d085a40ac141902f08621724773812f038e107c80a92ff0ff2232421790310b7a440c2ad948a825f3b9c7e282ad056640c2047c08f025e10b479a412f825e3cfc219808e825f023c1d384351d49023e0978ea50ab2023c3f68f34811f023c34d855e811f3cf42a6808e8abf172439f92f9235d156615685591e7d157687f860f216d04be2af855d081e3cf4047872f025d157e2188b8c8abb10c479d8f3509363ce22adc6750e7d156615382b31e4915360818fdd025d07d60fa93688a831de4794452585c6147a288d24d21e914062d2899c89930a4c17944978f7e09060658240892b08148e44479944240ba159c1310566284c1c18695056618840988a1308f20e544888d8d17860f1c11082ed058e1fc400789af0f59124e51f8c6288f31a5409882b31426188451a806f0ca20e2486b87f0887310e48ac8e7509463a1a21cce351c76122471c4379855e19f20a5c3f500b6090c1bc819b2396457c0a5859b072a4e8477c87d318190fd602d85b286ff3fa41538f0a86f3090c0a78d1e86d33bc423540f180d2004c0a890eb226a066c02e90d701e10cce1bf8eb6864f2f042ca40c188ca03020bdc0e308f202aa060c17b08b603020bdc32702f603fc011846706660cec2238719212a511ca3a82cb03420c541b48a2b1f290da608185f301c615ac760825f11ca21cc3fc836902ca33744e88d131e590da60348467155a2ac455988a915490cce578832788b6008c07f8b0908ca03048be84670c4a136c2ef810328e23a643d280691f2a2a2c1e5833305fe32d20bdc5df08ce51c20aec4c709f5030623382d70e8902464ab8c94811754d4356815480c3018418b82b901160ae423380f680c30ae423380f705720184045c0910da901861e1869b00c210c4212846305721a34045859d0d2a1f3c1af85d102ba03044ef951910d225ea0aec6950f9e174419d83690e4a136c21c8f948183004c3ce87491619022e218842508c60ae434d868d0f9e1a5423385d1212a0b7416682c706d20c84045851f064e0302045c7cf0d361a5421882b90ba2109421a846308ce1a3484a82c706d21c9419082cd05ba0d7c00983150182018c0458cab02ba131c4e740c1823632ac126822112ea0de46a981c081231cbc34d868d0d3a118c0308435084a004c0378091017a02cc0f28cd707e9024606087070122119c6558b0101fa228c0bd84fb092654c4134449389f6119c16e82cd049a0ecc75d847f904219ca0bdc4db09ea147c8b5933d04d2148c16e882108fd030623380130e4e1cac56381dd08522e543738563001a005c16c817b19ae030223fc4671f5a3b3408380d488531c9c56383f98dce3e621fac0b3017a116427d8b81002600a408d846700be0b3482b40ada06a237c7e44065952201ba030c0ad06be) (ReplayFast.packedGroup 6 0x1b1604980d51bb2041c4818ae68b8733fc8978a5489731f4c25c42158fa60852004c5c3055a4394403883300121fdc93846b98a261ac22afc33b0046116c5d888a117b506be2f181af03da33042af46b38afe0b4c84582f08d5f109422a46ad80d232da354c53f014e4eba10dc1330435073e29e81ce88d3069423446a7854a0bca10fc53f043d1a862e3897f12191a4e099952c8c5318a44c24691a67a2b6a342c02b18cd19de1568ed68cdf1f4c848466584421a846cb46638cc6473c0ca90310cca0a0432490888ccb228c02d8fb70cc6473c0ca82732061198e331804121c2016c7db8273064a40c2331c21100864be4870908900b62c0a328c2a501ed192634d860a8c7f16f4727463d850209fc714441b8cc61e7c3e48311083512e625c872c8b5f1ccc2d743d3869217f44a583bf0f1e549a04ed12f013a0f4a31bd11527064842312c9a503fa20320c2c1fd134905e6034818502f23172311c069297518862368d2a8c3b3ae413b8ed88907120c86743359d060cd2307c2831c75182e015860c85f30be415482ad1da517c621781f085631e5c15840d981b202722c3c7a3239d00960088024835f083c0d742bf8f86161a04ac095057d0fbe01e83ee8bcf1a24a234213840a084a2f0c5930d710d760119374850b0d7414243cf802633c2028c3cf00a106fe0df8d3c8bbf327c4a045db8f2a27aa2d7c4e10d0906be0d881ae8b131f1c56043b3876623822bec0431ff5133635784cc81ef03e407b455788f212342568cc485db1a5417682bb0e750bb661382ed239d15064108a1a88f311e41408f60891b023c14082731e3d0bb634a8069057601f40c584a305da13cc8f4854122a612322a0c3951751093e1278a6c85db0aec03482ed0316128c8f4843308d6108c159867d01be19c422a88ed139d12ce44686d08947128c2be87130d261dc43ed84b307222ea2259c4a30e261dc47c444a38d2a128c38389a90b11128e34a8c4b0c3a1622247c4a31ed63d2c2478f5c8947487425493ac89230f0c03a448ba24e51220e7c92f256607e40e788ac82af14ec9d581570ad911a688a92830f091186115853d0c6a19bc3c591be80031aec3da85f300021b4c392416582ca023a228c50304865142226c04918c5112e0ce92f90e55101e1e18ec483ab0164251808e825702fc0598a37047207540958460866b39dc2458e7e85f33c241538fe684331f3c3f441398a7e215a088c7d1162502be3ce830f066902b6009807d21ae04e203dc0af00b100ae34d810302221f4438f87110e3a1e5c3f4808100fa4be4015818300f603c42108ade80570444388871d25f21654081808102221a6c3e8846b08821fa403e9153123e32f4a4789ed089600ac24185050b5e1c4438e87d302064be434d89f105e20abc15282bd015a084660a8ddd1e9a129482940ad84aa20ac85c90bb015a15043bc88e9171d02b646080ad080e3d0a088c10301020d7c088869b04221b3c9f5873f05f235b44b4835f02060e4410c42f986360846081808106be044434d8b0721ae01f400989511aaa1ebc8e5844d03060be4108845107060e44a5182ec88a308444b4444d820602041af81111aaa25443d791cb0d361fa403e8d6d2742372497a41118d361fa4081808103161c5c27b872302fe11ac08886711a8e1144820884a8223040c03e80810d361fa4391870b0e2e062c0888ca907060b96a1082f282231a6c4ce810301021c8c38b818b00fa0444138c9950639044627a95290e461c2c0c884f70316040c685851f04e21cfc1cf81df225101ee192804121c24dac9708abf012d00be37186010be1001623d807b164a369c03d8035000a00bc7164005805e00d423d844100f62c9401585c1022210bc20f842d1c56388492c8e27000a16442c987592176230c86382a50ad646ac6c68491147e0b94711411180f611ec08880351c4a2c94216849d20a10b96a87846882234c64592407b88f64dac081801308f60b9403d811100b6242a172c4b30026251401582e4822312cc2ab872b0206004c23d844d089601ec48580190bbe18ac31e85db239e04cc3d384212872077c08845df8966155c0818013089a2514169872b25ea1a6c2cec39103ed155e18d847a89cb1f1c499832089670c9423dcea7085a16a48468ea70aae13f41f1859725fa12cc97c8ac70b2211ec2c786c50b2600ac20f859d09ee13d49cb88211962016c2ab84fd0b3a13dc8468ea7083e0f8c2c992fd09664be456384f5272e165c2c8847b0b1e1b142d48821032207b427290408b5300e401a8eae8b3b473c84645579d4e423497c84b309b63a9c213908c89fb00e4a0d44b3a11a040c2ab84b31d4e4234235842d09f9155e2ab8ea7211a4be4015859d002601f443d87cd0b52107c22a45a9a5fa168a2cec1032119155e48c908c89fb50e48e744b3a11a3a9c233802b239e063c87080572a26247c90f842d214e164c2e78bc109dd11ee2178ea688572fe42ab8bb688131a4462c437388560dcc18d8fc486e701d42178f4906e6102415384a71f7d10ae215842f00e910ae047840906e63d2415384a91f7d1026219807486e701d42198075085e0dcc7708ee7094e3b6a1b9c2a50b961a54219842f1dc2146c76d877b27b60dcc24d805886e72234992848f1db90d9654184ec865f2cdc2338a4c863f1ee4a958fa8860f)) (q (ReplayFast.packedGroup 6 0x107c218842d02c6040c846809302f505560b1842d0862107c081846703de008c20c80c12632468c6738583211a003c30881af0fd21a5c2b0870d08ba05542828743102a15fc1d282a506e214c40bdc5db105620cc85d87f702f63bd498e8ed286e3106406081ef19ce18442b0870d08ce040c3f4858308ba05543a18023263206bc216841f102a0e941528431211a058c07183710de612ac3ac8c3b1ea111760f7841919ce1a5c8d18011263203042168bc509dd106620c831703dd106621681ef0a420124293842f21fa535c006835308320e7416b826908b91066081842d0a42012421781630862107c071855f08320dc437984ab0c1d157e2168431085e119408180691f3a14c417c85c515b9149e081842f0671148629090a70b1e07bc0819261085a107c22d806921fa0d4c29386e5278e2af490b8eab12f62b74298c49f093a00c2293c41f085a07bc93090a721fa164c65d831509dd14860f78023067610c420f842f08ca01a423380e327ea239a22ec42d08ca040c0498adc88772adc5408aa5068a2ac21b8d05f140e3c120f7c02300d211940f7805908b60dc4672886886e307bc22d846502060dc467c8bb100d22ac411783bb10ba43e45b68bdb1ef62e0a1b8c1ef00b213ac1b8845b020601a42338cf915662ab454e910115350dc60f78069154a13ac02c41ef98fe10b420f845b08ce33940f783710b922d4c513820f040e085c0f989510a4e10ec02484428877468c1b8c10300de07bc3958da700d21b9c232845b19ca4b0489c842d0862107c07a810513224cf429083711c162084081842d0ce50dc64c8897304420dc4721839d08b907be01180691d91058e0b1833b085e040c233871902c610bc08181ef04fe3a6a0f7c28102c7008c218841f085e040c23380e303de51940b18e9b1c563a14044895b054a22642b54163885e10c40f7832d0206519438b841f01c60a0c84490670b8202240b181c30b8a3b546834163885e107c0f7828320ce1c5c844843102c60cb408194650046116c232806908ce038ca03843b03ee0a9450e87f7106622d418a8f7088770b5c1638ed508750cb61418f0c83df1c5c0b1846703de10b42178103065a3a4474b849d1d3d0cb60b181af08ce2d4c216842f065a09d47d841af8b92119c30486110e1a2d4c34b80c1004610b4218841f08ca040c92c81af1482232c00785b50afe0e8c669432d8182058c30885610e6217cc011842f08b6119403494070e521cec39f832d0abe2eac27594c2865b29fc554832d0a6220c4553473f88ce2eca39dc06908ca501c06085f3085e119c70a8bf528c62bdc8df883117f910ee233843b16891ca61cf84650125058e217810308ce058c816871996a639420b1c103085e058a38bc42f02060c5c73881f3050640b204cc0991ee11c56156856b0b8a5222388c6590cb62dda045c6e501151c2e70286e703e64b9a382c1f30e591ade18b820c81631adc15680b08dd722643d641bd837a3ab236dc2a506e60dd48a2463d8c7a23f41c693f28d43079415c80fc8c7b0b1c6a1400b8212002a2edc5bd04a912ce89584b288e3409c43088e308e1002e043800b216d171e8f7888f236d162e3bf89e68a371a6c58343f18a36172c1f844d18c7a2a4a25ac31d0706481a0e8c7c703a1111603e87e721ae0702221c98d09dd0f161e28ab683e7111c34d81f286270c4c25a432d95562a342308a7e83e711141968391088a0bc42e38a150c12178c20784650e221c140f9832d0206176c8a4844319ce0e74178810501ea024c175886909a2162a196cce7081e0cb22edcce70b8e1cfc1888a0e8ba73a44a1d8e24888b1c442218ce7081e171c8e78a150e7e1824161806f19f2178c16a876b1b92082422285b50bb6077a222c38b00dd110e2228443096f0ae407b44b599ce103c36a806f05b21c52222c6490887103c673893c840736743584045808a023a0f8c233045229220a2cbf7176a468457c4055828a10cc73881f10886015470e41458406051415d8e70828b07c42218e1d0c5e051421f41f1885a39b420781f088870ae4101c40f00dd07c602c8da7093e023a0a2c41f0d3605142118e70828b398c8de886b10ea171c39f8e471a36285430487170a0e178c02c8e65096e1fbc73484b50a324d3202ac4211cce1a6c2e3873f1c8e398c8de886b21760224a7e840b0c2a21bc46288730ff221d42dd8037079a311468d8a150d421824283806f0ba6178c39882a5117239946ea8d5b155e460c222844300aa1fbc0d382270f6a1f740a286db0405045656f81f1022a0782371c5d928d51b763ef825489cb0acc1b940cd8cb203320e8cd550e522544272917681cf34bc0e881f90246039c03592ea8d0f073c36e443d8f061e2c341443b967a258c59643c5954a214c55140b9857602e47f741e7962e2d0c5478a4f1692032411891b920d104c66188519187d02e615d8467086602e408280f5062e0c542178465139e078409883c5076504c605c8023026201a423387770eda079a05cc02308ce194c19d862f01722d1491c8b2c817302e401182e9059e1a1c03491cf0262274c15386a4817302e421e843b08ce1e643d28b79004632d4371804f062a42f2371c0230f3e04c468b41e785d20af416f84e503cd0ade15682b68da70cec7ca44c9899219f2365c1331bc91b1e12284f325d5) (q (ReplayFast.packedGroup 6 0x246478c80d30bde33a2069c0cd1232034c78c40ff8b2a07844b083210a26167a07ad1130ef234e2069c05b039a24642ca81e11bd24bbc8af82cd0b36167c28a8a71239d033612b827501ea033406980ff02ba3f0c34d815502061654040807d0c1a1fa448f915282bb095c13a80d301fe02e40d0827702ba3d2c34d81032902182a0aec0b9042216540f084a52226040c0ae84812a523fdc81986a30d36058c41581cb0c2a108481a415d820602e4108859503c205ec81988d72576132c03e8eeb088217740ae903482f71a6c1f281030c1a247c04041638172084487294811dd503fe73b94911c95034e13b827512322c2473d40cd81ea095c6c2807b171a155c06680d3152e1a2c34c807d01fd05762298367133e08649a240f584ee09d412b80f50ef205748898919076e1e4a0aecb0903c21a6c09e84350c1504f63bc8bd081ff2f142ec84c50d7103d6066855715aa111c36a84670f9e2e0403e89d50d162f12066c55715aa03d4066827f01fe04f41398e49095a38ba07fc7e90206020403e80ff22a61b94957815591ae182a09ec27f026f09cc72940cd8aae2b5407a87e9011e01ec06980cd01ff020403e854c81eb18342ab40d3811e040c066ca97095a46b204fcc210eb5013e9fa9272804b23c41b9402385762ea200ec01d062e008a00ec025003a0e7c0278465020602e45ac86ad00dd009600e804f01a6040c0118315067203d4012870d16560782012c02302060c5419c801d0f8e03d402780d30dfe24b44a3859480471194034801d02060e7c03780f50a05007604f82d700460094232801d0183024c8bf4023819a009403484650046501c060801d01fe04dc22d8ae70a7a196c3e084770c8e22ac13d90f91ab22eaa09bc0691a1d03fe01280690046007404f8ae116d22a6407f838b16c103fe95988ad102e06943c240cd804a1194049801d004a01a4232802312062b9c21d93d7176d030600e8025004601a42338bfd15ee2acc5d983470689007601180cd08b604dc060892510ba43e41a3846517b6030407f802500d21194a0381030cb200742f9813d16da3dec6ac8b8304ae0d4c3d6413d85ae027a09bc46500d22ac207fc0cd004a030403484651596501c23380ff20ea007207fc65908ca0fda060c46701fd027e23380c1013e03fe2328bf48183027c012802308ca030422d846500d2501c06694490cb22f6a066c4651761027e0118467026e0334012809f08c214f48bf8bb2813f2b9c0348465280e119c22d809f0c6a03fa066c02500d2008c066813d15122bb41a384eb24e5033623380cd17a904f6012802300d21194a03813d08ce26dc2b988b710ce480c5db413d80d2368209bcb49004a2b5c95988b710ce44540118b2c8217306c95988ad102e14f49cc82ab10b103fe08580ff12262bba085c91317c103fe29e848a819b119c04f8bfc81833c545a1409fa2fe14f457b4025873a009401180cd0206119c3758103073a0094037846500d2140c0668251079608ec0698467081e2c1c060871d211e26741d986290442027c6c240cd873a0f2c01280ff0046040c03784db08ca0412012c0b9062a0c5c465845b073a03fc1c9838d07420f2c11d80d308ca119c0128dd901a611940348467021604dc0668acc826f01a4a3b410b88ca119c0858903136e13ac3b288ad11b637b43b086351765042e069846500d2119c0668dab1bd903360858d27177603345e7410b8f723fd46e28901050e1614256825e804b14ac7058025139e10fc0fb89b5083904161b98f9481eb013c08580d30e1e1c8c3e386cd020603d408283b316563a3a085c7c7009e1b34069810301ea04141d9810b133a1dbc0de410b8f8e1b3423280691729027e18a846500d205740698103013e07cc0f481bc813f0c6c0348465026e13ec014815b02ba083c2a3810501ea03fc069810313720b1c04f84210379034e232810300d2107c218842d02aa034c98c804924b216442cb84fb01ea041422681d7041e3b94588839d0c7a1eb2069c431085e040c08580d31d32042c09e815508ca01a42819261001e0a940b192b51119058e15291ba827b042c0b1842d086210bc09e858505f212ac33b413d81a6042c152842d0862040c233817b027a33046c682c7160e1eb209ec43102f60b6c069810b054a058c216842f145e346409e87950e864ad400f85d9056d04f6216842f02aa1194034813c82f7034c08582a502aa10b4218842f08ca008c1098cc119c201a4517813da9ae140a069c10b054a119c0fb8103086210b40b18155021601a423292bf0a4e1c8408280d3056e0ecc16582cf2931042e085815509b6119401186d30046042c0aa84db08ca3e54232810b00d2008c0aa85ad15160f2c373813d0e022b64564413d8046119c0fb80f5020603045a9882705a61cc41bb828719b1042e15784310206423416b817b073a0e7c1c5846702aa141409e802309b610b4218841f085e040c071810b28862ba4840867315ba2e9c39083530bd104f62e4860d0e3a16fa085c02308ca2ec4011806908ca501c282816308ce038c0858605184a2c2c18f863723d616e449f410b804601a423294070a0a055426d816308b6119c38892010f862194431881d10b6234c34185b10bee20847668ded21422db45cd8ab10e7a27d418f919f0c624a6c09e828b021505ee1ce839f08ca) (ReplayFast.packedGroup 6 0xe7417484670026016c03c819b002a1a6c61685ed228201d40fd909880eb07fc11c8467073a004c02d839300f2066c34d8c2d0bda45041748153059a2cec397805908c61a5403a8a0282ef2ed40bb8bf684f70e0c1ca839304db119c06642518f9224b211dc65103f61a6c0b48695193a0ab42ef421985423222109d0d7256d07ee02d88a3054a119c0fd805b058e435c6c341fb82d21a6c34a87b083df0b740324169854a03dc1b9869503de282c0b4802d1b4e1a120f7c1ef0d361a5456185c50bae19d44e48169006e1bd41f64169854a07fc23390d708b21a740fd82dd048605a40708213053e250c4fe848683f71a54152846721ae01f40fd82e90592086411d8d8d06ea1b6c2c881c107c6152421f423b8d2a07fc51c87a7005a0754505421983f60a94108c46308ce1b12107c1ff253a11648a084f5250907be15281ee83f70dcc152820f0b220f8c0fd420f83fe08e46c68567071a0a74150800f190507ee34a837303fe08e423385a10c5610fc22c81db0fce07fc11c813308ce00444828df714720e020f7c46721ae1a5403a92b508b2017434e86ee83c72cd45298965169901fe0098f11005201fc086417983ca05e48f041d7855e42520e5c7cf1e61065e1638c7a82f72fd40bd8af707422ff429c917e82f7065c5fa4145834a1cd429f87b709ba15bc8f992ad115e22ac45680a7113a214440b92e5233a0bd424c916d097e0e4458f40e5927203943d9846317f503962318bfc81b7028407281ed034607ea06cc73513cd027603294128037001c00d8ec928de0cec04e814f2846019430685750ce62b4c06c81cb069214fc5ff40d995ce14fc5db401b9d9251bc003833b00d2019430682bd0a12006c17987ad04c60b1c1c5814f28460e7c034860d05be0ae426880d909b644bc0ce841520390366a218ded1e2616043558ecd174e275c5da8b91138a1af43198de110b2195c8b4401b9d9201a4032846a800f3b24034806500d6001ca5d8ec900d2019400d8bb514ba2ecc5d5814d11a9006e764806900ca05eca0282330782219440190f51d8d001e22b80df1d9201a4a3780db04c63f7413293c300ca0af416f801b0a12001c06c8ba7176a29745d990c30d4e5354a6786c1073e2eda06ccec90a120cec0a280d90396065e29d917e828b3b2426d8a39036a0512003c50928de0cec76493c301b609940348fdd0036037c86b8263000e0af416f806509da065c06c84db0986510c3068ba7176a29745d9889b29a9065ea37833b27523b24034807d21ae4f0c0e08a390905006e33880df1d9201a4032860d057a0b7ca37833b102642cc0cb85f908262e9c5da8a5d176250045d9801b26e2535206dc0651d9201a4a37833b24521e94198938900fa4f0c8a98dc906220c3c06d83db138106be52e938904ae2eac6728d5909b621144598c9480cb06bc03283491d9204cca3782391086136ca5e8aba80cb06bca37833b03c64ea40eb90e305ea3b240e5885300ca1efc4cb854517fd01960d7946f0676078c0e58ec903de019488884db028901969c4806521f507be0d7946f0676078c9d481d721c60bd40d2846702f652dc42e885106d61cc43788ec9029e16ac19f41e388c606bc6968abb069206ba0ebc349173d072e1a48af8835f118ca378ec9176a265c5d8845906762a0c5d581af09b643eca0041af88ce29740658235029e0cec2b99367115622c4035827921f22004a118d5901da2d8c59982d91659065e22c84570c4634b40a2c349028905ee1a48a6c82ef47d457c4163826616920aac13326750536113823315cd04f606480cb16d5036606c8b3a824338741538e54822702e415940dda88e168a024c04906c203748b6842d287201a417982af029a11aa024c42f083e044c024842d2632062ca1c84f51b4e2b1c92c8593272e04cc2c4847e8093369c02482fa822704f4216943900d2107c23580dd0226048497e8162824313d4090921300d210b4a1c846b089e037420f8113032e25549ad831d0e26163c853800f00d21aca090c0dd00d210b4a1c846b083e044c00984550cd219b460f411389ea10b400989ff00860f8c97e92f90242164c08940dd861e03720a6c41f1add037606e814d06be112a0a6c30d02a90376188841f00d210b4a1c846b09ea120421880dd02c605dc0a68e0b06be508a0bbc52306be45aa0a6c41f00d210b4a1c846b01ba05341b0835913360dec6b7414d81ba01a4216943908d6058c20f84f5022e065c8b594b1029a2b442f38454829b01a4a1c846b12aa0534404872708aa1f4c1fe859b05c9058e20f84f5032a0f8c97c88090b1e115404b83fc81bb01a4216943908d6037406f82171b8e353c0cb415d8b8218fa0aac5cf07c6067209ec19d25f2109a089cac7197503fe63c8a5c81eb34b427c8058819b19d4171898107d2293a033c01d05e1009e59581e30aa9007e06980cd1e32040c14180f5003e009c033914929d20b3c00c80ff0e1a111a07fc5e50b2a1bdc07f817722a5019e2f28c610b2a078419490fb06a20d4c1a7851703c61ac4224859f064e00742bc851514a1007e081828301ea1a6c2f792f1212e4db4081828301ea16540f08c61003e1c7c22481130af6088428a83b4803f09b403381cd212e040c14180f50b2a078419085130bb2004400f83d70c19040e09e8e7f1c6a129473b40d3819a))))) (q (q (q (ReplayFast.packedGroup 6 0xcec1df8965068a219403588910d26491457141398dca01843e789d50e5a00ac189819c81e3038c220846b00ea136c1dc80e90676339478e40e98a72240a072c3a10d361b9468891410d1a0cec38489030e8614ec2968af281b70b645b640a388c6028a06ccbdf17b6138c5eb40a384660ee403283bf10c2238c4278d2d01ea49cc5fb8bdb17ca0a3c4b2827d06a24b6c5c1407588b22f84065891d156e118c5fc80a300ea1d1c5f5407597c2247c0a884f529ea0a8c5c4833d00ea240c0358693221d028e11983b900ca2ffc1df88651166118c5fc84e925b9027681383bb046629b204dc235029a52f45d8406996522fb42998bf88063028c559806900622bdc1c981428063036415280e517fa028c55980310386049c112853f01362ecc1c18b9d02720a245b782db14d6253c41c807309b603a2034c0e517fa028c5598069013a00c406d8af7024e089429f808f01362ecc1c18b9d233a206440780f1063624a45f340f189c245d204dc0e517fa2bdc29f80d90f72007404d8a6a81b701a42a880f10246028c559809d07262ecc11780e517fa1ee41df886510c2203c1d48069047e4b7c26d84f1003a2f9c53581412436036c0fd40f181462acc04e8393176608bc0728bfd0f720efc430880f00d200c404781e925be136c278817102822f9a076c1f30c4d03665a280a315660e4406c8bb281cb03941cf8b4481cb0a9403483a108ca29ac41c854f072a2ecc0518ab315ee049c04e803100261b341c7892903a22e745f384db034a05041a392a6814701a404e94bd287203945fe84570a86028a072c0690b4e0272034c0e517ea03c40348a6b046a027401880e707262f9c0768af681e3051409d80f117ea2acc0a2839327ae2bda0a2c0f117ea2acc275944c81e303c4559814317ea03c409d8ab3028a2bdc093853b04620e644568817233a3bea0a2c3931566050e1a38bb281e303c41c980e481e32fd40348a6b046a02740188af701ca039c5f380ed872a0e0c5fe81451739039e12184f50dca03c2072c17b176502765fd80e715ee03945d9809d01da09245fa409d97f603945d987bf01ce2bdc0188ab3013a4e74093834b0ee6023c5f3813f25922e12076c0e500d203b400d82f081db039c57b80e5176608a45fd87bf0286048c076854f0a862ff45f786c1134503b60a180e715ee2fec01880ed17fa1b0429f831b205503b65fd80e715ee03945d982c510ca200c0348a6b0452115c5ee80cb01da0e7c41c414381ce2bdc0728bb317f600c44f18be70dae137c9f18ad317f903960738af7028e0e440a18ab300d229ac41c822717f60e541c18bfd01ca2e74360821e8287051c07381430275051e5fd80e715ee2fd4274839517fa1b044e28efa82770e545fe40e797f652f45fa84e901ce2ff41cd86aa81cf2fec07394bd17ea13a40348a6b0a7220948b9873517660e1c5ce40e797f62acc1a68ab3273a00c402c850309fe0e845fe8bfb01ce0e4c5d940e7847e1b045598031204e08bc9a5847110ba217c3c48b8521f2236c185815b271214cc12b8bef036a115c1108bdd1ab20b345b7403180622fd41e180e717f613a435540e781ce2bdc19d803117ea0f0c5d991b510ca22cc1af83a115660e645fe40e7867600c45fa83c304ba2eca06cc39d15ee0e7c1c58bfd08d22e72018d4bd00620f0c5d9833b15ee08a41dd8861101e0d7c1a98ab3170a049c09f8907028d00c65fd80b9062e04ec5d9940500620e841c787cb073e2bdc5f78b99168a14d419b8e81156601a4535403197f60cec09d8bb3204e217c46d8bfd00620e741c58af701b22e72018d4bd062e0c545fd8bfd0d8200c419d813b1766409c42f88db10ca207443088e3280a2bdc093853f0ec6162c4f38ab31b96136c26f845f048a29ac0c680e717cd04ee1ad839507220e4c559813b17f9051e00e8a6a82870e4409dcaf7168a0894232845714d62f740658839245a1aa2051caf717de069c0518ab30276229440f878481472bdc29b8733034e2f744fd8069117629ac5c28227019624d40518839014e02941c88bb30c6e0c7c1ec925f0d86051c0a187e5220504ee57b8bef253611b43998bdd14762f9c1128733034e1e1440b881d11ee279c5fd84f108ca433c6d98a6b170a04ec06583ad040107ee3dc86b50196115c5ee41e38d2a115c2fc41dd865a38aa0bfc8210aaa2b7207cc3c5150101f61d5846a80f303e41ff4009950a18ea003c23b0012001c1ce839308c601e40ff8133047201f415a834080fb118c0048393073a08ec03c8b5d166a1efc233806b08b2078a03cc1ff073a119c11d800900f219d41c9832f000e118c099823900fa0ad4518407d847600241ce8463208e49ca03cc23b00120e741c980792132002423181ff047204cc003938909f2210a03cc463001207fc1ce823b208e08d4003839300d61d9c9398ee30f7a3254408838d26ce22c45978801149603bc0648b1480eb08d494490f4802b181c686400980c2119c03e81ff071a0e7428f81330f9e004c34d8fab132a002497e831c801307fc099800703861a6c34a81ff02be177c4e4848d00123312003c39d0726004c34a805b11de0ba416681ff1d7a00540bf8a39103626b40da8043000e1f3c28f869b074248240ee84b304dd001e1c9839d002a08ec26d84631f2a0e4c1ce800705d100560ff82390726) (ReplayFast.packedGroup 6 0x274c1f785648103066403fc31705b2199c23182dd00c2116423380810daa53d41668091016602f403f811a8123020403786d508ce2c0465580910f3a1d0c86c946a81231f241908fa713dd020623380070425013e231801d01020cec048804f01b2147c03280a3072a0e0c06640a3809e020419d80910a3e0194121868d0fae053c11d819f06aa02bc7d38320809f0244040833b009e00744a784db014629745d880db154a0e840398bb70f6e4d9c07140a38726024433a801d014603945278ad7168626043438383164d03960518091003a020419d894f09b6039457a8a45048e1edc9b380fa81cb028c00e80e514d2042c1c18a5a81cb028c0e78ab1228e1fec1c182dd10a22e6c96c8b6c8147028c1ca8ab681470e0c040834d01ca2e840518b9e81cb02041a6809101ca2d240518b4681cb007404080910676253c26d839515f62fe453781a5014e024c615409185c6020419d809114ee1b9c027801d14ba2ec406d8aa514c61a6c1d1807305b245045db8b6309b61edc064924e8123020419d804f0cea007406c82e313ae29745d88ae702020194373916d028603a445584f5113e2eb42408091176e1a1c8ae8b91037e2eba048c69b18de198460740818102013c00e809114ba2ec40728aa500e60e845db87b708b22eac275936681cb02041a880d881230e4c040c0e50122149407282e30122039400e8119149e020456b411986ae01841b986e702310206072809106ae1b9c030801d010225dc1b9811985ba1a341a1408181ca02441ab801d129e136c04086e700c2387416e868d0d36029c0f3845925820a641b2409181ca0b8c048801d01ca04645588bf714d201cc57a822702761ffc40792ed17ca1bc404087d71686029c1a782dd0d1a0c8434a8e1d119e23ca08cc3c305c6090c16e814516850246072801d01222be408c83c305c6090c16e8ad7028b05140a34119803a291411a824702322a02048c0e505c6024208cc1752655024600e8119012228f44d08a6c812304649fa8119029a029c11580e5012201cc55a8c951162200493682dd15350246053822b0122055c55a414d803a293c9de8a8f168e25dc3de8160823308ac072801d07860b8c12182dd0d36046445588b121f220040a28147149e2c5c06480ef00d6116459e90df0f59051e12182e3029e0f0c11d837318ba0d520a2c14f0b8a0dbc4cc411987860b8c16e811904564e9208cc4db00de2c6c11d8a0281cb013c00e8bb115ce040406d80e5100222c40a189970231050e373835901d2136c9d240e581b60074027810115ce2ec452e845917564a040538b2d0286039437382a301d2095c26d853b0ada22ac87c814681cb11640a1804f15ce007452e8bb117564a040538b2d020203944cb8bb5029a06bc0a2414d809e2b9c08c88ab21f222bc4718bb5165a50045d686d723a6051e6ac814585b22d8a0a1c35101b50466861918681cb00740728a5c81b70074027810114ba2a9403980db01cb43d4071c4591755036e0278aa515ce2ec440088b125664cac5db8bb501471a6c656404f803a0ee402780a30676036c071807708c629a455880730bea04ea071c3510145036e051835101460cec027801d08c629a4558807308b22f6c0658ff907422fe2051c04f0772039437a87bf00ca028c06c8463003a29a44de8ab116be01cc48e886103fa0324407817316da136c16c894e81470ee407286f500ca1efc051804f003a046491480e304ae08cc9a4885d21f2118c57a845917b6032c6ac890901b504ee87a845917b504661dc80e50dea0194027801d00ee4d24432880308c629a45588af500e6451c2b880db81b62d0a072c04f003a038c051804f0466039406c846317ee2ac41d0834700e61a6c5fc8ff922821ee40fe84d481cb028c027811901ca028c02783b901d2136c34d846315622bd41a3870101264f7c2154119a47e0bd4072846315ea118c28f821d1736214c1cf8bf881d31f3ca9940e588c62fda071c46314d103660a780e281470ee437380650de2118c07a404f81b2013c0a780e30145036606c927309b6013c0748118809f036493984db009e15a409d835901ca21a209dc35102330364967927281471f1406c927309b6240c0278569003a03a409d86f102321164051413b89b603a429587c90ad248fc9e1841b06421d0c274897881d31a6c8c840d987720cec032869b0dce050a027c13b009e053c06c833b01c7001ca1140d9809e053c09d801d0f8a08dc2b483bf24e603c443284db11661a4c03580e30232259422c80d881c704ec027814f24e6136c349801d0f8a01d4481852f0a5603c4099856921f6038c46b933b08b22f62027c569077203a4032804e81d31b9c074833b0d36050e67d914081d300743e280e900e904ee00e87c500ea47d452281430276091c540834712ca03ea0a1c569077201940498902827700743e28075027606ec8bf413b81e20cec030801d0f8a01d48fa8013028a050c3738cfb027505168fc815482870cf4572413b8f9e1cb474e86030c021a2431c850681e301842b489030a5603c4594890280eb01d453740f182aa024a071c151003a110423587c509b60ee403280f101c62594035869302730b6410840f1803a13a453640e381c60ee41cf82e881c7038c220846b09b60ee403a80f102720194074413982a208cc48f83e50272)) (q (ReplayFast.packedGroup 6 0x3f320edce1d1cc6076c0f0c5c51ca9076e01b85648363473c0d8819f1c99072e1c8810e836f43d41418b548363020417c84a704bd06662e185e30bd61cb20c3c3e523a103466f093950f1e03420b0c171083e42ca097c12f09b60e7c1ca8fce825f0e7c1ca83a100261b343e381b102c2473c27d8cb7030e01fc0cc866705320c8459590cb0e860c540db84c716e227342b582cd1daa09f409741b7856e0ebc7b690730932421a0d8c39f072a02bc1af801300fe08ec36a85c51d3106661cf855a830f0e541cf80ae8123024436a4181831e012207dc0fb01d105f634a8a1e81af1e7c06b40978d2a025a0add2f9039504ae05e812a828702e43d6409b8466026a073c36101cd01566738054826b1e9415841338d2a20da083c6951751038e34a94a480a7014c8e740d78f3a0cca04bc199079d0256231859c80d30e74057401d803a152c2a9806906be04cc1a8838d012a53c49a28751161254bc1014095878652f41ce833b003a14ac6ec838d00d20d7c0f581db0026025c4cd8095013f15ac1418ed4812f52f400981332a5e34b44268ec080d30c5c1a88239003a076c0bd8dbd032a152c2be8239003a076c2b3817d032a07ac09980971bee01a4a7f409788b20fea034c01d03b60d7c0f58239026637dc06b859b08b2495200ec69b297a0e741d0801d00d203dc046c1ff0d25007609983c3067608e400981ed03660d4418b808d1bb20be434d819700d2007456e804303c10236099833b078608e40f681b306be265c0aa8ba5077a21744288865100601d418b8013011a2fdc5a18b9b17da48c434d828700d2038c760408d82aa49cc297823709b6050c365845900d643d45ec401d82660cec1e18239071a01a446381550d9607b40db805b0362004c6ec82f9003a16441f1864480d30f0c1c683510676136c48c808d02aa01a400987a905f2065c56e408d878624640c08309071a0d7c04680bd1362025c03482e9059a2b7204bc30509f1004e0098097061a093202ecaf5014e04ea009c013061a096c0494013812e027c152830d05e21a5405c80130616025c04f82a500ba02e40838451045d041e34a8171013e0a94009810707e6078a083c0970a06061c34a8171025a04d4112801302a2027c152830d05e22ea415584370172027c0898373085e10cc17381070df60dfa083c25b061a1a54127409f8576025c18680130172027c27a82f105162e5204fc25b15ae027c115822702b5027e186825b035a1a545a2862f16862d1c5a486c1013d035608380d484b70aec34a8393015d078e34a81e303ed008e12d88d880270c3434a80230025042e09a804a8027042c23e82f3061a02e402e831303e6172c36884a30026190c037431380ba0bcc186810b0d2a02e418984f907260aec2aa8821193219ca189c2f3061a042c1c985550be10c36327830c82030214080430d8d2a0e54057410b8d2a0aec057839505761a54a528ba9086602e402e947100de0bc427c8ac708464e5a080d49502160402185c66f015d03ee23780fa849b0aec204419b81722b3c02e8ce2812f0aec05c806f00bb0aec34a805d05da02e40b88423146a0bcc9ed83c70792025c6758955061616cc0cd405d8d2a05c4186876d0eee190432581e30ce20174126430d85761a540fb430b85760bb405c810e860f0c1c0d742fba7025362179c2bb045d0bc634a83f0849309245a341e38ce2037c0f142ef8fa61c12172c19300910b7e27b860b03390b6e34a86751d2e159472e42d7956e0b4e039814c821708cc08542c5809e0d8a10cc03901c9007600e821880eb007403a409d803a02720f1c01d03c501f600e807c81ff007407f41f1803a07c2160c01d0889093e00e824e83cf00740f34013802612e210ac01304290ad600e84c88567007462142ab80261992095c013025502b600e80ac8417004c10542a9803a45ba080c01d02010a9e00e855c853f00741b441df803a077a14ec01d072d0a660098500851f00741914107803a041a06ac01d01a9043600e810c851700744f84077803a01da123c01d048d0a2600e8dc884df00746444047803a011a12ec01309b10936009891481c300740704249803a249a118c013135508be00e8a12844b004c43d421f803a2962109c01d1955080600e8b3283ff004c63a41fb80263bca0e8c01d1601073e00e90d6836f004c0db41bb803a15da0dcc01d146506be0098930810b0074042419f803a25da0ccc0130c71063600981b882f700743f34175803a4c8a014c013005105ce00e82ee82e300742354161803a09320adc01d14a5055e00e8a5c829b00745374147803a28f20a2c01d149d050e00e8a66827700745344137803a29b208cc01d1485042e00e8a4681f7007452f40ed803a2992074c01d14c1039615486dd1821038e76a86f90101036e13f91a881b31eb40f9948b026e39ca066c0ed1251023603f808c816b369c01640af803a0bca051c3cd22f646f2048c7cf00de450489c82d907f1020633b893680ff10d4233807f00c210c415c80f701021b54037804f01220b740328b8d074203f2048c1990169020634a807f106e1a6c18a87c908ce10c415c80f708c6018422c88ff1a3245dc49683a119560244a7a86e303c101fe233807f21ae0204690407f8ed6119c051808100fe1f2436a82c105722c02051c07f1e01024634a867528ca) (q (ReplayFast.packedGroup 6 0x16416e802f0f9e018421480910486147c4dc831b22d50246017802900b20b74030839508c61a540488e99009e1eaa048c06f09b6067c0f340618f5a00be0308059072a118c8e781cf000e1a6c11d82dd05c6147c22c80e125de1a34063802f031628e40d68a1b0aae035c446402f805e1cac17183950d2a0e0c0d780b10536105c3f1406180c21a6c10740618daa470402cc0f108b21a6c03080070122033c23183a100b200a4a4c94f501a903c604880610d36001c06780290b8a0ab435240d58dea00a434a86751daa3a6450c8317062a1754040847b07da1d6412f842d05f1033e34a94650b8a033a048c46300c20e8402c804f073a11645968b1f16860cf40788090819f00a434a809e812305145968b3d033e4332030c0cf00c2118c097809109b61a6c3e7804f00b23b3407b82d91f9e024c06a40f788523e6435d8731255a024c5d8826707a9033e030868d06be0a3c1a9870f0676118c0978459012253d426d81010f9e22f4108843b05b20e2c13489b90bd203fc006801703462834039813d0462100c0fa409180c21a6c23180290d2a19d404887ad28ca0cec097821105b2075c18a89d308f61592048c09100c21a6c34687cf08c6473c6de8919031613d41518bc521961b8406780b1037e09c2067c18b20c902c62aa854081230184346869b08b21f3c23180290d2a1b3438d888d0e0e1eb410780cf039e00bc4be888d0e9606ba030c0610d36046c18b809080c31a6c3e787250dc203dc395951921fa0434346869504160cec23180290d2a045400f842122aa18b40588060823703dc34d91cf02361cac19d8189003d046e34d868d023610846de91cf0f9e118c6ff91a5227231f45e28529040a21b208dc10d0d361a343e7811b027237fc89c41398f5e1c242b18a1a82371a6c089cdff0e55043634a869b0a5604343668eb4821b118c04940f78d361f3c2318695083e10b407b810d022643f439295190f021b8408d93971041046e19d8add02722252089c31701ed04366ff80f78d360244063c0c7239d00fe003803e818f1a6c6b2804302b60a8c721858724c21b840c5904080eb2ffc5db87bf00e902f6a3288e913a502ce0ea80868157031c0774061855e3762014c4b70051001e8e7801d000d01665db8bf90f8a01d2014c059078600a202cc06100b20b14014407f9bb6378a02cc029003a0f0c19d807f05720842014c06108c601641c982b90daa0ba41668059086a02cc05e803f021a00a408d4059857201fc0558059042102ae032805988c60b7415c81d100de03f436a826906aa140a029c375133500fe00e803f03fe058a01fc01d284500f60f48a3f0376124a01dc19b054a08ba01bc2a505e100560198421084a107c8e781cf002a0a940b48373228a07dc05785c505960b2495a86db070e0e241e48243064205ec17b8221099e49240ef8540802b1fb404340098066118c34a8009010e0f7421f852b002a013c97782dd05b2376200ac033239e021c01e80ab002a023c020936b0306016404383dd0d2a520c01983df091221bc02988c5006e406a00ac6950156021c00a886f118a177c01bc3dd0d2a520c33a9103006d00260558087006600fc07b8007239e109421a872f0ca2044c0c5808f00761a5433a85df05520022089c0590936286a07bc033239e044c019803f197a03dc05f812b0b0e1cbc0b881b3053903de07b8032822700cca5e80f7839e3482055c033239e02ac23180f70c1502ae0198649006636f48e7808707ba228c46b80570d3605c430687e9086a1abc48f87990f3e454c1618eac810f00cc0438649057202aa07bc435141102ae07b8648810f00b401980871db61cbc6624087805a021c0ed8fb8810f00b404380330226402469890e5105620bc85c88c5054d021e016803303c2044c804817305723b6c0f1808f055e3ee40e39005038a00d42108fff198a095c8728087105620cc85c90bb0fee42dc20580ab0cbe144447d41e3805a00cc0208d5f198905ce016817305723b6a0b9c02d00660abc01a8113201207847dc8ca32615044e0f09007086e044c7dc82bb1db6096c56b8afd105642ec85c80130d2a10cc21190051ffe071c67b861b18d2023c15e900102e6315469d41e183c210dc27241e19542076e2e28cc4816b0bb40cd4055863a0bfc820402d806600b49b5803325f210b402c8d65016a11e424e8a1a806f3e3c13b9012806700dc7318033085e39c2019c1e300aa04840f08e1d1caa00cc15e88e8806739540f180371cc600cc6d3808e806700dc7318033083e399a019c1e300aa39bc31781db0d7603649b68e650baa095c0f08e1d15fa0a4430b803515fa23a450388292416159441980c90e7219e43fb896b006646cc41f41e39ce6078470e80350c5e076c01b8e63085a107c8b08c3b1ccd078601b84311cc5076e01b8e63086237e2090c5c50f5900ce0e38033158900de01b8e710866048473984a71cd9048601b8e71086e01543f687ad054a054c090403787ba076c0f08e6d006e129c06c41db83b6079415c80fd00dd078621a84211cce0f7431781e11ce6128402c8e1d006e177436a844100f907861ee86bb086a00dc06c41db87ba023c73181db006e12b406c41db9cc6023c21a84a91cd900de70e81db04ae398c01b85bb07be21ac43990b90ff2078415690b71a26246c064896b044e) (ReplayFast.packedGroup 6 0x2e840498afb034a0534116815f014e072440c880f05ae05ba049c393011b3414041c14d0062020c5db895910ca200c116815f05ae43d45f0806908ae2fe2041c3c305a60bf4019406980d20b5c0418069156e00c40a68235011a4e5417d88af03fa203c0b7812701a902360348da0810701a46878069176e368493940698ad201a426d8ded0ad2020c0498afb029a00c405b83911691020e1c9806909b637aa034c0c7029a00c42b4808300d60234587891701422dcc03480af22fe2eda057c23901ce1f4c1b0819900be086a034c14d010601ac018808d122e2dcc587806917122bec05380b1169102362b48093011a14ac095821a811b020c6ff80c68107020c057808d221d02be041852b0ad21b2c0494083818e020c19d83611fd5020e0a68235006244644588801115a205c0348b890f82020c0ce8afb0246295c5a480af070a364c5d04069818e15a40a7835900d2033c0608bb6819f0d6437382ef1409031e5ff84e9029a00c45ff8c95116e219c3e0823524ce405c5b98bb705aa2d2406780c701ab0e4c57d40cf8726443a063c14d016e00c2058c2d5015f263c5db406984722572001c00300d1027e00182e48133000c0c0409780060b7a048c00302c100c6001803080fb000c03e407580060372024c0030091019e00181f080cb000c41e406380060ad2030c003057d017e001829e80bb000c0ef405980064352029c0032809013e0018288809b000c4a9403f80062e9a01ec0030fd100d60018c72805f000c4db402980062f2a013c00302e100960018b66803b000c5de401980062f5200bc00300cd005600181f68013000c05740078566000e34d804f000600bc2318015002e01ac003823b0032002484c8395070609b200cc04f05c60064017946e8033000c00b823b00d60054004c0030842002200bc01705ba0b64001806f09b6013c017846300521a543d687ab1d3242640824017802a013c001802f08c6007417187ad20da425c13582690b1e16642cd85ed0296003400b801900c6017ca10802728de03d4208825d0a2a00f200ec003005e118c014869500de0ba428184f904860e0c0a889991d32118c13d82e8802b013c0018025003a00d401781ef0029007601784630006009400e806f09f2005402781ef0099007600e8014804b0054027802f14fa000c11d8007002a013c017846321320e5416e81ad25de286a00ac003002a014c001802f08c604a401f802515ae01bc01980f5009e00a43d68d8b09a241b484b81ad038e1f241ca808f13120ba418d812d13f228fc32e8132804b014c027800300521a54012803523ae1eb2012c00300521a5421f80250da9014e0018463005e03d402782d9002a00d4026c68d0d3a116400180290d2a10fc36a875504d609a40ac8f990b1e166400680170262097201ad33f0f59007601782e300c9000e017804f07860d8c00e805d00060a941748035039e36f46b2818f1a9e010c02b826f02f60c5c03a829700b2070201ac003054a00bc02783c306c6007418b803500b20e94203804d00a5016634a825080a7013c01a8315005e0f0c1b1913300ba1d3c9bf40358786000c152802f009e0d8c00e805d08c600d41c7869b085a014c3d5817e80a700bc02783c306c6007423180290d2a208417c404d97c6014a01ac69b009e000c15280290d2a00d4a328197013d00d615280290d2a1c5415682830d4a065c76a4003805e013c1e18463012e0c5418b805d00520abc02c8003009a107c030803500723aa2030c69500c2198c83184ab1ea9018633a85651fa63f5c2558f26809b10b402e4003880200bc02783c306c601640c7801d0716017402182c10a0a353c02692f9032a3594157831506120c5c0148695085a000c331809900c216dc058809109563c22048c05d085a00bc02783c306c60074231869501220f447fe40b18d2a09dc7904099805216a429884fc800719d42de9103118642eca7e800301610166157839f062a0c5c017804f07860d8c00e805d005219d4846842d083e1a6c03085b70132031c0679103118642ec508850500b1033e014908d0cea159469b40c7805219d405885651d9d02c633a861513850266017804f07860d8c18b83150052423402e842d083e018400e84630d2a0264058809103b902c602e842d062a00a4846828305b5026618a8695013102460e3849f1d99018634a80612112420c2558f7080c319d42b289c30c2a3f5202ec3c3005e013c1b1801d00c20cec23180290d2a0ba4333805d09b624640c9810b08b20844584869d1dc60c5c1c781b91d9a24b405386a5059a156407981cd1336166459581fb087d0176231802f132e013c1b1801d00c20cec22c869b0122017404bd0471dc502465ef8137176a0924120405d805e013c1b1801d0676118c04b805d0122080204bc33b08c6025c5d8813b092e2f6a04bc463005e265c19d80290d2a02440ab8bab21864d9c1418bf2812313a49394075852e0e92030c04f005e0b8c1b1801d00c20e7c02cc463067600bc4cb84590202013c03a882102ee0b6402c89030cf611da02ccb8317b62fb402c8b6c80c300bc34a83170d3a1a6c2e8868d05b2013c1b18309062a0abc027833b005e118c00f80d309f2064c82585e1186e1bb404b40598e661b6412c401580d6021c1ee80290d2a005421f402f80b20f0c34d805905c6)))) (q (q (ReplayFast.packedGroup 6 0x31c04580010bce0ec42e491a3215200445e285230091000602a802b000200ec01e808b083e15e43e8800d0e4a43f43708cbb03a5003602a802b00761f44930800d062e30343d6408b807600ac01e8457040e1f84a7a80590d6e1eb201ec03b00aa10b4511403b800200ac02a803102ae026c01d8a2308ae150c5d58187019d00ee71a8245047e46c4552400180aa000401e803b1446022c2a191668117000401580550076288c21681f3066900ee0009319007501262da80091a46005a01dc031005600042bc82231cf207cc73f80c708ae055c0108bab0f6a1d6440240018002091402a803b00563c7418a803280771f4401d40018fa20154000803ba2b60c643854001806200ac02a8a23085a39ec0ab809b018e008462681230fa22df401d8aa51e3a04fc019816d0172202c73e8319000239fa01dc0c700421ed40ab809b085a52f457384570a862eac5d7803b0cb2474473f807d07ca022c5d6402b80aa473c12280d50fa2012445d802b01ba0c5489c8563198900ae8e79439086a00aa06ed1cf11761f441228dff009244e46628495136503568e7824500aa111c01f80d51a9e1f346b280570ace09141f192fd1242164ca018bc112e241fc835818909323d9206ac03f088e473c1228055208a035405c8189209e500c06e8009002e0af406f8eed11d20abc7a240dfa39e235c02340dd9086431206ac055007e111c82291cf198a0fd44f1940280ab03548e782ed031624640c884f709e6111c01f8055209e33143978eed002e0b1c15e80d791d23f2a02ac447297a36f40e783e325fa353c6b2859300ae159c2468479178201540e084990956150c83840d581aa031c010853f297a2b9a06ac0d50be600fc27b84f1154a2eb406b8e79086210bc00b8e271d2e2b7415e85c511d2397206bc0c70042150c2a88baf0b5e2b9a06ac5751cf23a5458483b1125600ca066c659215502be00b82b9055e0af42e940938cb235043a090aa808f13cc122815109ae45449e286e90a8635ea01dc6bb06be1caa007c00f018e024a007c00f0dea111c01d8037193e029c00786f5088e00c401d83c30bfa40b2007c047015e029c00780c7012600ec01b84470bbd011e0668047054a00241ca82a5001200ec01b809301aa073c1ae8b4b0c92177a06ac2a50126002401d803707863942040c67d004d011e040804717ee029c22383c3026e00c401b82a507360924a428b0e81032fdc09b803123fe0082023cbf70a5a14ec5f88af90e864424013403b80260a9406a80a7054a031c071919b006e02d40a14037854a00240708037018e00eca5e800f054a039c3478047016a008426886c10491012e131831d026a1a7c32683210b9a187c025818c8077035c06f4037808e035c01b808101ba07cc3d8403780760a9401b819b001100de06380368077031c15280e701ae011c7e2803b08120a0475940e7808e0a9419d80b9002a0b1c06e40e181ae004c06fc04701ba0a0413f8ed50c9215aa06bc2a502a5011e1528015014e10c402383c9078e035c16782cd076610d41e186a103e6011206bc72f054a035a023c2a500120054206807907060b3c166803507920f1c18e81350642045c4ca832b0d3e07644ba80df008e134c28e89ce81bf34940ba40cd854a033206ec2a50922002203cc179072603f403c806e81af00d403740d5801e0022066c393001102ce39a836c815b02fc0aa40ab80da02aa04bc6130e661cdc416409588de12ea007c3c3012a033400781cb0786092c3ec942b0e1606746b68097092a01ac3969139136613346e080b2801f033400783c303d2150c1c8806f015a073c6de84d2819b003c1e180cd09ee340a04ac42d001d01f61d686df117d003e69d943907861f6406680c7239e0e441c98383001e01f416891fd27e602545638809170e1eb204ac409263200f428d9155054206c203ec00f072234ec1e180cd018e01f41298adb139d01f600783c3070602541c8943904961f6439386e1138e0e4c8e793a1050a12d410982c903a6273c0cf842f1991003e1e1809507260e4469d9439239e092c3ec80cd018e0bc4383831b03e61b24367823d111a01f42189261083e003c2bf8e99033e2b5c340908d09a219cc0e3853f187638da03ec1f306360bc402289230d2252b428c80df042601f2067c4390206022ca5640cb809e001a063c39f072a0022060c39f001102de15390b707220232022c48f05020112058c3c3001102be1e180a7854a0022049c0210c6a00c2041c2950cd500860348bf901062adc0108bb70126029c45d833d1711029e0108bb701260d245ff409380422edc0a6803100d22fe40498b5508ae2f82049c5f3012600845db806917f2020c55b94bd15f6053401880af17fe22ec313845717122fac5f0814904c1024e0418ab7014e2ffc0498b73016200c419d814d00d22fe40108bb706a22e240048959241a136c5aa8be110c2213c122831506f2431412b92db17d502c60538bff015f17f401840a781060d7c55b40938042023615e8016804301a45fc8083156e52f457d814d07220e0c5a48ba1014e069422b8be1011a032c5ff8021126902360a6806917f252f457d822700622f8406592431e8d020e04183830119020e041815f1a1e020c19d815f0722043c1a68bff00d22fe4041833b019a2fac0a083911692024c57d84db024e) (ReplayFast.packedGroup 6 0x413c06b8eec8027473c1ad80b5096e004c32485df074e2722009c00d096e1924662400da39e12dc03583dd001647a4021801304860d6c1c883930706021c14082731aca177c4e4801521ca0af441588e9217600348a28fa3142214141604013808647a400583dd239e057c25b806b21c2359402b801700120abc02782bd0036194c04383250132000404e886311a600c4029831706120e741c5839f0f7648e40ae802300260082011c001014e185c47482e11e06187445a81091056201c85c828d0956514a00dc33b193a327c474800c80330eec9af80668023006c00b400d93960a041398f808017002c05892f900160034037400b83e6111c005800d2632172497c802300321c7c06395212152016403a874d071616d401285c921521c7c00683b1002221a46a58217019500462e490a70022016400683b11446115c10282070412107c59c804f00ca148a012d2f926320034a9085132a6a150c434401980320e7c010401980164c6400692f9033a008c01280190ea6007618e82f50039009698c831d05ea003497c819d0046002c0198431073e0e741c580f902ce30e415782bb1c8238c404688e88047002c152800d26324be42f980231d2638ec01c84311c4a00a418e82af05760bd472d80251d2100a605c80ae80474be41d8800d0016111c175833b004600c4000815f0f8601640038353043e04fc3b9809102be2524093824680474be41d8800d00160bac000833b006217cc2c68147137e2d541f38ab0803b0e741c580f8803305ac0b2400b801a17240f9800a801b2c241d892f901b2003415292f9263210c484683b11612103c18e838b13b60abc17a85f30032007401184ab093200942168fd8804b170412a88330fee20ac85c82190aca23a4657930b0eae4b9442a88d321b5008e06d808e803b006400692f9263210c484683b11612103c18e838b13b61704157801d1d4603943ac842d1d5d007621884991d7e3b7413c8e2280332c2497c800d05760ec4728401380622ed457c80b3173d003622380c704a5002e1e184470a360852002c0bb153d000e15280031d623c1c5128ef6800716e41528003189e102c3ac8889002e0abc41d82bd19ee3f92001d06109563d4a000c02b02ae000c00080c1000a00c429684dd236e22ac44f800d001600845738bad0c424a6a006c02b02ae000c0008005006214b48db88ab113e1374a34838d001a4f045c8400d88da34ac5d64005806200140058baf004a0022002c02b018201a401581570002029c00288ad102e14e411a8b2d15ce0e2c5c88735233a129489b400b800251a401540058a7246da000c001073e029c5964001802600ac0178001000a04040058ae90ade22c440088ab113e222c00180a7005200644f48aed003a2f340118aab001a2f1c695891f08da047c1f293c122da35045cb909700c62efa006c8b1100202ac46988ab113e28ec2858095087a1cdc30c85fb0bee00341f5402980162ebc0028ae7002600ac0178001000a04040058ae90ade22c440088ad102e22ac44f888b0006029c908929b080211b401f8d2b0052499c8ae847316622d9401d8bb9007a2e4c4e28499233900f610e803c807f00ac0178001000a04040058ae90ade004c458880100462a9201ec2931b2100ee94093671a02350420280a500a1008e0398185250d004e015802f00020014080800b15d215bc45688171156227c00180ed01d2046494d81a708da03ec6958785028d001600081c3001600ac0178003014e055c01889d701362cb40348ba5175e1ccc05f8027002618c4002815700625364455889f0136008c58781f900e64714552846d071a34ac5c88c2f1759001622094d911622004055803b0a1e36ec44487f9000a4bfa01dc1f9035606a417d80710fe9004e0ab802b013617fa005c02b014e004c0ab8073165a2a9400580258a9602b2005c235005e00c42b99267115a205c455885100d2275c036807115ce002c1c58b90801714f44d3919d10b24b940058846803b00bc00c80ed16d23864a6c4013803a2b9c00080270002055c015802f046a15cc458880101d602842a58155239e005c00481b501de07f406188af113a004c33892230f4211b41f284bd175a130c057401d82ae00840008085005600bc2b988b1100203bc06480eb014e00740188b2d0bf617dc4eb81c307162e4478988590076271200ec02b0a7a000c0178001010a15cc458880101de03240559367014e0074013853d010a15cc458880101de031406481fd018603ac4578897113a1e841f28031165a515482a878f0caa195c2608bad004a00c431989d70a7a18945528d2b071611b45c884af10b200ee35f9168804b00c431989d7014a46f4051886b024a1f7435f8475096100763298b21003a19c4012402b80022ec2006c46f0a5a46dc45888010156234c455889f0f8243d494085c725a601c40448097147614340d487f480072ed400080030202055c01f8bb1218600c40688dfd00362d8a000c00d000201ac018802b11762df4a1c80c700421ed4a5e8ae708ae150c5d58baf0cb201f45d6835f222100ae0638021176a1b0401f80310f6a055c00684571756024c7a383e511a2011c4718bad28061b5c37e400d8002055c0398aa48003003405387ed00010036018845702ae026c5da88d51755000601d803d083e15e410482050fa2)) (q (ReplayFast.packedGroup 5 0x107c21680271fc643ec0168be90a7e3b42016c031009a2be4273920c804f10b4006922b22661b1c12292490f2a4dfc2214025855e001c152800d073a0c5418b839f211a057412a882b2172009415e801b8fda006a012c31709b6001c012811d004e0d4c10690970101009e1e180010676006443188d310ca200c030803124e6257c5fb8af9026e115c114920f17bd00960068315211a0c5c0ae8255105e231441987f70786000419d801910ca200c26d8007005a00bc04f835300ee10b420f8091004a42cc013820d0f86100c9ae8147036e2ab2017c00d000200644328803057a00c420f90b30e0617f4026813717be08a487a402d8786000419d801910c2213c18b802d013e0d4c03b828304ea00c410f92db083e024445090b3041a2f5a016c0010032218c46984db0062008420f90b30506257c0668bde804f4d1c8818e58804b38ac340930b1cc1008e00a82bd001600343d684d102a60092008c02300160034184842f0022005415e8431004e17142688025804a00a6006828104fe397c4748e9a8023008c217800b06120ae41578391002e0af40088025805a007600684d1050640b44748fc080230e2c011830906220e440148135003a425c008800b0e4e1f440488016803b008c2178391002e0c2418882af00520b3c15c830f06020c0c0088265001604440058ac7001a00748b58024803b0e4400082a5068e0072014c0230016009e00687ac804b02440138d79082a27941f0837c8037003401282830035008e1878311004600d4014802b801e1fb2014c023057200241c183c9078e005400680290b8a0b341678135022e30d4190832b0d3e25d40ba8d2509a628340de4029801a2a5c8858a9480470c24011802904fe01ea014c00d0205009670f8e7d216e395a00eca8f07220e7c00e4023801a008c06382bb02fa041c071801500121eb40908c61059e0e0c1e383c9009630d2011c00f034232344158833105e42e443888c50026068400683ef07bd004e009827f22163b6c80485c5016e3ee2009c00d0066387c73e8273016e39242e28e56800b0014006c4b70c9201ac011800d010e004c05387ec801b36f40098009002e008c00691cf050209cc0088025005213d434889830026005c0148011239e13d427b8dbd039e0024166839d242628e41c5805d038100a68e780230026005c0048011004a36f40068d69022642b4364804f00b630340548797062248fc84b891f00ba017c2428044804b01040c589f907ea32f40898083060d008e8e781890676003418b80d28027008c00980370fd9008e1c88015057a004c2e291cf06b602d400684b700d6021c14086490037) (q (ReplayFast.packedGroup 3 0x2e058800185720004152800d055e0e4400b82bd0006002c0f98b25000f068412a882b106620bc85c8871118a0f7c0094003801a1344014801d0065000619d80010016339c5848315003d00061578007057a0a940068315062e42340ae8255105642e400d8317062a0abc0128007057a003400083530006425c05e86a4800743f404887d1041a1c94370841f085a32ec2774001855e009418a800d073e0e7400383c306760044013811d083e10b400084570d8e01fc7f14001800200c43e180210032218c4698177020217f47a3867f00060f4a013c39f055e009418a831700420f0c000833b073a006400382bd0122) (ReplayFast.packedGroup 2 0x1018e000c28d8f328007000405c842f00560012000c001001a002c0378009002a00441e483c70026000c03c831d0d7607cc06c82cf059a0ecc21a80448007004c000800d0016005415e8b25001e000c0f980068007003409080028027000400584310045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33504 : (runProg 6 (evenMask 217) (s33504,get4 s33504 0) p33504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h42 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7646,(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R (R Z4584 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨Z2678,Z6698,Z2678,Z2678⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3663,Z7848,(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 (R u18 Z985 18) 20),(R (R Z4911 u36 36) u100 100),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z2133 u106 106),Z6055,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6851,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z397 104),Z3885,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1264 90),Z5178,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2293 u100 100),Z6272,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3094,Z7028,Z3094,Z3094⟩⟩,⟨⟨Z601,(R (R Z4275 u36 36) u100 100),Z601,Z601⟩,⟨Z1499,(R (R Z5611 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2503,Z6554,Z2503,Z2503⟩,⟨Z3224,Z7304,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7679,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4686,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5868,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2733 113),Z6723,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z1074,Z4987,Z1074,Z1074⟩,⟨(R u42 Z2150 42),Z6091,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2920 49),Z6885,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,⟨Z1343,Z5346,Z1343,Z1343⟩,⟨Z2342,Z6316,Z2342,Z2342⟩,⟨Z3116,Z7066,Z3116,Z3116⟩⟩,⟨⟨Z617,Z4348,Z617,Z617⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5671 u36 36) u100 100),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2534 113),Z6588,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3255 127),Z7361,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,Z7758,(R u65 Z63 65)⟩,⟨(R u79 Z789 79),Z4747,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨(R u102 Z2787 102),Z6746,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z294,Z3794,Z294,Z294⟩,⟨Z1142,Z5045,Z1142,Z1142⟩,⟨Z2214,Z6132,Z2214,Z2214⟩,⟨(R u42 Z2977 42),Z6927,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4098,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R (R Z5377 u36 36) u100 100),Z1401,Z1401⟩,⟨(R Z2372 u38 38),Z6444,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3152 127),Z7117,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4460,Z669,Z669⟩,⟨(R (R Z1630 u24 24) u30 30),Z5738,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6624,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3272 63),Z7431,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7812,(R u65 Z127 65)⟩,⟨Z937,Z4854,Z937,Z937⟩,⟨(R u104 Z2066 104),Z6016,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2834 127),Z6791,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,⟨(R u88 Z1222 88),Z5091,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u42 Z2246 42),Z6164,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3045 127),Z6978,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z569,Z4158,Z569,Z569⟩,⟨Z1439,Z5443,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6482,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3201 u30 30),Z7162,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z711 94),Z4542,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u102 Z1757 102),(R (R Z5767 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2622 113),Z6676,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,Z7481,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7650,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z5834,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6703,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z7852,(R u1 Z201 1)⟩,⟨Z1025,Z4920,Z1025,Z1025⟩,⟨(R u42 Z2138 42),Z6064,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u104 Z2891 104),Z6870,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3978,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5186,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2303,Z6279,Z2303,Z2303⟩,⟨Z3101,Z7032,Z3101,Z3101⟩⟩,⟨⟨Z605,Z4290,Z605,Z605⟩,⟨(R u94 Z1530 94),(R (R Z5616 u36 36) u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2518 49),Z6559,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z7331,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7683,(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1956 102),Z5872,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),Z6728,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨(R u18 Z1083 18),Z5008,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u42 Z2154 42),Z6100,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2940 113),Z6893,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4044,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1376,Z5359,Z1376,Z1376⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨Z3120,Z7077,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z631 15),Z4422,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5704,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),Z7389,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,Z7762,(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z4765,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2002 u40 40),Z5983,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2795 102),Z6769,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),Z5051,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2224,Z6140,Z2224,Z2224⟩,⟨(R u90 Z2995 90),Z6934,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4114,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1412 20),(R (R Z5381 u36 36) u100 100),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u102 Z2382 102),Z6455,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4476 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5743,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2570 113),Z6656,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),Z7448,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7833,Z139⟩,⟨(R Z964 u84 84),(R (R Z4864 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2076 104),Z6022,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z6823,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3866,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5143,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u42 Z2254 42),Z6236,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3056 127),Z6995,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z583,Z4174,Z583,Z583⟩,⟨Z1465,Z5463,Z1465,Z1465⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,⟨Z3209,Z7166,Z3209,Z3209⟩⟩,⟨⟨(R u94 Z716 94),Z4551,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1787 u36 36),(R (R Z5777 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),Z6684,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7485,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,Z7663,(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4638,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),Z5856,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z6708,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1048 u17 17),Z4944,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u42 Z2142 42),Z6079,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u88 Z2898 88),Z6876,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5314,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2326,Z6288,Z2326,Z2326⟩,⟨Z3108,Z7036,Z3108,Z3108⟩⟩,⟨⟨Z609,Z4302,Z609,Z609⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R Z5653 u36 36) u100 100),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2526 113),Z6564,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z7338,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z7687,(R u1 Z39 1)⟩,⟨(R u15 Z765 15),Z4718,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5954,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2755,Z6733,Z2755,Z2755⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨(R u88 Z1105 88),(R (R Z5017 u36 36) u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u42 Z2159 42),Z6112,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u113 Z2953 113),Z6898,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,⟨Z1388,Z5367,Z1388,Z1388⟩,⟨Z2352,Z6410,Z2352,Z2352⟩,⟨Z3124,Z7097,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4432 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5713 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6607,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z7393,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7767,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4793,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2013 104),Z5991,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2801,Z6777,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,Z5056,Z1167,Z1167⟩,⟨Z2236,Z6151,Z2236,Z2236⟩,⟨(R Z3012 u106 106),Z6941,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4128,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1423 90),Z5404,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u102 Z2389 102),Z6464,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3175,Z7147,Z3175,Z3175⟩⟩,⟨⟨(R Z696 u30 30),Z4504,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5748,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),Z6662,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3296 127),Z7463,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3639,Z7837,(R u20 Z153 20)⟩,⟨Z969,Z4877,Z969,Z969⟩,⟨(R u42 Z2089 42),Z6027,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2852 127),Z6827,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3875,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5151 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2274,Z6248,Z2274,Z2274⟩,⟨(R u127 Z3063 127),Z7000,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z588,Z4188,Z588,Z588⟩,⟨(R u94 Z1479 94),(R (R Z5471 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2478 u40 40),Z6539,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3214,Z7170,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4572 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R (R Z5781 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2645,Z6688,Z2645,Z2645⟩,⟨Z3359,Z7568,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z7674,(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),Z5863,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2717 49),Z6715,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1065,Z4955,Z1065,Z1065⟩,⟨(R u42 Z2146 42),Z6084,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u88 Z2903 88),Z6880,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4012 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1330 90),Z5321,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2338,Z6304,Z2338,Z2338⟩,⟨Z3112,Z7058,Z3112,Z3112⟩⟩,⟨⟨Z613,Z4320,Z613,Z613⟩,⟨(R u94 Z1541 94),(R (R Z5667 u36 36) u100 100),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2530 113),Z6571,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z7342,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3524,Z7754,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z785 79),Z4733,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1968 102),Z5960,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2775,Z6742,Z2775,Z2775⟩⟩,⟨⟨(R u102 Z288 102),Z3765,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z5032,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨Z2204,Z6123,Z2204,Z2204⟩,⟨Z2961,Z6919,Z2961,Z2961⟩⟩,⟨⟨(R Z507 u106 106),Z4080,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1393,Z5371,Z1393,Z1393⟩,⟨(R u42 Z2360 42),Z6430,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3137 63),Z7113,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4450,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z7424,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7793,(R u65 Z116 65)⟩,⟨(R u20 Z922 20),(R (R Z4828 u36 36) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6006,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2814 63),Z6785,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1212 88),Z5083,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6968,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4144,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,Z5411,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6476,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z7158,Z3194,Z3194⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4516 u36 36) u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5763 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z6668,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3300 127),Z7475,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3645,Z7842,(R Z188 u84 84)⟩,⟨(R u20 Z978 20),Z4894,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2121,Z6032,Z2121,Z2121⟩,⟨Z2870,Z6844,Z2870,Z2870⟩⟩,⟨⟨(R u88 Z391 88),Z3879,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1248,(R (R Z5155 u36 36) u100 100),Z1248,Z1248⟩,⟨(R (R Z2289 u100 100) u106 106),Z6260,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3085,Z7022,Z3085,Z3085⟩⟩,⟨⟨Z594,Z4266,Z594,Z594⟩,⟨(R u94 Z1483 94),Z5486,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u104 Z2495 104),Z6548,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u94 Z3219 94),Z7295,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4578 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R (R Z5785 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z6694,Z2658,Z2658⟩,⟨Z3380,Z7596,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,Z7647,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R (R Z4586 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z5824,Z1885,Z1885⟩,⟨Z2684,Z6699,Z2684,Z2684⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3665,Z7849,(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4915,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R Z2134 u106 106),Z6056,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6860,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3886,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1265 90),Z5179,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6274,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3096,Z7029,Z3096,Z3096⟩⟩,⟨⟨Z602,(R (R Z4276 u36 36) u100 100),Z602,Z602⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5613 u36 36) u100 100),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2509 49),Z6555,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),Z7305,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z7680,(R u65 Z30 65)⟩,⟨Z758,Z4688,Z758,Z758⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5869,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2738 113),Z6725,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3739,Z249,Z249⟩,⟨Z1075,(R (R Z4992 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u42 Z2151 42),Z6092,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u49 Z2921 49),Z6886,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,⟨Z1366,Z5348,Z1366,Z1366⟩,⟨Z2343,Z6330,Z2343,Z2343⟩,⟨Z3117,Z7067,Z3117,Z3117⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨(R u94 Z1546 94),Z5694,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2535 113),Z6590,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3256 127),Z7374,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7759,(R u65 Z65 65)⟩,⟨(R u79 Z790 79),Z4757,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,Z5972,Z1989,Z1989⟩,⟨(R u102 Z2789 102),Z6747,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R Z1153 u24 24),Z5046,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,Z6135,Z2217,Z2217⟩,⟨(R u42 Z2982 42),Z6929,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u15 Z524 15),Z4100,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u20 Z1402 20),(R (R Z5378 u36 36) u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u102 Z2376 102),Z6446,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3153 127),Z7129,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5739,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6627,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3273 63),Z7432,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7813,(R u65 Z128 65)⟩,⟨Z960,Z4855,Z960,Z960⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6018,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2837 127),Z6819,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨(R u88 Z1223 88),(R (R Z5092 u36 36) u100 100),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2248,Z6166,Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z6979,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,⟨(R Z1445 u84 84),(R (R Z5454 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6484,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3202 u30 30),Z7163,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),Z4546,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5774 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),Z6680,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z7482,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3432,Z7651,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z5853,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6704,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1037,Z4939,Z1037,Z1037⟩,⟨(R u42 Z2139 42),Z6067,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u88 Z2892 88),Z6873,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),Z5187,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2317,Z6280,Z2317,Z2317⟩,⟨Z3105,Z7033,Z3105,Z3105⟩⟩,⟨⟨Z606,Z4296,Z606,Z606⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5628,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2521 49),Z6560,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3238 63),Z7333,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7684,Z35⟩,⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),Z5882,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1086,Z5011,Z1086,Z1086⟩,⟨(R u42 Z2155 42),Z6106,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2943 113),Z6895,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,⟨Z1381,Z5360,Z1381,Z1381⟩,⟨Z2348,Z6338,Z2348,Z2348⟩,⟨Z3121,Z7079,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z633 15),Z4424,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5709 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6596,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3260 127),Z7390,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3559,Z7763,(R Z87 u82 82)⟩,⟨(R u79 Z794 79),Z4786,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2004 104),Z5984,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2796 102),Z6774,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),Z5052,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,Z6147,Z2229,Z2229⟩,⟨Z3002,Z6936,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z539 79),Z4116,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,Z5391,Z1413,Z1413⟩,⟨(R u102 Z2383 102),Z6456,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3164 127),Z7134,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨Z1659,Z5744,Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z6658,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3293 127),Z7450,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7834,Z141⟩,⟨(R Z965 u84 84),(R (R Z4865 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6023,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2847 127),Z6824,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3868,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5144,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u42 Z2255 42),Z6242,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3057 127),Z6996,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z585,Z4180,Z585,Z585⟩,⟨(R Z1470 u30 30),(R (R Z5465 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2475 u40 40),Z6535,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u94 Z3210 94),Z7167,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4558 u36 36) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1788 u36 36),(R (R Z5778 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),Z6685,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7486,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7664,(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z4640,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),Z5857,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),Z6711,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3701,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1051,Z4948,Z1051,Z1051⟩,⟨(R u42 Z2143 42),Z6080,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u104 Z2899 104),Z6877,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z5315,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨Z3109,Z7053,Z3109,Z3109⟩⟩,⟨⟨Z610,Z4304,Z610,Z610⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5657,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),Z7339,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7736,(R u1 Z40 1)⟩,⟨(R u15 Z766 15),Z4722,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5955,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2764,Z6736,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z282 102),Z3762,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1106 88),(R (R Z5018 u36 36) u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u42 Z2162 42),Z6118,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u113 Z2955 113),Z6899,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z497 90),Z4070,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1389,Z5368,Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z6411,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3127 63),Z7101,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4438,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5714 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6610,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z7395,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7768,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4795,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z5992,Z2015,Z2015⟩,⟨Z2806,Z6778,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3829,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1181,Z5075,Z1181,Z1181⟩,⟨Z2237,Z6152,Z2237,Z2237⟩,⟨Z3018,Z6942,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4132,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),Z5405,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2394 102),Z6472,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3177,Z7149,Z3177,Z3177⟩⟩,⟨⟨(R Z697 u30 30),Z4512,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5749,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6663,Z2594,Z2594⟩,⟨(R u127 Z3297 127),Z7464,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3641,Z7838,(R u20 Z158 20)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4879,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u42 Z2090 42),Z6028,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z382 88),Z3876,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5152 u36 36) u100 100),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2275,Z6254,Z2275,Z2275⟩,⟨Z3068,Z7007,Z3068,Z3068⟩⟩,⟨⟨Z590,Z4255,Z590,Z590⟩,⟨(R u94 Z1480 94),(R (R Z5472 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2479 u40 40),Z6540,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3215,Z7171,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4574 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R (R Z5782 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2647,Z6690,Z2647,Z2647⟩,⟨Z3372,Z7573,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,Z7676,(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4678,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6716,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3718,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1070,(R (R Z4956 u36 36) u100 100),Z1070,Z1070⟩,⟨(R u42 Z2147 42),Z6087,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6881,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5340,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2339,Z6310,Z2339,Z2339⟩,⟨Z3113,Z7062,Z3113,Z3113⟩⟩,⟨⟨Z614,(R (R Z4330 u36 36) u100 100),Z614,Z614⟩,⟨(R u94 Z1542 94),(R (R Z5668 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z7356,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7755,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4740,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),Z5966,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2776 u38 38),Z6743,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3771,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z5042,(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨Z2210,Z6124,Z2210,Z2210⟩,⟨Z2965,Z6920,Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R Z4082 u36 36) u100 100),Z512,Z512⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨(R u42 Z2361 42),Z6432,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3139 63),Z7114,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5728,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),Z6618,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z7426,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7808,(R u65 Z117 65)⟩,⟨(R u20 Z923 20),(R (R Z4839 u36 36) u100 100),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6008,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2815 63),Z6788,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1216 88),Z5084,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2242,Z6159,Z2242,Z2242⟩,⟨(R u63 Z3030 63),Z6972,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4146,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),Z5412,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6478,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,Z7159,Z3198,Z3198⟩⟩,⟨⟨(R u94 Z707 94),Z4530,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5764 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6672,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3316,Z7477,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3649,Z7845,(R Z189 u100 100)⟩,⟨(R u20 Z979 20),Z4898,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2122,Z6038,Z2122,Z2122⟩,⟨(R Z2880 u40 40),Z6845,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1254,(R (R Z5156 u36 36) u100 100),Z1254,Z1254⟩,⟨(R (R Z2290 u100 100) u106 106),Z6262,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3086,Z7023,Z3086,Z3086⟩⟩,⟨⟨Z595,Z4268,Z595,Z595⟩,⟨Z1490,Z5495,Z1490,Z1490⟩,⟨Z2496,Z6550,Z2496,Z2496⟩,⟨(R u94 Z3221 94),Z7297,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4579 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),(R (R Z5786 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2660 20),Z6695,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3392,Z7622,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3399,Z7648,(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R (R Z4588 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5827,Z1886,Z1886⟩,⟨(R Z2694 u100 100),Z6700,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z194,Z3666,Z7850,Z194⟩,⟨(R u20 Z990 20),Z4916,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨(R (R Z2885 u24 24) u40 40),Z6861,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3931,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1268 90),Z5183,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,Z6276,Z2295,Z2295⟩,⟨Z3099,Z7030,Z3099,Z3099⟩⟩,⟨⟨Z603,Z4282,Z603,Z603⟩,⟨(R u94 Z1528 94),(R (R Z5614 u36 36) u100 100),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2510 49),Z6556,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z7306,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,Z7681,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4696,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5870,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2739 113),Z6726,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3741,Z258,Z258⟩,⟨Z1076,(R (R Z5002 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u42 Z2152 42),Z6095,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u49 Z2926 49),Z6889,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u42 Z466 42),Z4040,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1369,Z5350,Z1369,Z1369⟩,⟨Z2344,Z6332,Z2344,Z2344⟩,⟨Z3118,Z7070,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),Z4356,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1550 94),Z5698,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2536 113),Z6591,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),Z7385,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,Z7760,(R u65 Z66 65)⟩,⟨(R u79 Z791 79),(R (R Z4758 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,Z5981,Z1990,Z1990⟩,⟨Z2790,Z6764,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1154 u24 24),Z5047,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,Z6136,Z2218,Z2218⟩,⟨(R Z2987 u26 26),Z6930,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),Z4106,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u20 Z1403 20),(R (R Z5379 u36 36) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2377,Z6448,Z2377,Z2377⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4466,Z682,Z682⟩,⟨(R u94 Z1645 94),Z5740,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2568 113),Z6628,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z7433,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7814,(R u65 Z129 65)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6019,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2840 127),Z6820,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨(R u88 Z1224 88),(R (R Z5117 u36 36) u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2249,Z6168,Z2249,Z2249⟩,⟨(R u127 Z3050 127),Z6980,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z580,Z4168,Z580,Z580⟩,⟨Z1447,Z5458,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6488,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3203 u30 30),Z7164,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z714 94),Z4548,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1765,(R (R Z5775 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6682,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,Z7483,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,Z7655,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4634,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z5854,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6706,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1045 u17 17),Z4941,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u42 Z2140 42),Z6068,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6874,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3986,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),Z5189,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2318,Z6282,Z2318,Z2318⟩,⟨Z3106,Z7034,Z3106,Z3106⟩⟩,⟨⟨Z607,Z4298,Z607,Z607⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5639,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6562,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3239 63),Z7334,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7685,(R u1 Z37 1)⟩,⟨(R u15 Z763 15),Z4714,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5935,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2750,Z6730,Z2750,Z2750⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z1095 18),(R (R Z5013 u36 36) u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u42 Z2156 42),Z6108,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2946 113),Z6896,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4050,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1382,(R (R Z5363 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u42 Z2349 42),Z6344,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3122,Z7080,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5711 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z7391,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7765,Z88⟩,⟨Z810,Z4788,Z810,Z810⟩,⟨(R u104 Z2007 104),Z5989,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u102 Z2798 102),Z6775,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),Z5053,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2231,Z6148,Z2231,Z2231⟩,⟨(R u90 Z3004 90),Z6937,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4118,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u20 Z1414 20),Z5393,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2384,Z6459,Z2384,Z2384⟩,⟨(R u127 Z3165 127),Z7135,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4492,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5746,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6659,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),Z7451,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3633,Z7835,(R u20 Z147 20)⟩,⟨(R Z966 u84 84),(R (R Z4866 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6825,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3873,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5147,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u42 Z2258 42),Z6244,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3061 127),Z6998,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,Z4182,Z586,Z586⟩,⟨(R Z1471 u30 30),(R (R Z5469 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2476 u40 40),Z6536,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u94 Z3212 94),Z7168,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z719,(R (R Z4560 u36 36) u100 100),Z719,Z719⟩,⟨(R Z1789 u36 36),(R (R Z5779 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),Z6686,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z7487,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7666,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4642,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z5858,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),Z6712,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1053,Z4949,Z1053,Z1053⟩,⟨(R u42 Z2144 42),Z6082,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6878,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4006,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5316,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2328,Z6291,Z2328,Z2328⟩,⟨Z3110,Z7055,Z3110,Z3110⟩⟩,⟨⟨Z611,Z4306,Z611,Z611⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5658,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z7340,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3496,Z7743,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5956,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2768,Z6738,Z2768,Z2768⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨(R u94 Z1110 94),(R (R Z5019 u36 36) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4074,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1390,Z5369,Z1390,Z1390⟩,⟨(R u42 Z2355 42),Z6412,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5715 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6611,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z7396,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7782,(R u1 Z104 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z4797,(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨(R u63 Z2808 63),Z6781,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1210 88),Z5077,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2238,Z6155,Z2238,Z2238⟩,⟨(R u63 Z3023 63),Z6943,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4138,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1426,Z5406,Z1426,Z1426⟩,⟨(R Z2397 u106 106),Z6474,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3182,Z7150,Z3182,Z3182⟩⟩,⟨⟨Z702,(R (R Z4514 u36 36) u100 100),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5751,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3298 127),Z7465,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3642,Z7839,(R Z163 u36 36)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4890,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u42 Z2093 42),Z6030,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z2859,Z6842,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3877,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1235,(R (R Z5153 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2278,Z6255,Z2278,Z2278⟩,⟨Z3071,Z7012,Z3071,Z3071⟩⟩,⟨⟨Z591,Z4262,Z591,Z591⟩,⟨(R u94 Z1481 94),Z5482,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u104 Z2491 104),Z6546,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u94 Z3216 94),Z7172,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4575 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1811,(R (R Z5783 u36 36) u100 100),Z1811,Z1811⟩,⟨Z2652,Z6691,Z2652,Z2652⟩,⟨Z3375,Z7591,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z7677,(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4680,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z5865,Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6719,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1071,(R (R Z4981 u36 36) u100 100),Z1071,Z1071⟩,⟨(R u42 Z2148 42),Z6088,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6882,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5341,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2340,Z6311,Z2340,Z2340⟩,⟨Z3114,Z7063,Z3114,Z3114⟩⟩,⟨⟨Z615,(R (R Z4332 u36 36) u100 100),Z615,Z615⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z5669 u36 36) u100 100),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2532 113),Z6584,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3253 127),Z7357,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3536,Z7756,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z787 79),(R (R Z4741 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1970 102),Z5967,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2778 u38 38),Z6744,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3773,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1129,Z5043,Z1129,Z1129⟩,⟨Z2211,Z6130,Z2211,Z2211⟩,⟨Z2966,Z6923,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4084 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u20 Z1399 20),(R (R Z5374 u36 36) u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2364,Z6434,Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z7115,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4454,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5729,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6620,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3270 63),Z7429,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7809,(R u65 Z118 65)⟩,⟨(R u20 Z924 20),(R (R Z4849 u36 36) u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z2064 104),Z6012,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2824 63),Z6789,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1217 88),Z5085,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2243 42),Z6160,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3036 63),Z6976,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z562,(R (R Z4150 u36 36) u100 100),Z562,Z562⟩,⟨(R u90 Z1433 90),Z5413,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6479,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3199 u30 30),Z7160,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z708,Z4534,Z708,Z708⟩,⟨Z1712,(R (R Z5765 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6674,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z7479,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3651,Z7846,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z980 20),Z4899,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2130 u106 106),Z6040,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2881 u24 24),Z6846,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z393 88),Z3881,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5166,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2291 u106 106),Z6263,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3092,Z7026,Z3092,Z3092⟩⟩,⟨⟨Z599,Z4270,Z599,Z599⟩,⟨Z1491,(R (R Z5598 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u104 Z2497 104),Z6551,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u94 Z3222 94),Z7299,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4580 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R (R Z5787 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2665 20),Z6696,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3393,Z7628,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7649,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4626,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z5828,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2695 u84 84),Z6702,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,Z7851,(R u1 Z200 1)⟩,⟨Z1023,Z4917,Z1023,Z1023⟩,⟨(R u42 Z2137 42),Z6063,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2886,Z6869,Z2886,Z2886⟩⟩,⟨⟨Z406,Z3976,Z406,Z406⟩,⟨Z1287,Z5184,Z1287,Z1287⟩,⟨Z2300,Z6278,Z2300,Z2300⟩,⟨Z3100,Z7031,Z3100,Z3100⟩⟩,⟨⟨Z604,Z4284,Z604,Z604⟩,⟨(R u94 Z1529 94),(R (R Z5615 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2514 49),Z6558,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),Z7330,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7682,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4700,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1955 102),Z5871,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),Z6727,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3746,Z261,Z261⟩,⟨(R u18 Z1082 18),Z5007,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u42 Z2153 42),Z6099,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u49 Z2932 49),Z6891,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u42 Z472 42),Z4042,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1375,(R (R Z5353 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨Z3119,Z7074,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),Z4360,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,Z5702,Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z6592,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),Z7387,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,Z7761,(R u65 Z68 65)⟩,⟨(R u79 Z792 79),Z4764,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2001 u40 40),Z5982,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2793 102),Z6767,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1156 88),Z5050,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2219,Z6139,Z2219,Z2219⟩,⟨Z2992,Z6931,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z529 15),Z4108,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u20 Z1411 20),(R (R Z5380 u36 36) u100 100),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2378,Z6454,Z2378,Z2378⟩,⟨(R u127 Z3162 127),Z7132,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4470,Z689,Z689⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5742,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2569 113),Z6654,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z7445,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7815,(R u65 Z130 65)⟩,⟨Z963,(R (R Z4863 u36 36) u100 100),Z963,Z963⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6020,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2841 127),Z6821,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3864,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u88 Z1228 88),(R (R Z5138 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2252,Z6234,Z2252,Z2252⟩,⟨(R u127 Z3051 127),Z6981,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z581,Z4172,Z581,Z581⟩,⟨Z1464,Z5461,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6491,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,Z7165,Z3208,Z3208⟩⟩,⟨⟨Z715,Z4550,Z715,Z715⟩,⟨(R Z1786 u36 36),(R (R Z5776 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z6683,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z7484,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7662,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R (R Z2699 u84 84) u100 100),Z6707,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1046 u17 17),(R (R Z4942 u36 36) u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u42 Z2141 42),Z6071,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 Z2897 104),Z6875,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3988,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5191,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2319,Z6286,Z2319,Z2319⟩,⟨Z3107,Z7035,Z3107,Z3107⟩⟩,⟨⟨Z608,Z4300,Z608,Z608⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5649,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z7335,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3491,Z7686,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z764 15),Z4716,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5942,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2753,Z6732,Z2753,Z2753⟩⟩,⟨⟨Z275,Z3760,Z275,Z275⟩,⟨(R u94 (R u88 Z1104 88) 94),(R (R Z5015 u36 36) u100 100),(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨(R u42 Z2157 42),Z6110,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u113 Z2952 113),Z6897,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4058,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1387,Z5365,Z1387,Z1387⟩,⟨Z2351,Z6346,Z2351,Z2351⟩,⟨Z3123,Z7081,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4430 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5712 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z7392,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7766,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4789 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2009 104),Z5990,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2799 102),Z6776,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3827,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1162 88),Z5054,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨(R u90 Z3006 90),Z6938,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4126,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1421 90),Z5403,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u102 Z2388 102),Z6460,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4500,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5747,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6660,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),Z7459,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3635,Z7836,(R u20 Z149 20)⟩,⟨(R Z967 u84 84),(R (R Z4867 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2084 42),Z6026,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2850 127),Z6826,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3874,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1232 88),(R (R Z5149 u36 36) u100 100),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2261,Z6246,Z2261,Z2261⟩,⟨(R u127 Z3062 127),Z6999,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z587,Z4186,Z587,Z587⟩,⟨(R u94 Z1478 94),(R (R Z5470 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2477,Z6538,Z2477,Z2477⟩,⟨(R u94 Z3213 94),Z7169,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4568 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,(R (R Z5780 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z6687,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,Z7488,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z7673,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),Z5859,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),Z6713,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1063,Z4950,Z1063,Z1063⟩,⟨(R u42 Z2145 42),Z6083,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u104 Z2902 104),Z6879,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4010 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5317 u36 36) u100 100),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2331,Z6292,Z2331,Z2331⟩,⟨Z3111,Z7056,Z3111,Z3111⟩⟩,⟨⟨Z612,Z4310,Z612,Z612⟩,⟨(R u94 Z1540 94),Z5662,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z7341,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,Z7747,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),Z4730,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5958,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2774 u38 38),Z6740,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨(R u94 Z1111 94),(R (R Z5020 u36 36) u100 100),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2191,Z6122,Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z6917,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4078,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1392,Z5370,Z1392,Z1392⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨(R u63 Z3136 63),Z7112,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4448,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5716 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6612,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3267 63),Z7397,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7790,(R u65 Z115 65)⟩,⟨Z917,Z4807,Z917,Z917⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5999,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2811 63),Z6783,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1211 88),(R (R Z5078 u36 36) u100 100),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2240,Z6156,Z2240,Z2240⟩,⟨(R u63 Z3024 63),Z6945,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4140,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5408,Z1427,Z1427⟩,⟨Z2401,Z6475,Z2401,Z2401⟩,⟨Z3188,Z7151,Z3188,Z3188⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4515 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5762 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),Z7467,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z172,Z3644,Z7841,Z172⟩,⟨(R u20 (R u18 Z974 18) 20),Z4892,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2109,Z6031,Z2109,Z2109⟩,⟨Z2860,Z6843,Z2860,Z2860⟩⟩,⟨⟨Z390,Z3878,Z390,Z390⟩,⟨Z1247,(R (R Z5154 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2287,Z6256,Z2287,Z2287⟩,⟨Z3080,Z7013,Z3080,Z3080⟩⟩,⟨⟨Z593,Z4263,Z593,Z593⟩,⟨(R u94 Z1482 94),Z5484,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2493,Z6547,Z2493,Z2493⟩,⟨(R u94 Z3218 94),Z7294,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4576 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R (R Z5784 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u20 Z2654 20),Z6692,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3378,Z7592,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z7678,(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z4684,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5867,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2731 113),Z6721,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨Z1072,Z4985,Z1072,Z1072⟩,⟨(R u42 Z2149 42),Z6090,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2912,Z6883,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4032,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5342 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2341,Z6312,Z2341,Z2341⟩,⟨Z3115,Z7065,Z3115,Z3115⟩⟩,⟨⟨Z616,Z4340,Z616,Z616⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z5670 u36 36) u100 100),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2533 113),Z6587,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3254 127),Z7359,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,Z7757,(R u65 Z62 65)⟩,⟨(R u79 Z788 79),Z4745,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1975 102),Z5968,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2781,Z6745,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z293 102),Z3774,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1141,Z5044,Z1141,Z1141⟩,⟨Z2212,Z6131,Z2212,Z2212⟩,⟨(R u42 Z2971 42),Z6926,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u15 Z518 15),Z4090,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R (R Z5376 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u42 Z2367 42),Z6438,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3151 127),Z7116,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1629 u30 30),Z5731,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2549 49),Z6623,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z7430,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7811,(R u65 Z126 65)⟩,⟨(R u20 Z925 20),Z4853,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 Z2065 104),Z6015,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),Z6790,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1218 88),Z5087,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2245 42),Z6163,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3037 63),Z6977,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z565,(R (R Z4152 u36 36) u100 100),Z565,Z565⟩,⟨(R u90 Z1436 90),Z5414,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6480,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3200 u30 30),Z7161,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),Z4538,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5766 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6675,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z7480,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3661,Z7847,(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4910,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R Z2131 u106 106),Z6054,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6847,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3882,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1262 90),Z5168,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6270,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3093,Z7027,Z3093,Z3093⟩⟩,⟨⟨Z600,(R (R Z4274 u36 36) u100 100),Z600,Z600⟩,⟨Z1493,Z5604,Z1493,Z1493⟩,⟨(R u104 Z2498 104),Z6552,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u94 Z3223 94),Z7302,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4582 u36 36) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1817,(R (R Z5788 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z6697,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3394,Z7644,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33504 ok33504)
