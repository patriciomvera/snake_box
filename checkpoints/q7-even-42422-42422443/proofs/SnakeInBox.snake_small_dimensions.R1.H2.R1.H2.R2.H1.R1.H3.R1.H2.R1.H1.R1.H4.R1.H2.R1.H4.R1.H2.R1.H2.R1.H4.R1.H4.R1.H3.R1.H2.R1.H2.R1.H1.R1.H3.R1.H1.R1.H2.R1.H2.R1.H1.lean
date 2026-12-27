import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 7969822183543728963604) (lf 90117)) (node (lf 1368103) (lf 864791194952532022) (lf 945857082321141816) (lf 1368103)) (node (lf 127007486173319) (lf 927833890268758056) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 12819152934) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3473751) (lf 1098976173398310948) (lf 5033517067)) (node (lf 59926403964941) (lf 1080977171206242382) (lf 9003002008747719229510) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 819750795330633774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 1004413780866187334) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1204243) (lf 113260637044803) (lf 1044926379995037734) (lf 1204243)) (node (lf 11363716799950966112292) (lf 8264898028930557345808) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48934106587159) (lf 8265123235300205346880) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007282) (lf 101164197019656) (lf 2007282) (lf 2007282))) (node (node (lf 12550627467) (lf 878296496611885096) (lf 118760544075846) (lf 12550627467)) (node (lf 35738222026781) (lf 774704905868115996) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 666607518017028104) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 97865930522636) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3424565) (lf 9002902902068126203924) (lf 1335443)) (node (lf 1384489) (lf 100066497888310) (lf 882808886426894396) (lf 1384489)) (node (lf 5973352517) (lf 1008898683830009896) (lf 5973352517) (lf 5973352517)) (node (lf 8121098345) (lf 13154115652) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 1044938474622779428) (lf 9887652997285959254020)) (node (lf 1433647) (lf 10939727956) (lf 9002984000946279481426) (lf 1433647)) (node (lf 6510223377) (lf 963865986091106350) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 122609640030288) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704491029) (lf 837759150552727568) (lf 6936804527508742930474) (lf 5704491029)) (node (lf 135802102669491) (lf 864770298930003984) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 8265105228598277226574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393817) (lf 9002812823478508863496) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506572230805) (lf 92369916461096) (lf 127557442535506) (lf 121506572230805)) (node (lf 8389107741) (lf 927827293467426844) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 1062972116733624328) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 9002839847275296391180) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 846767993437601828) (lf 13221568645)) (node (lf 101166412513416) (lf 102265521111098) (lf 7748524331441874059332) (lf 101166412513416)) (node (lf 12175328519692063694914) (lf 837764097012875308) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 15570108479) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988677) (lf 3457393) (lf 990907372917112868) (lf 11610988677)) (node (lf 3959873587) (lf 1080983770423492698) (lf 3959873587) (lf 3959873587)) (node (lf 133605361344659) (lf 100063880609846) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541480) (lf 1044956066809110620) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12282159239) (lf 89619862323216) (lf 120958225186866) (lf 12282159239)) (node (lf 4362543145) (lf 1080943082922999824) (lf 4362543145) (lf 4362543145)) (node (lf 15034163414) (lf 117655797940308) (lf 15034163414) (lf 15034163414)) (node (lf 8389615675) (lf 7969885227341442498568) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 963877534184423468) (lf 9002839868166017318962) (lf 221207)) (node (lf 1581247) (lf 7084324435803647606824) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 81369229459476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 13556596772) (lf 11208417415)) (node (lf 129204227498123) (lf 1080969474624847936) (lf 8560262135479863541828) (lf 129204227498123)) (node (lf 14832672909) (lf 94566053740588) (lf 14832672909) (lf 14832672909)) (node (lf 68726792478765) (lf 945857083193573432) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892968591) (lf 3416479) (lf 118758396592166) (lf 13892968591)) (node (lf 4094058533) (lf 6198808649475800924176) (lf 4094058533) (lf 4094058533)) (node (lf 51133264076869) (lf 102262903865402) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684649324680) (lf 927848736091652124) (lf 12617121852) (lf 972878684649324680)) (node (lf 103916399648939) (lf 7084306414808068325404) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 8855446079352376918102) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 747674506507878412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830097) (lf 927848737299611694) (lf 9003056040948131495986) (lf 2214830097)) (node (lf 565315) (lf 819747499211669544) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1826852) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 115458653700116) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 7969840197942238478356) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 100066497560630) (lf 8117513249515194957880) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 92367030485032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 14966669354) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3440987) (lf 909828284765110308) (lf 13624254603)) (node (lf 59927477723149) (lf 113260637421646) (lf 9003056054142271029322) (lf 59927477723149)) (node (lf 1071978770998051014) (lf 864786791604420654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 1004421477447696454) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 123156241842243) (lf 101166478721066) (lf 10403094675)) (node (lf 11363716799950965997588) (lf 6862963493724590800912) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 65426780905495) (lf 8855446067257749012544) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 878304193193394216) (lf 134153707094086) (lf 1286173)) (node (lf 8389107771) (lf 8855274910680699322396) (lf 8389107771) (lf 8389107771)) (node (lf 15101305051) (lf 14966390792) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 108861046964236) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3506487) (lf 990873288056635412) (lf 872488965)) (node (lf 31338833174537) (lf 927843788759089210) (lf 8560181066288524214332) (lf 31338833174537)) (node (lf 5973254153) (lf 783720898799976492) (lf 5973254153) (lf 5973254153)) (node (lf 108807751488355205487820840) (lf 13557555274) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940491) (lf 3260771) (lf 107757508788260) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 981902377450422358) (lf 8707854113463434182744) (lf 11142328850567594852366)) (node (lf 1728595) (lf 8265006136212335362102) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 134148203872319) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771907383428) (lf 927831143100301328) (lf 8117414162626811232298) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 8855301925681393827856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8265123242996786741326) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 7305757404690416893960) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386137229) (lf 878297596391964716) (lf 129756868477016) (lf 103914386137229)) (node (lf 103916399599773) (lf 85769960718364) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095537232) (lf 891789698409218060) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969217) (lf 8707754992490189996044) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 882786900221427845) (lf 3178821) (lf 11408850980) (lf 882786900221427845)) (node (lf 1044936279962468488) (lf 927847087293972544) (lf 8707755023276515573828) (lf 1044936279962468488)) (node (lf 15772278987) (lf 8855301941074556616748) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 15838576735) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3277173) (lf 1098997064119549988) (lf 1140973575)) (node (lf 133603213631667) (lf 1080987066810892384) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 8855301948771138011194) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896979) (lf 630578717038575624) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416376981) (lf 756694358065217564) (lf 103366441533496) (lf 12416376981)) (node (lf 106115288719529) (lf 963849493416689680) (lf 106115288719529) (lf 106115288719529)) (node (lf 67626206978123) (lf 119854821228628) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 990866690986868744) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 1008913530458210348) (lf 882803388868755506) (lf 778263)) (node (lf 1581121) (lf 8043555127638289121320) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 909808494965243924) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1044916484390027284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3490127) (lf 14764703780) (lf 1122313)) (node (lf 129205167022219) (lf 105561169879104) (lf 7969903275824812474438) (lf 129205167022219)) (node (lf 120959836651660) (lf 963864886311043116) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429788193594314408036) (lf 1004413780195098684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 6936777503711955402790) (lf 10035172900632860393480)) (node (lf 7852154917) (lf 702640712344371216) (lf 7852154917) (lf 7852154917)) (node (lf 48933972254741) (lf 927847084408291392) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 828737101985251336) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 129754989428796) (lf 1946378259)) (node (lf 138001394393259) (lf 8855193845887406506012) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 1080981566635507798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 882782497342259212) (lf 1056887) (lf 1056887))) (node (node (lf 6509830161) (lf 981880387217866798) (lf 8117414170323392626744) (lf 6509830161)) (node (lf 1614019) (lf 8855274917277769089064) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 111057050353700) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 129752305074196) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 882786896194338836) (lf 1597573)) (node (lf 100616656707719) (lf 981884785264377910) (lf 9002983986652628320312) (lf 100616656707719)) (node (lf 7047012421) (lf 963862687287787560) (lf 7047012421) (lf 7047012421)) (node (lf 15638257831) (lf 1062972119015325738) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3277149) (lf 990893079265738788) (lf 13624369291)) (node (lf 130304812884139) (lf 117660831105108) (lf 990910671452045392) (lf 130304812884139)) (node (lf 8781650092016033906830) (lf 927837186387722286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1062972120894373958) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 878287698908119056) (lf 11409162282) (lf 14161207443)) (node (lf 65424633258023) (lf 8264916043329066860560) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 1080969472007602240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 127552476479496) (lf 7986896951) (lf 7986896951))) (node (node (lf 51131384569869) (lf 107213658685480) (lf 134153975529546) (lf 51131384569869)) (node (lf 4362575917) (lf 864776895999770652) (lf 4362575917) (lf 4362575917)) (node (lf 123160135155868) (lf 909801897895477256) (lf 123160135155868) (lf 123160135155868)) (node (lf 1958111) (lf 118756651761676) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 8117540251321749930004) (lf 1409392645)) (node (lf 57728185999397) (lf 963872585778118714) (lf 1044938474622943292) (lf 57728185999397)) (node (lf 7047094281) (lf 819749695819005996) (lf 7047094281) (lf 7047094281)) (node (lf 1080992019110461608) (lf 1826896) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86321394720901) (lf 3178861) (lf 972886377069330468) (lf 86321394720901)) (node (lf 131403384971407) (lf 1080981569252753494) (lf 9003074076237361938520) (lf 131403384971407)) (node (lf 63228026216531) (lf 927841586850152502) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323209296) (lf 1044950569250971730) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5838659591) (lf 963859940119330832) (lf 8707755008982864412714) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 8043708236831480463376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 1008919574282502222) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950812216) (lf 882780299124572168) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 846763051944411276) (lf 878304193461829676) (lf 134155183489116) (lf 846763051944411276)) (node (lf 105565801365660) (lf 981870488995971100) (lf 105565801365660) (lf 105565801365660)) (node (lf 106390194929471083827036192) (lf 990868890211549196) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248821441) (lf 9002983962463372509196) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 891806189405683748) (lf 4764917767)) (node (lf 32438747488267) (lf 963875884313002048) (lf 972885277557784644) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 8265069181109560524844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3424633) (lf 1062977062656868388) (lf 9731956875)) (node (lf 1089973376620322978) (lf 123156242071648) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610195) (lf 1080966172667183162) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 81372987424776) (lf 16846332147) (lf 16846332147))) (node (node (lf 14564139159) (lf 783715955829489692) (lf 115461069619256) (lf 14564139159)) (node (lf 105565532897448) (lf 981863891926204432) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961242) (lf 123153624596564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 9002956938666584981512) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564827) (lf 107213927415852) (lf 8560181060790966075442) (lf 1564827)) (node (lf 11806492703664705601568) (lf 774711503206318120) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 945837291984273428) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 93468420816916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11342520455) (lf 3227987) (lf 828760191729549348) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 113260637093966) (lf 1044943972181082182) (lf 8633913990596238000266)) (node (lf 129757137633420) (lf 981879285088993324) (lf 129757137633420) (lf 129757137633420)) (node (lf 13429788193594314358828) (lf 1044938474623066172) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035389081661512728584) (lf 3473791) (lf 7969822193439333613606) (lf 10035389081661512728584)) (node (lf 7852236857) (lf 8855139796094808195088) (lf 7852236857) (lf 7852236857)) (node (lf 64327672045589) (lf 1080969471202066496) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389599349) (lf 74772159692808) (lf 8389599349) (lf 8389599349))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 115461874925636) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 6715389547731715719196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 1080983765390327898) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 1044912086343516172) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 1080959579020197934) (lf 7748515317645549535288) (lf 319523)) (node (lf 1613893) (lf 8043645199630836695080) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 7305712375291212873748) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 9002893894868871446548) (lf 1597575)) (node (lf 8486322024707362447522) (lf 1080963977066709046) (lf 8707908139066776682552) (lf 8486322024707362447522)) (node (lf 5436399625) (lf 981877085797302312) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 14966784056) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 3408225) (lf 882808885621522468) (lf 15944059559941)) (node (lf 129754989961386) (lf 123158389325908) (lf 1044956066809086032) (lf 129754989961386)) (node (lf 62128917192783) (lf 1008901980485746734) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 1004421477716131914) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 878296495001272336) (lf 127554758180906) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 783705505637187600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1008919572671791182) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 7305712368694143107080) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 1008898686447255592) (lf 15570108496) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 864776898684125212) (lf 68723839311917) (lf 68723839311917)) (node (lf 778327) (lf 972852292678778888) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 134149814779916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 9003056024455457079316) (lf 4630683653)) (node (lf 101716168335497) (lf 1008908582051905594) (lf 9002983988851651575868) (lf 101716168335497)) (node (lf 12101532535098593296392) (lf 819749698503360556) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131957033566376) (lf 14496292952) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10537279629) (lf 3285391) (lf 118753162035236) (lf 10537279629)) (node (lf 1071961176664260750) (lf 117660831416406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 100063880314934) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 1044953867785855064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1499287) (lf 1008895936393117712) (lf 103366038880306) (lf 1499287)) (node (lf 8120639543) (lf 927820696397660176) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 113258020143182) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 8560172030501967134728) (lf 2056315) (lf 2056315))) (node (node (lf 990895282651824268) (lf 927848737165393964) (lf 6936804531906789441586) (lf 990895282651824268)) (node (lf 532543) (lf 1080949680798302236) (lf 532543) (lf 532543)) (node (lf 140752589668568) (lf 12819005460) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227907) (lf 801722100888141844) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 12348489764) (lf 11208302727)) (node (lf 102816082665643) (lf 1008911876090232867) (lf 7969939303522319876164) (lf 102816082665643)) (node (lf 15906611403) (lf 963864884029325356) (lf 15906611403) (lf 15906611403)) (node (lf 15772246187) (lf 1004421476105519154) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3539321) (lf 101166210285606) (lf 11745222795)) (node (lf 4094107699) (lf 131952335093872) (lf 4094107699) (lf 4094107699)) (node (lf 51132995624981) (lf 981886981401952314) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 7305577260705321746440) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139145) (lf 878304192388087836) (lf 129754720993336) (lf 14564139145)) (node (lf 67623924949035) (lf 1080943083460100112) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 8265123247394833252438) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 9003001974662858768392) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826967) (lf 837765199141748782) (lf 1098976173398556722) (lf 1826967)) (node (lf 1153027620231151800) (lf 7600878305864728363048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1062972117538930708) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 107762072190996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 756683911430455428) (lf 3424597) (lf 97861903990820) (lf 756683911430455428)) (node (lf 24741897609229) (lf 981897979403911246) (lf 8117540278809540624454) (lf 24741897609229)) (node (lf 61028331806791) (lf 1080958476622889004) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175177957) (lf 972885278027612228) (lf 16175177957) (lf 16175177957))) (node (node (lf 79724123619464) (lf 92369916026920) (lf 8560136018197622521894) (lf 79724123619464)) (node (lf 4093943829) (lf 7084306408210998558736) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 1098953083654012936) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550643867) (lf 107212853674012) (lf 129755526299716) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 7895981168451274506268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 123153624793184) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 6936741460621285212172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1400995) (lf 95668451377198) (lf 8117459206319666413624) (lf 1400995)) (node (lf 1630279) (lf 864783495753891880) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 127550328922148) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 8117396136133673811988) (lf 90119)) (node (lf 30239724216359) (lf 878307492667850806) (lf 972878680488017976) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 981877083783987240) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274535) (lf 1004403883113906214) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3490135) (lf 846777889042399268) (lf 9597722763)) (node (lf 33538124849165) (lf 1080977173353726030) (lf 9003056051943247773766) (lf 33538124849165)) (node (lf 131405532717255) (lf 819750797746552878) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 122608834707526) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 13086916643) (lf 8560262118987189125158) (lf 5570207763)) (node (lf 11363716799950966112276) (lf 8855193839290336739344) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 65426915254343) (lf 8855419045659984740416) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443654372) (lf 103363220307976) (lf 16443654372) (lf 16443654372))) (node (node (lf 14698111115) (lf 819747502097350696) (lf 120959567364166) (lf 14698111115)) (node (lf 68723839311931) (lf 774704906136551452) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 1004384089891045384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 101164465455116) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3359031) (lf 7748542319452104507412) (lf 1597587)) (node (lf 31338833174565) (lf 107214598537270) (lf 8560172059089269456956) (lf 31338833174565)) (node (lf 7047094341) (lf 1080956277599633448) (lf 7047094341) (lf 7047094341)) (node (lf 66528037642281) (lf 14966882372) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652997286160605188) (lf 3539297) (lf 1062952873400696868) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 13087211604) (lf 9003002015344788996178) (lf 25841409253391)) (node (lf 7583965201) (lf 8265123225404600696878) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 122610042732624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 878304191582781456) (lf 8117396148228301717546) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 7896071233846752313360) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 8855401038958056620110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122649) (lf 8117396129536604045320) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 103914386186381) (lf 92369916493864) (lf 134154512400466) (lf 103914386186381)) (node (lf 68723570745373) (lf 981870486714220572) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 122604942032908) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 846753701128798220) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 972868784883023908) (lf 10000375941)) (node (lf 127555698237606) (lf 107214866939962) (lf 7969885260326791331908) (lf 127555698237606)) (node (lf 12175328513094792527882) (lf 7600923344060025405484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 15570821224) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611119757) (lf 3482023) (lf 1098993765584617508) (lf 11611119757)) (node (lf 3959840787) (lf 119859854639194) (lf 3959840787) (lf 3959840787)) (node (lf 1089990970954113218) (lf 864793388674187322) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663525096) (lf 1099005860212703295) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429642887) (lf 107212048367632) (lf 127555295051826) (lf 14429642887)) (node (lf 8120705081) (lf 79172890951696) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 117656066375764) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 8560181037701221892104) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 981879287706239020) (lf 846774591849726002) (lf 221199)) (node (lf 1564859) (lf 7600833269868454576168) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004410478975811604) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 945837291111481364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 655396) (lf 13355901063)) (node (lf 102816082649227) (lf 1080971125838446656) (lf 9002983993249698086980) (lf 102816082649227)) (node (lf 15906414733) (lf 94566322176044) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930661) (lf 1004418177973239864) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 120957419880486) (lf 7600842263877932630150)) (node (lf 4094058517) (lf 6346382602065745772560) (lf 4094058517) (lf 4094058517)) (node (lf 64327672078421) (lf 927847081992372288) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 765686706262540296) (lf 2007157) (lf 2007157))) (node (node (lf 118759605059720) (lf 89620667334684) (lf 118759872987196) (lf 118759605059720)) (node (lf 103916399648923) (lf 756690504942682140) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 1008923972329013334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852565098911132447113276) (lf 9395535884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362346525) (lf 95663149137955) (lf 7305757431078695960632) (lf 4362346525)) (node (lf 581699) (lf 7084387486198430908456) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 122607492284452) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 118757188632596) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 9002857866071852417044) (lf 1138821)) (node (lf 100617059377319) (lf 107214598209590) (lf 9002956965054864048184) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 92367298920488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 1004413778987139114) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3490139) (lf 101160438923300) (lf 11476787339)) (node (lf 11068316684945203691532) (lf 113262784905294) (lf 990907372917112912) (lf 11068316684945203691532)) (node (lf 999912930287337614) (lf 8265006131814288850990) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 990900776048754758) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 13087244323) (lf 103365502009386) (lf 12013707411)) (node (lf 1499191) (lf 7084324422609508073488) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1008911877701107776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 9127460872) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 864783498371137576) (lf 13556645962) (lf 33537050976269)) (node (lf 33539064438813) (lf 837755300651417628) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 882780300131205128) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 111060070252556) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1044916484390387732) (lf 1409359877)) (node (lf 57728185999399) (lf 927848738104918074) (lf 8707755018878469062716) (lf 57728185999399)) (node (lf 7046995977) (lf 8264925065921484406828) (lf 7046995977) (lf 7046995977)) (node (lf 132506789404841) (lf 14966931530) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95118293049483) (lf 3309923) (lf 972885277557686308) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 981902379597906006) (lf 9003002018643323879512) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 8855301946572114755638) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 972892974609006674) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 927848735286345744) (lf 8707709972986590625834) (lf 1237015)) (node (lf 9076653869361651925158) (lf 864770301345923088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 981897976518230094) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 846751502105542664) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572181645) (lf 819749701120606252) (lf 134154915053656) (lf 121506572181645)) (node (lf 106115557073053) (lf 85770229153820) (lf 106115557073053) (lf 106115557073053)) (node (lf 106389051217826615441096736) (lf 945832893937762316) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657838145) (lf 1062926485121794060) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 828755793682972708) (lf 2617319431)) (node (lf 127555698237576) (lf 927848738507571264) (lf 9002902928456405270596) (lf 127555698237576)) (node (lf 13893197963) (lf 864785694508711980) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 15839518828) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3252619) (lf 1044956066809085988) (lf 3154255887)) (node (lf 133602945163411) (lf 1080987068958376032) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 864793391090106426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 76974940848136) (lf 7986896947) (lf 7986896947))) (node (node (lf 14563860629) (lf 878294296783290396) (lf 107764488110136) (lf 14563860629)) (node (lf 12953526455) (lf 8265123208911926280208) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 119855089664084) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 1044909887320621064) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 1080958479508570156) (lf 9002893911361545863218) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 8264916056523206393896) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 1098959680723779604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2751602697) (lf 3539279) (lf 15570108452) (lf 2751602697)) (node (lf 6862972516324592599178) (lf 107215269593152) (lf 945864778902536262) (lf 6862972516324592599178)) (node (lf 129755929673868) (lf 963864886579478572) (lf 129755929673868) (lf 129755929673868)) (node (lf 13429734148749317144620) (lf 105015977574460) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 82209907356971112272592904) (lf 3383707) (lf 9002812839971183280166) (lf 82209907356971112272592904)) (node (lf 7852154901) (lf 7895909104260166680592) (lf 7852154901) (lf 7852154901)) (node (lf 64327403610133) (lf 927847084676726848) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566579) (lf 882780298319003656) (lf 8389566579) (lf 8389566579))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 134153036005436) (lf 3959660571)) (node (lf 138001394393243) (lf 756690507358601244) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 8855446081551400173658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 891789696731217932) (lf 1056879) (lf 1056879))) (node (node (lf 6510092321) (lf 981891932828155950) (lf 8560136028093227171896) (lf 6510092321)) (node (lf 1630403) (lf 7600923341861002149928) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 122609103093796) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 134150351650836) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 7748515297854340235284) (lf 1138823)) (node (lf 127005875314855) (lf 981891933365026870) (lf 8560280143281303289912) (lf 127005875314855)) (node (lf 4765294601) (lf 963862687556223016) (lf 4765294601) (lf 4765294601)) (node (lf 16040911047) (lf 1099000916034355242) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3293533) (lf 1044936275599491108) (lf 13624500363)) (node (lf 130303739125901) (lf 119857706909780) (lf 1044953867785797712) (lf 130303739125901)) (node (lf 6510223439) (lf 927837188803641390) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 756694357259911184) (lf 115460130095146) (lf 12013756563)) (node (lf 65424633258007) (lf 8855211853688846254096) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 105561438748736) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 129751499767816) (lf 7986798647) (lf 7986798647))) (node (node (lf 85835946946058649289785356) (lf 963862690173468712) (lf 14093533264) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 8265006121918684200988) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1004413776705437704) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 120955675049996) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 8560262109091584475156) (lf 2483134469)) (node (lf 57727112224777) (lf 963877535123947578) (lf 1062952873400860732) (lf 57727112224777)) (node (lf 7047159817) (lf 8264961094718503436332) (lf 7047159817) (lf 7047159817)) (node (lf 1080992019110461608) (lf 14094426194) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95117487743109) (lf 3244397) (lf 1044943972181000228) (lf 95117487743109)) (node (lf 131403384938639) (lf 1080981571400237142) (lf 9003056064037875679324) (lf 131403384938639)) (node (lf 102158438020456222141603906) (lf 1008906378532257846) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132188991568) (lf 1062964968028889170) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 1062942977796210730) (lf 5838921751)) (node (lf 1515577) (lf 8265069165716397735952) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1008919574550937678) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 7748515291257270468616) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990878240020267148) (lf 864785697394393132) (lf 129757942218856) (lf 990878240020267148)) (node (lf 864795044787617948) (lf 8855446047466539712540) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564942040) (lf 1099000914021089292) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303352131776) (lf 9003001976861882023948) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 93463857414180) (lf 4765048839)) (node (lf 58827831894059) (lf 963877535526600768) (lf 990899676335702084) (lf 58827831894059)) (node (lf 14832722117) (lf 8855364991469339918380) (lf 14832722117) (lf 14832722117)) (node (lf 16040943787) (lf 1004411580500721714) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3449251) (lf 1099005860212703268) (lf 9731956871)) (node (lf 1089971177395601554) (lf 123158389555296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972369429) (lf 102262903570490) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 6567707497755597504520) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416360585) (lf 819744752848519196) (lf 118759604551736) (lf 12416360585)) (node (lf 1531963) (lf 8855446040869469945872) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 131949449314388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 8560262102494514708488) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 94568939749420) (lf 9002902918560800620594) (lf 1826971)) (node (lf 11806492703664705568800) (lf 7084333443002902364200) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 1004418175557320724) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 97866467393556) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907717) (lf 3277139) (lf 846774590507466788) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 113262784577614) (lf 1098987168514834502) (lf 8633913991695749628042)) (node (lf 1695823) (lf 8855446056262632734764) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 891820484734795844) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389081661512712200) (lf 3506559) (lf 8707691956389057855526) (lf 10035389081661512712200)) (node (lf 3825508373) (lf 702640714760290320) (lf 3825508373) (lf 3825508373)) (node (lf 64327135043605) (lf 105561170018368) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 972852292208590856) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 118760409858116) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 7084324429206577840156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 1080983765658763354) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 6789149493632830849036) (lf 1007711) (lf 1007711))) (node (node (lf 352291) (lf 1080971124630487086) (lf 7969876246530466807864) (lf 352291)) (node (lf 11953940565910645915652) (lf 8265006128515753967656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 118753631862820) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 801722102901522452) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 891794095449096212) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1080971125167358006) (lf 9003056044246666379320) (lf 8486285992611741450374)) (node (lf 7047159879) (lf 981877086065737768) (lf 7047159879) (lf 7047159879)) (node (lf 15503777959) (lf 12819333180) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3440993) (lf 103359462211620) (lf 24740957921293)) (node (lf 129753983303820) (lf 131948912214051) (lf 1062977062656868432) (lf 129753983303820)) (node (lf 53331750412305) (lf 1080959575597416494) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 783715955024183312) (lf 129753781469226) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7084369458605781860368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1080977167783460942) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 801715505831755784) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 1008913530189774888) (lf 15838576720) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 927827290783072284) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 990866691188293640) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 7305739392490930634764) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 9003074038853966594068) (lf 4630814725)) (node (lf 128105521160359) (lf 1008913531397734458) (lf 9003002003250161090620) (lf 128105521160359)) (node (lf 1663051) (lf 7084387488397454164012) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 14967046232) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 3375473) (lf 127550328799268) (lf 11611021453)) (node (lf 1071961176664227982) (lf 1008926174237950042) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 8265123229802647207990) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 1062968266563772504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1761431) (lf 1008913528579162128) (lf 107764085456946) (lf 1761431)) (node (lf 35737953558569) (lf 963849490866536464) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 981902372551442516) (lf 8120901717) (lf 8120901717)) (node (lf 8389615731) (lf 9002893888271801679880) (lf 8389615731) (lf 8389615731))) (node (node (lf 270363) (lf 94568939421740) (lf 7231952437086679138354) (lf 270363)) (node (lf 516155) (lf 85770229448732) (lf 516155) (lf 516155)) (node (lf 876645) (lf 14966489108) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 846758097832935444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 12616957988) (lf 13355786375)) (node (lf 96218878664843) (lf 1008911880586788928) (lf 8117513256112264724548) (lf 96218878664843)) (node (lf 14832722061) (lf 981879282807242796) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234301610) (lf 1062954527366152242) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3187075) (lf 103365233573926) (lf 13892706443)) (node (lf 3825623077) (lf 131954482577520) (lf 3825623077) (lf 3825623077)) (node (lf 64327135158341) (lf 981886981670387770) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 7748299118475156291592) (lf 16846315731) (lf 16846315731))) (node (node (lf 101165137297544) (lf 864780749122306076) (lf 134152767569976) (lf 101165137297544)) (node (lf 94905178124558541550665770) (lf 1080943083728535568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 8855419057754612645974) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 9003056017858387312648) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 878304193596047406) (lf 8560262125584258891826) (lf 1564815)) (node (lf 140750441922748) (lf 819747496795750440) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1099000914557960212) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 108861583835156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885787659) (lf 3490133) (lf 972875381952888868) (lf 2885787659)) (node (lf 59926403964965) (lf 981897981551394894) (lf 8560262136579375169606) (lf 59926403964965)) (node (lf 61028197556295) (lf 1080958476891324460) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 1044942872669577284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731948684) (lf 94568939282476) (lf 9002857875967457067046) (lf 9731948684)) (node (lf 7852236837) (lf 7600815242275805528080) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400518164) (lf 8855401031261475225664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187077582389332) (lf 91268592222216) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698127515) (lf 89620667662364) (lf 134153572876356) (lf 14698127515)) (node (lf 1548349) (lf 8043555121041219354652) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 131949717815408) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 7231889365801174908940) (lf 2105595) (lf 2105595))) (node (node (lf 1466531) (lf 107214061666350) (lf 8707755016679445807160) (lf 1466531)) (node (lf 5839118407) (lf 927833887852838952) (lf 5839118407) (lf 5839118407)) (node (lf 16443613413) (lf 129749620613156) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 7231952420594004721684) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 9002839851673342902292) (lf 155659)) (node (lf 56628003282983) (lf 927841589735833654) (lf 1098979471933440056) (lf 56628003282983)) (node (lf 963883583311200390) (lf 1008898681950863400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798663) (lf 1099000915765919782) (lf 7986798663) (lf 7986798663))) (node (node (lf 10403029131) (lf 3359067) (lf 882806686598234148) (lf 10403029131)) (node (lf 59927477723173) (lf 113260637388878) (lf 990902974870585418) (lf 59927477723173)) (node (lf 113813078204559) (lf 837765193840148526) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 945864779774967878) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 117658683621443) (lf 8707908129171172032550) (lf 5570453523)) (node (lf 11363716797751540088852) (lf 756683910288834576) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 65426781003847) (lf 981890279936835648) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443654372) (lf 107761266884616) (lf 16443654372) (lf 16443654372))) (node (node (lf 14698373275) (lf 878301994170105896) (lf 127556637229126) (lf 14698373275)) (node (lf 4094124077) (lf 783712102706954268) (lf 4094124077) (lf 4094124077)) (node (lf 12839492372788973043740) (lf 74773166325768) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 103363488743436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 9002920916466635718676) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 864793393975787578) (lf 9002893916859104002108) (lf 22542605918217)) (node (lf 5436383241) (lf 1080956277868068904) (lf 5436383241) (lf 5436383241)) (node (lf 7584161833) (lf 13289119814) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321394720907) (lf 3162467) (lf 1098981670956531748) (lf 86321394720907)) (node (lf 61026049810471) (lf 10939760724) (lf 9003056058540317540434) (lf 61026049810471)) (node (lf 62128917192721) (lf 981880384600621102) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 120952453726271) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 864780748316999696) (lf 9002839863767970807850) (lf 10537312403)) (node (lf 135802102669479) (lf 8043645186436697161744) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 963883578008715342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 9002839845076273135624) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230797) (lf 107213659013160) (lf 120960775323736) (lf 121506572230797)) (node (lf 106115557187757) (lf 1008892084881096732) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 12818939916) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 8707709956493916209164) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1062940778772611108) (lf 13221601413)) (node (lf 127554691580040) (lf 102265521143866) (lf 8117459212916736180292) (lf 127554691580040)) (node (lf 12175328519691862294538) (lf 864785692092792876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960523) (lf 15571083368) (lf 7449960523) (lf 7449960523))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 990910671452045348) (lf 6346382602072256233604)) (node (lf 7718002739) (lf 119857707188314) (lf 7718002739) (lf 7718002739)) (node (lf 981902380672499858) (lf 8043645209526441345082) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1990771) (lf 1099008066416705644) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 89619862355984) (lf 129754318340146) (lf 14429905047)) (node (lf 8120639529) (lf 79173159387152) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 1008926169741606996) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 9002902895471056437256) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 981891932693938220) (lf 8117414167024857743410) (lf 778267)) (node (lf 1564855) (lf 774711500521963560) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 891794096455729172) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 972858889278357524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 14093533220) (lf 13356032135)) (node (lf 129205167055019) (lf 105561169854499) (lf 9003002007648207601732) (lf 129205167055019)) (node (lf 15906611341) (lf 8265105209906579554348) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930605) (lf 1044936275599810616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3506557) (lf 127554489745446) (lf 1187857)) (node (lf 7852236851) (lf 7084252365015470014480) (lf 7852236851) (lf 7852236851)) (node (lf 51133264076821) (lf 8265069192104676802624) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867123) (lf 9127100424) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118759605043336) (lf 107212853379100) (lf 120958896275516) (lf 118759605043336)) (node (lf 138001394393267) (lf 8043537106642709839900) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 1008923972597448790) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 828739301008506892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6509830173) (lf 95668451049518) (lf 846777890384609336) (lf 6509830173)) (node (lf 614467) (lf 837761895305265192) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 108858027065380) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 120956211920916) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 7305793440084505690132) (lf 1204357)) (node (lf 96218610196615) (lf 963870386754863158) (lf 8560262128882793775160) (lf 96218610196615)) (node (lf 5436399685) (lf 8265105207707556298792) (lf 5436399685) (lf 5436399685)) (node (lf 16577798375) (lf 990885382885965866) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3539291) (lf 945857082320945188) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 117653516222499) (lf 1044950569250865232) (lf 11068532865973856059404)) (node (lf 1071978770998050958) (lf 864786794020339758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449927759) (lf 1044943972181205062) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 10939760707) (lf 107763548586026) (lf 14161191059)) (node (lf 31339772796967) (lf 7600833256674315042832) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 1008911877969543232) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147479) (lf 118756383326216) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 927848736896958504) (lf 118760812511306) (lf 51129237020685)) (node (lf 68723570860077) (lf 837755300919853084) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853149) (lf 891787499385962504) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 9395896332) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 1098959680724140052) (lf 2483101701)) (node (lf 57727112241161) (lf 102265520816186) (lf 9002902924058358759484) (lf 57727112241161)) (node (lf 7047159889) (lf 7084369473998944649260) (lf 7047159889) (lf 7047159889)) (node (lf 132506789388457) (lf 1564752) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 3342691) (lf 1062957271447273508) (lf 10537246859)) (node (lf 96218744414351) (lf 1008923975214694486) (lf 8707908156658962727000) (lf 96218744414351)) (node (lf 63228026200147) (lf 864791192066850870) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577312605488510992464) (lf 1004421478253002834) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691175955) (lf 89619862028304) (lf 9002857878166480322602) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 864770301614358544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 981897976786665550) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 8560136001704948105224) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719730837) (lf 878301994438541356) (lf 127558113624156) (lf 121508719730837)) (node (lf 864795044787617948) (lf 8265123215508996046876) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106390194929471084095537184) (lf 1004418175020449804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 8117540246923703418892) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 846770192460890148) (lf 4764803079)) (node (lf 1400875) (lf 105564055699520) (lf 9002920942854914785348) (lf 1400875)) (node (lf 15772377291) (lf 864785694777147436) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 16376127604) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3375481) (lf 1062970465587003428) (lf 5301739535)) (node (lf 133603213598867) (lf 123156242038880) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076883) (lf 864793391358541882) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 7305541231908302716936) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416376969) (lf 774708756574732316) (lf 108863999754296) (lf 12416376969)) (node (lf 12416639145) (lf 8855419019271705673744) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1080987063388209236) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 1098953083654373384) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1080971124496269356) (lf 891810588123512882) (lf 1269911)) (node (lf 11806492703664705601592) (lf 8855211866882985787432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 105013293219860) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 91269397528596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061023700435124228) (lf 3260753) (lf 15838576676) (lf 9740061023700435124228)) (node (lf 8633913991695816810658) (lf 105564056027200) (lf 972886377069412422) (lf 8633913991695816810658)) (node (lf 129757137682572) (lf 8265123224305089069100) (lf 129757137682572) (lf 129757137682572)) (node (lf 13429788193594314407980) (lf 122608163618876) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035389073414974177288) (lf 3408255) (lf 6936804525309719674918) (lf 10035389073414974177288)) (node (lf 4094107685) (lf 8043483056850111528976) (lf 4094107685) (lf 4094107685)) (node (lf 64327672045637) (lf 981890277923520576) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 891787497707962376) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 108864805060676) (lf 6107144219)) (node (lf 102816351084699) (lf 756690507627036700) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1008926171352268890) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 76971182948364) (lf 1056863) (lf 1056863))) (node (node (lf 1335331) (lf 1008901984982138926) (lf 9002857885863061717048) (lf 1335331)) (node (lf 1663171) (lf 864783493069537320) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 14965932068) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 6936777493816350752788) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 7969876226739257507860) (lf 1204359)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 8707854095871248138296) (lf 100617059360903)) (node (lf 5973352519) (lf 8265123222106065813544) (lf 5973352519) (lf 5973352519)) (node (lf 16040911015) (lf 12819251250) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3318163) (lf 1062950674377408548) (lf 1155085)) (node (lf 130304812884109) (lf 119859854393428) (lf 1062968266563715152) (lf 130304812884109)) (node (lf 7583965263) (lf 963865983540953134) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 945866978798223434) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 878294295977984016) (lf 118758665027626) (lf 14161240211)) (node (lf 65424633159703) (lf 774698308798349328) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 963883575726997582) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 134149546344456) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 981877088682983464) (lf 14496235600) (lf 85837127663781805736280084)) (node (lf 8389140541) (lf 8855301932278463594524) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 122604673957896) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 127552744914956) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 9002983966861419020308) (lf 4630618117)) (node (lf 57728185999369) (lf 981886984287633466) (lf 1098981670956695612) (lf 57728185999369)) (node (lf 12101532535098593296452) (lf 8855256905078282829868) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 128108541542568) (lf 14966997074) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731940485) (lf 3309933) (lf 1062958370958917668) (lf 9731940485)) (node (lf 855780147877691534) (lf 117660831383638) (lf 9003074085033454960744) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 1080963973643927606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 1099000918718709842) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 981874338628845584) (lf 9003001993354556440618) (lf 1237139)) (node (lf 4362543159) (lf 8855364976076177129488) (lf 4362543159) (lf 4362543159)) (node (lf 8120901719) (lf 1080977168320561230) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 7969876220142187741192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282651873428) (lf 878307491996762156) (lf 134155988795496) (lf 990895282651873428)) (node (lf 103916332482716) (lf 1008892086760243228) (lf 103916332482716) (lf 103916332482716)) (node (lf 123709958095064) (lf 81370236092436) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162371) (lf 747678904554389524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 990885382684229668) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 981890282822516800) (lf 1044942872669454404) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 927836089292013612) (lf 15906463941) (lf 15906463941)) (node (lf 16846250187) (lf 1004413779524010034) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3473785) (lf 6936741474914936373286) (lf 11745239183)) (node (lf 1089973376418857106) (lf 131952335061104) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 8855401027962940342330) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 6789068426640514777096) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563844233) (lf 878301993364799516) (lf 120958627840056) (lf 14563844233)) (node (lf 33539064487979) (lf 1008885489422041104) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825607806998102042) (lf 131949717749844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329366077) (lf 9002983960264349253640) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 107213927448620) (lf 972875381953134642) (lf 1237135)) (node (lf 141300197728441) (lf 783718699776720936) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 972858889748545556) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 101165002326036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342520453) (lf 3293523) (lf 882803388063301668) (lf 11342520453)) (node (lf 1417261) (lf 963883580894396494) (lf 7969939304621831503942) (lf 1417261)) (node (lf 44535523139655) (lf 1008900882584829996) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 945863680263340100) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 3539327) (lf 9002839861568947552294) (lf 79724190736521)) (node (lf 7852204069) (lf 702640715028725776) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400632900) (lf 105561438453824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131093) (lf 990866690986508296) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 120959433146436) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 7600833263271384809500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1080987063925211232) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007679) (lf 8560036924712169029644) (lf 1007679) (lf 1007679))) (node (node (lf 417827) (lf 95668451344430) (lf 9002893914660080746552) (lf 417827)) (node (lf 15369543813) (lf 8855301938875533361192) (lf 15369543813) (lf 15369543813)) (node (lf 15906709733) (lf 122610042732580) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 7969795161945964691476) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 7748524305053594992660) (lf 1335435)) (node (lf 8486322021408760414342) (lf 100066497855542) (lf 9003074058645175894072) (lf 8486322021408760414342)) (node (lf 5973270537) (lf 8855446054063609479208) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266164902) (lf 12617244732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 972880879511109668) (lf 9887652990688889487364)) (node (lf 1062952877763674252) (lf 131952334995540) (lf 1099005860212703312) (lf 1062952877763674252)) (node (lf 62127843434513) (lf 95665565368366) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 1062972121162809418) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946329107) (lf 819744752043212816) (lf 134151828045866) (lf 1946329107)) (node (lf 101717107957927) (lf 819734305072136208) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 113257751412814) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7969795155348894924808) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 1080956280485314600) (lf 16375513168) (lf 86322065875085)) (node (lf 4094009373) (lf 8265069172313467502620) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1044909887320743944) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 7969822179145682452492) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 11140382756) (lf 9463472261)) (node (lf 128104447402121) (lf 1080966176089964602) (lf 9003056046445689634876) (lf 128104447402121)) (node (lf 58829979639883) (lf 837764094328520748) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 14765514844) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3408241) (lf 129749620490276) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1008926176385433690) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 981884782647132214) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124990184) (lf 1062972122102333528) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12282159251) (lf 1080953530431176720) (lf 11946033202) (lf 12282159251)) (node (lf 66524816023607) (lf 981863889644453904) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1008923970718318676) (lf 8120967257) (lf 8120967257)) (node (lf 8389615723) (lf 891787498379329544) (lf 8389615723) (lf 8389615723))) (node (node (lf 270359) (lf 107213927120940) (lf 828760193340211250) (lf 270359)) (node (lf 516151) (lf 6715389554328785485864) (lf 516151) (lf 516151)) (node (lf 876647) (lf 860285395295158292) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 882786895388770324) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 13153894436) (lf 11208351879)) (node (lf 129204361732267) (lf 1008911876090257472) (lf 9002956971651933814852) (lf 129204361732267)) (node (lf 15906463885) (lf 1008900880974118956) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 882806688410271800) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3375485) (lf 107763280150566) (lf 11745222791)) (node (lf 3825623061) (lf 10939760760) (lf 3825623061) (lf 3825623061)) (node (lf 46734814781461) (lf 1008908579434659898) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 7969660047360073564168) (lf 16846315699) (lf 16846315699))) (node (node (lf 118757323341960) (lf 878307490923020316) (lf 107764756545596) (lf 118757323341960)) (node (lf 94905178124558541550665754) (lf 79173159682064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 981902374564741206) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 666609713080860684) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826959) (lf 864786796906020910) (lf 9002983983354093436978) (lf 1826959)) (node (lf 140750441922744) (lf 8264961092519480180776) (lf 140750441922744) (lf 140750441922744)) (node (lf 1597603) (lf 122606686879780) (lf 1597603) (lf 1597603)) (node (lf 3227925) (lf 111060607123476) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033271307) (lf 3408215) (lf 990889780730806308) (lf 5033271307)) (node (lf 33538124898317) (lf 1008919577168183374) (lf 9002983994349209714758) (lf 33538124898317)) (node (lf 61028197556239) (lf 94566322470956) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177901) (lf 1099000917779185732) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731948680) (lf 102265520676922) (lf 7969885243834116915238) (lf 9731948680)) (node (lf 7852236821) (lf 756683907872915472) (lf 7852236821) (lf 7852236821)) (node (lf 1761367) (lf 963875881427320896) (lf 1761367) (lf 1761367)) (node (lf 16443654372) (lf 93467615510536) (lf 16443654372) (lf 16443654372))) (node (node (lf 12550627475) (lf 107212853706780) (lf 111063962566726) (lf 12550627475)) (node (lf 4362575931) (lf 8264916049926136627228) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 118760074371160) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 7305676342096147333132) (lf 2105591) (lf 2105591))) (node (node (lf 3020234789) (lf 837769597188259894) (lf 9002902921859335503928) (lf 3020234789)) (node (lf 127008023109831) (lf 8265069178910537269288) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 129757338239012) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 828743700665794580) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 846758099175309332) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 927848737836482614) (lf 7969939296925250109496) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 1080956277062533160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798631) (lf 12819185706) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3391835) (lf 891813885987192868) (lf 11476770955)) (node (lf 59926403915789) (lf 113262784872526) (lf 1098989367538090058) (lf 59926403915789)) (node (lf 131405532684431) (lf 837765196524503086) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 972886377539240006) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 119857706909763) (lf 9003056034351061729318) (lf 10134659219)) (node (lf 11363716799950563344404) (lf 756683910557270032) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 65426781003799) (lf 981890280205271104) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007268) (lf 108860778528776) (lf 2007268) (lf 2007268))) (node (node (lf 8043618171440365453450) (lf 837761900606865448) (lf 129755660517446) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 7084387479601361141788) (lf 4094124061) (lf 4094124061)) (node (lf 12839492374438441811996) (lf 12818907144) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056431) (lf 107761535320076) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3424567) (lf 945837291111841812) (lf 1089541)) (node (lf 57727112241189) (lf 878307492936286266) (lf 891816085681651772) (lf 57727112241189)) (node (lf 7047159877) (lf 92367299215400) (lf 7047159877) (lf 7047159877)) (node (lf 8121032745) (lf 14966898758) (lf 8121032745) (lf 8121032745))) (node (node (lf 95117487743115) (lf 3228003) (lf 891820483057057828) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 13087244372) (lf 8560280160873489334360) (lf 11142112669538808283150)) (node (lf 12396716473473078771728) (lf 864791189650931766) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 127556167467088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312389) (lf 878307490117713936) (lf 846770193803214890) (lf 10537312389)) (node (lf 135801968418983) (lf 8265006115321614434320) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 963883578277150798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 7231970428395444469768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730843) (lf 783720904101576748) (lf 127557845188696) (lf 121508719730843)) (node (lf 106115557187741) (lf 1080949679992766492) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555800657) (lf 1004400582834143244) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969249) (lf 8707745985290935238668) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 1098969576328445988) (lf 13221666949)) (node (lf 1044936279962468488) (lf 107214866972730) (lf 8560181070686570725444) (lf 1044936279962468488)) (node (lf 14698537163) (lf 8265006130714777223212) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 15839256684) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3539313) (lf 1044953867785797668) (lf 1171471)) (node (lf 102816619585683) (lf 119859854671962) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089988771729391762) (lf 8265006138411358617658) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 5460866824533992112136) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659209) (lf 107212048400400) (lf 134152364916786) (lf 10134659209)) (node (lf 66524816023593) (lf 8265105194513416765456) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278171) (lf 1080983764853276756) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 972852292208951304) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 1008900885470511148) (lf 9002857882564526833714) (lf 188431)) (node (lf 1564847) (lf 7895981175048344272936) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1004411578487455764) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 990873288056274964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 14496235556) (lf 7305658333200028598407)) (node (lf 129204361715851) (lf 105564055994432) (lf 9003056050843736145988) (lf 129204361715851)) (node (lf 129757137682628) (lf 8855401020266358947884) (lf 129757137682628) (lf 129757137682628)) (node (lf 68726792429613) (lf 1099000916973879352) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361882121) (lf 3539325) (lf 134151559610406) (lf 44531361882121)) (node (lf 3422855189) (lf 7600761199080276983824) (lf 3422855189) (lf 3422855189)) (node (lf 64327403610181) (lf 8855365002464456196160) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121131123) (lf 801715503818375176) (lf 8121131123) (lf 8121131123))) (node (node (lf 1269787) (lf 963859940924637212) (lf 127555966140476) (lf 1269787)) (node (lf 103916399583387) (lf 8264898035527627112476) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 1080981566367072342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 846753699786424332) (lf 1056891) (lf 1056891))) (node (node (lf 4362346513) (lf 107214061338670) (lf 7969840217733447778360) (lf 4362346513)) (node (lf 680003) (lf 8264979106917989695528) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 122608834625572) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 127553281785876) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 7453367392674450538516) (lf 1335429)) (node (lf 127005338443943) (lf 963877534855512118) (lf 8707836081472738623544) (lf 127005338443943)) (node (lf 5973270597) (lf 8855401018067335692328) (lf 5973270597) (lf 5973270597)) (node (lf 15638257863) (lf 1044928579018416170) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3244381) (lf 972878680487821348) (lf 11476885643)) (node (lf 103915460059277) (lf 117658683621460) (lf 1098993765584617552) (lf 103915460059277)) (node (lf 1071978770998018190) (lf 864786794288775214) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 1062958370959122502) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 734172510832263184) (lf 108863060230186) (lf 12013723795)) (node (lf 30239992635415) (lf 774698306382430224) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1080969471739166784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 120955406614536) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 92369916166184) (lf 120959835799626) (lf 51131384569877)) (node (lf 68723570860061) (lf 7600923335263932383260) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304989) (lf 1004411577682149384) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 115458116829196) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 7969939277134040809492) (lf 4630585349)) (node (lf 31338833158153) (lf 107214866645050) (lf 8707773033276978577468) (lf 31338833158153)) (node (lf 5973352457) (lf 7600878308063751618604) (lf 5973352457) (lf 5973352457)) (node (lf 131957033582820) (lf 778320) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11610988683) (lf 3211625) (lf 1098986069003108388) (lf 11610988683)) (node (lf 131403384971431) (lf 1008923977362178134) (lf 9003056061838852423768) (lf 131403384971431)) (node (lf 50033483997203) (lf 864791192335286326) (lf 50033483997203) (lf 50033483997203)) (node (lf 13577380161132323242064) (lf 990907373118521426) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5838659603) (lf 107212048072720) (lf 8707746001783609655338) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 927820693713305616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 8855446074954330406990) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 7305793433487435923464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 837764099630121004) (lf 129757136912476) (lf 121508719730829)) (node (lf 105565801365676) (lf 8855419025868775440412) (lf 105565801365676) (lf 105565801365676)) (node (lf 106390194929471084095471648) (lf 972854491702034444) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 8560262104693537964044) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 882798990016725028) (lf 2617434119)) (node (lf 32438747504683) (lf 107215269298240) (lf 945863679390908484) (lf 32438747504683)) (node (lf 14698504331) (lf 927836086876094508) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 16375513183) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3408249) (lf 1098999263142838308) (lf 5301985295)) (node (lf 837769598262853778) (lf 123158389522528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369477) (lf 1008908577555513402) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 666607514057605128) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563860617) (lf 878296495806578716) (lf 12348686392) (lf 14563860617)) (node (lf 12953526441) (lf 981863891657768976) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961290) (lf 123153356161108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1130536563082215610) (lf 8117513223126915891208) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1269903) (lf 94568939716652) (lf 7969885250431186681906) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 774711502937882664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 122605479264276) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 8560036929110215540756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9731907719) (lf 3162451) (lf 16375513124) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 107215269625920) (lf 990900775847329862) (lf 8633859947400709554314)) (node (lf 1062970471896088716) (lf 8855419034664868462636) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788191944845590572) (lf 1004418178241675324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389081661512728588) (lf 3441023) (lf 7453313359374526644262) (lf 10035389081661512728588)) (node (lf 4094107669) (lf 8264843985735028801552) (lf 4094107669) (lf 4094107669)) (node (lf 51132995510293) (lf 1008911876090396736) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 909801896485879816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959644179) (lf 1008895937198424092) (lf 13153992772) (lf 3959644179)) (node (lf 138001260109979) (lf 6420241642551826022428) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1008926171620704346) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 990868890009763852) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 1008913530592428078) (lf 882806687403638840) (lf 303139)) (node (lf 1728707) (lf 7896071247040891846696) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 115455096930340) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 7231925398996240449556) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 8117450179329202356244) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 9003002001051137835064) (lf 6715398561535624495238)) (node (lf 7047094343) (lf 8855419032465845207080) (lf 7047094343) (lf 7047094343)) (node (lf 16577781959) (lf 12819300408) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 3375457) (lf 1098979471933243428) (lf 15944059559947)) (node (lf 103365704237196) (lf 123156241842260) (lf 1098997064119550032) (lf 103365704237196)) (node (lf 5436465169) (lf 981880382318870574) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 972888576562495562) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 120957688315946) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 774698309066784784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 981897974504915022) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 6789203534629336137736) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 981891932425502760) (lf 14764703824) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 864776898415689756) (lf 35738221912093) (lf 35738221912093)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 129751768203276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 9003001981259928535060) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 981891933633462330) (lf 9002956967253887303740) (lf 10920940896786378440712)) (node (lf 12101532530699875680264) (lf 819749698234925100) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 131957033582760) (lf 14497079384) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 95118293082253) (lf 3342701) (lf 1098987168514752548) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 117658683932758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020455122562727954) (lf 100063611879478) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 990910671653404760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237127) (lf 981891930814890000) (lf 101167015591986) (lf 1237127)) (node (lf 3825655849) (lf 927820696129224720) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 1080977168588996686) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955257345633878072) (lf 8117450172732132589576) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990895282651873420) (lf 927836092177694764) (lf 134156257230956) (lf 990895282651873420)) (node (lf 105565801250972) (lf 1080949680529866780) (lf 105565801250972) (lf 105565801250972)) (node (lf 140752589668572) (lf 122605478903828) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 9932406804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 11945787428) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 981891934036115520) (lf 1098986069003206724) (lf 90068884532266470469812234)) (node (lf 13624713357) (lf 927836089560449068) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 1004418177570586674) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3506553) (lf 97867675353126) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 131954482544752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 8265123232001670463546) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 7231790284410349322248) (lf 16577880275) (lf 16577880275))) (node (node (lf 14564139157) (lf 837759151358033948) (lf 127555697705016) (lf 14564139157)) (node (lf 32439015923739) (lf 1008885489690476560) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 8322482260) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 8560280116893024223240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 819750800632234030) (lf 1044932977064804402) (lf 1564823)) (node (lf 106115624304824) (lf 7084369471799921393704) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 1044916484390510612) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 103364025614356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11342585993) (lf 3391829) (lf 891810587452260388) (lf 11342585993)) (node (lf 33538124898341) (lf 963883583041880142) (lf 9002956972751445442630) (lf 33538124898341)) (node (lf 61028331806795) (lf 1008900882853265452) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726061) (lf 1004418178778546244) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724123619464) (lf 89619861889040) (lf 8117414160427787976742) (lf 79724123619464)) (node (lf 7852204053) (lf 6346436645261274316816) (lf 7852204053) (lf 7852204053)) (node (lf 102762089264516544363790356) (lf 8043744292016778559552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 1044909887320260616) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361547) (lf 89620667629596) (lf 127556503011396) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 774704903452196892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 1080987064193646688) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 93467883945996) (lf 974959) (lf 974959))) (node (node (lf 1368227) (lf 107214061633582) (lf 7969885253729721565240) (lf 1368227)) (node (lf 125357547602052) (lf 864783495485456424) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443580645) (lf 120952655151140) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 8560090972305744085012) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 7969885233938512265236) (lf 1597579)) (node (lf 8486322024707295297670) (lf 107214598504502) (lf 7305793462074738245692) (lf 8486322024707295297670)) (node (lf 7047012361) (lf 1008898683561574440) (lf 7047012361) (lf 7047012361)) (node (lf 1908841) (lf 13154902084) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 990895278289027108) (lf 9887652997286160605194)) (node (lf 129754989961356) (lf 131954482479188) (lf 8117540285406610391122) (lf 129754989961356)) (node (lf 7584096337) (lf 95665833803822) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 1099000918181838922) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946329093) (lf 878301992559493136) (lf 6936777505910978658346) (lf 1946329093)) (node (lf 101717107957911) (lf 7600923328666862616592) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 113258019848270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 8560090965708674318344) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186389) (lf 1080971124227833896) (lf 120960372670546) (lf 103914386186389)) (node (lf 8389107757) (lf 8855364982673246896156) (lf 8389107757) (lf 8389107757)) (node (lf 1827035) (lf 1062924286098661384) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 8560117989505461846028) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 801731996492808228) (lf 10000343173)) (node (lf 128105521160329) (lf 1080971125435793466) (lf 891820483728162884) (lf 128105521160329)) (node (lf 50033081278475) (lf 8855274919476792344620) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 14967079004) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246853) (lf 3441009) (lf 134148203872292) (lf 10537246853)) (node (lf 1466419) (lf 1080983768276009050) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1008906380142968886) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 1099000919121363032) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 118759201898546) (lf 14429642899)) (node (lf 66524279136297) (lf 1008885487811330064) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272279) (lf 1080981565829988436) (lf 15101272279) (lf 15101272279)) (node (lf 8389615707) (lf 7748524298456525225992) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 963864889196724268) (lf 8117396152626348228658) (lf 270351)) (node (lf 516143) (lf 6862963506918730334248) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 860288693830090772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 891794094777729044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13288128548) (lf 13355835527)) (node (lf 102815948431499) (lf 1008913531800387648) (lf 8117540277710028996676) (lf 102815948431499)) (node (lf 15906611397) (lf 1080958476085788716) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930667) (lf 1004411580903374904) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706439) (lf 3391869) (lf 11140726822) (lf 13892706439)) (node (lf 7852204083) (lf 13087244408) (lf 7852204083) (lf 7852204083)) (node (lf 64327135158293) (lf 1080966173472718906) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 8117233999950018412552) (lf 16309182643) (lf 16309182643))) (node (node (lf 118759605059732) (lf 927831143905607708) (lf 108864268189756) (lf 118759605059732)) (node (lf 94905178124558541550600218) (lf 6346436651858344083484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 981902374833176662) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 81373255860236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581216882830) (lf 878307492130979886) (lf 9003001997752602951730) (lf 999903581216882830)) (node (lf 1597507) (lf 8855256902879259574312) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1564708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 9932767252) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885902347) (lf 3424599) (lf 1044932977064558628) (lf 2885902347)) (node (lf 59927477723179) (lf 1008919579315667022) (lf 8560280150977884684358) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 7084369475098456277038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 909835982755938374) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731932296) (lf 105564055560256) (lf 972868784883367974) (lf 9731932296)) (node (lf 7852040213) (lf 7895963147455695224848) (lf 7852040213) (lf 7852040213)) (node (lf 48934106587207) (lf 963875881695756352) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443654372) (lf 97865662087176) (lf 16443654372) (lf 16443654372))) (node (node (lf 14698111123) (lf 774711505823563816) (lf 13288210502) (lf 14698111123)) (node (lf 35738222026797) (lf 8855211860285916020764) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 630578720997998600) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 765688907835981836) (lf 2105583) (lf 2105583))) (node (node (lf 88255274378863047984037892) (lf 878304194132918326) (lf 8560199078488010473528) (lf 88255274378863047984037892)) (node (lf 118211393151111) (lf 8855364989270316662824) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 7748461254658811691028) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404a817d02f09be136c80a502fa05e13cc92c44c787de131a9eec3c701aa4c0a9edc16b03294f660c180d103bd4f5e3d18599279e12ac442888711d6238444b887d101a06f428753d58bea18d29e9c7a30a7215f49df93d183ca228c0ca87eb908e1faa9d9c1eb27654f3e0b98743095615429e6c5390a5e33e22d8c5950b610fde02083f6a79716842ce8540a793184431a53c78d261a442ef53c5878a04e419453c382ea00929e0c89b11a3234c46853bf8b2a07942be85aca77b33c467d84ab1a054eee3088630a77340dc93284dd2545131e36f84c6a46f05dc05581b0a44b402c91b84dd24494ede8bd8feb09ba468a263c117098d4ed62bb857d1ad94ece2ca87ab0b5a4d045f053b187da19642ef53af8b9e006410e437587860dd29d6c1cd02b54eae321807b0b7e09544568811907220429d4c10d09914e9e02c821ca74b167c2d084c2a747186430a8794a7430a247b1539f87de0434263539d87de131a3e3c8950f8d4e6e09c832ea7330fac3078406a72f46248c8847523394e56925924d08ea495a97cc1f70c22086240ad2f910291b2e06582aa8c0f181c36583110b7e08243e288ac86ef0f0c1bb539382f206da9c8c659012609c29c7c7990de21d7a9c6c0b701f50aee1e382ba87af0f041eb538b9eee3e1413f8f96a7130adc34fc69f0d36177a9c3c1f300f6095a930d38724c2107c921480b8502202a9c3c42b082649ea1eec7b107b922ce32181f300f622cc12b92f50f914e1678080e71f054e0e3cd875ea70304ec29152f187ca191c9789378a6ff00d49bb537d839a05729bdc3c30da21b541b9537983e6020412b53778bd60fca405c5eb0c860f840f9807b006a095c40583f2909f22544274f59839a058a7a7c5fb0dfd1f8641c87e08f131e243bd858f0b6d3cde7a78f5909b63cda9bad37509e213647a853759e9e137c7ac53738b9617343a752db8c364b6a9b8c1210329203629c85ac891b167406b848c8fab0f043d883d8825b12940f487a70b2a1a2c1df80cb06a6225c44e88eb11861fb440a88e90faa23049b682ab01de03c435786b1049a180c025807b0052190c2f18257101e203444a88cb0f82229c40180070b7e0824096871103961de40b3873906ed4dbe3d883daa6db1a2c1df80cb05514dae46f88e111794da606a80fa87a31e741dc81eb07320f429b3c68b0cca1aba9b2c79f079d4d8e2ca87a7094a16ba459c07b116522be2f488aea6c31ec42dc535f810209529aec0d701f1437682e822521b94d6e08b84ca86370ef418d533f87724cfa165c025027a0b2c19653598b424b8c012817503bd4d5e41d935591d620529a9cfb7044a3f329a8c899269f23843f2534d8276058a9a5c0d501f94d2683190df044a3c2a10dc1f704354b6e0fb92daa68f0f041ee534582da154a9a1c68b0d614c062d180e126014d06421889f9142227a99fc1eb07a54cf6021810700494cee09c834b02c54ce63a1817306b94cde1e1874b0d221e5299ac6df022e0b4a999c0d501ed4ca62df93290cdd4cc634b86bea65f4c543fc532d846607fa459c02901ce02723ddc7bb116619aa995c5bf265322c446d88a4a64f0a1c992c6a92647190433553218c860a04335531f818a06740ef531d86ce077a98dc66f1097212c98ac8cb1165202e98a880aa63322c433553178e3e05141965313810a4c4a98ac8db10914c4e0419311828e077a987c5ef007213cc1f9530d8d6e1ad43ca530b8dba1d3416a53098e3e051429147df91721f7a983c0a110af215c46d87c8a60b1a5435f53038d2e0aea338c087018916e62ce85b88cdb184411d832300c208722ddc6710b7619b2361c14903bd1af635e877f0d850426320866e820f042408381dea6031a8424652ff878e0ae297ec5a30d421242966c1fb259920162d1848c8f8b1f1440252fb8ef21ac447492f991d622ea97bc8db10ad4bd646d880a915f1d5433748738276077a3dfc7bf10e51ede3db88aea5e721644658870a5e3110c3e1c7c3101d4bbe42b88db116121762fb85f9215d0ad61e382b48f871f0c42e480191b62002976c3e907ed4bae0868128a5d303cc973c89d25cb230c3ea52e3827e050c012413d828204f401252e1826e04d401243db87820f6a96fc0cb01e14b7635f85f50d814b6e032821ca5b3167c223848ca5af0e9c1ed4cad905a23ac46e4be187720f42383c10b05a51c0638385c50e012f5e5eb8343066a0d045f04bd797ae32b419b8bf697af0ce41a28bd6a5ab3ddc143911aa5a73d8c836828120914b461438f98a59f31141c28cc2a59b042c36a82d2a59704e40b151c38f021dfc1f583ed092146f68e192cb237a0b9490252cb85e20b648ec51c3a386479416f9234a593073c0db52c7a42e0bec84852c3882210ac2138f4083ff07bc0ff508383ee1734164821ea0e341c484192c3214a0b6c8e35071a0e20bc416c82ed21014b0696082f105da41ba962c7830ef605e41ba52c385be0bd483951c1a0b60ba489c5083a10641c68e082e505f641c28e0d09705c24702960d05905f6456a841d08323720ba48f652bf8f061e0495ec05d00c2077a0b0c34d027205827aecf5d0a7214bc6ac4f5d9ada14ac6ae4ec7808604a2015c02b1d8e00a40168f5c9d8f00ac76780331d8d00ae0158031006e3b2295dc28904fe3dda95cc27f050a412295bc1eb079d) (ReplayFast.packedGroup 6 0x5cc2a9548384e60a6aa40c1d502b951fe02c821aa8fb1a5406b930501f61174402547ba81a16baa3cc611043551de3078488a83f1a5406b86c125ba507c247547582f615a2a39c68908fd51c603580f0a8df073c07c546d82da15e4a35c73f0aa551a641c88e4a8cf4cbc337544f83ca513aa32c447260150ce3a088ef0d16093c45d9355105a50cc1545463817203eaa30c8c50d61517e0ac9346a8bb111ca2dc1850e9a15a2359c0bb01f51ab6359876b0d5951663d48be0a8af035c07d54558fae210aa29c0d525fd51463d58be0a89f4d8c9a8d351032d513606a9426a8971eaca238be0a893059409c8350a88f4d042d75445819a11faa21d2e501e1510606b93e4a87f17dc31a543d91821ac2a1dc0bb08e150e6344943787f61202463c845118d50d6a1485b0a867070c1af543180ae01e2a17c1590b7150b60b6873f09561542a15c5af2853227c46254278d2e4bfaa12c6a125fd508e34782aaa84317e4a0fc60f0c69507680993b6a837056407f541981e24f643585417a5ca1f9aa0ac7bf1099504e1d282d4a8231cfc2a8536ba6d61d82a07c1d502c550363b0940b91922262a04d363280f4b9c0785405845a41aa1eec3c107b920462c785b68fe3213c3f847f390221fca405d1592212452c4058f82a80722a444b405780aa015c0ef5401800e1fc29ffc5f50c614ba625292e926c54ff60e588aca7cf03bc35793d98fb2231a9ebc695091d4f3e34a86b8a757033407853a189b63f629cdc67d26614e2646086aea6ef1a5c15b5367906e228a9b2c1170dbe0b529afc009002a04a29a2c75f0bd21d82096c3c302590ace1e382b2a63f010c98f52f183e64eaa165c3c505950ae60fb82b8a56f1c349eb48f5878a4e6a303c1f10c0d23ce1e3938891e307dc9f3480d8f462032477c79b26cd23ae2cf93d891c3165c9e748b3850222ca46fc08125e1236e14293a08d970efc36548d387724d92465c3e126ed230e323935e91431ebc35f48958b2e4d121e9c3b907a50aa61df82a884af07cc12b425583e60952445c1e725bd16be2ca85ae841307c4104420783e2081a155c3bf05550a9e1df82a688870f942214319877a0c6218bc3bd062d0d6e1dd835a908f0ee495b43cf87720f3a1e6c3b907990f2e1dc83ca87e70f841f944b587ce12d2259c3e7096512e61f384b88aa7165c2a9447f8b3611fa2a7c5970a9d1fb642387ec908b211c4224837908e20da415c84710552076423881c8fb3211c3ec41cb9142072a43dc8a110f51fa645087e890d3228443448399142222a3ebc8a10fad1ffe41c87fe8f9f20e43e74007912a001a449c89511251f3644a87cc90eb225443a48c191862302433c8c310cd215646188549033230c40c48099186202243cc8d310f12086469882090ff234c43f485391a6214a464c8e111bd221e470888690ef238443b482f91c220ba409c8e1102522a647588a88f8323ac3e0488591d62212430c8eb10c120b6475882c904723ac41148b991722322448c8b91121223e465888e90b3232c42c47cb91961f2a452c8db11491ed646d87b490df236c437477991e21de2476c8f50ef123a64768778915b23cc3bc48ab91de1de2454c8e90ef116fe45485be914f229c2df48a5914a16fa3f9c8ad0b7d1fc645585be83971fc40e547ef8fde072a3f6c7f303951f063f681ca800f1f0400347bd8f7a001a3dcc7b9000d1ed63da80068fcb07942ca85af113223843f2816b032a237c3a0875f112e23ac41682eb06bb0eec1ae435f87760d7a2aac5970aa915462cb85508a171664285450f8b32143a286c5990a1914462cc85108903166c240444587ca1112220c3e5088112de1f384b68b5b16542d645a98b2a16a22d5c5950b554f7e0f593de87ef0fa41fb53a783ee4e9a9c0c5a127014ec60fc93b0a7530fbc9d4536383d24d8a99fc7ab267d4de63239378a6b71b7c9ad530f87c24c3a985c1fb26154ce61dd9338a6070f1c98153fb8bf24bb215bc3c7056d0af61e382bc8923168c248426b83f209aa137c1f904dd09b60fc826c8ac7167c2b1445187da1142383c1fb0e0d122e2d1848a8913168c244448f8b46123a195c3c506550cbe1e2832e86630f1419844c387de130a1bcc3c306f10dce1e1837286e30f0c1b8421d83ee087210cc1f70431087e0fb821e84e307e413842cf83f60b3a169c1fb05a5132e1f784ca898b0fbc262421783ee085a204c3eb0811149e2d085268a4b168429245238b42148a194c3c506510cb61e2832ca5af0f0c96b42d783f60b5a168c1fb05a10b560fd82d484e707e4139440b87d6102a203c3eb080d100e1f58402880b0fac20244c987de132228fc5a10a3d14862d0852087b30f041ec53e58d2a4b622b5c59f0ad5159e2cf85668acb167c2b245698b3e15a22dac59d0b6916ce2ce85b28b6f16742db53af87d64f929d2c3ef27494e460fc93908bbb17749d753098b424c2299ac1fb26694c5e1e293168cdb07dc33653f98bee1bfa9fbc6970d814fd607e93f380ba086a15cc217043a185415c53f1833e077a9f7c5cd0dfd201e469880691072284441482791a6209a9f6c05d03bd4fae34b86baa7d305e40d853e780ba4f8c10d42b38f2a0acc0ef53e580ca186c20553e381ba036401253e18b9e006410d53df8b2a1eac2d6502f9fca45940c58f92a02740bc26884eb09ce)) (q (ReplayFast.packedGroup 6 0x17e41fb5631878a0f1cb17c059042d58b634586aeac570e54469562987761d0445456278f5252560f39494ac4b17342039620ac4707e40fb82b6ac4312fc29354fd8dba53f2b0fc7410ec158767fe920505fe422aaa2c02527c65512b0dc1e1032d586609d85b30efa1492b0bc70d0a6a1cb2b0ac68b09461ac2b09c7ad0b71584632e86beac1f07342b55501819e5402b06c13b02b9582e3be878b0d7558262b8873f0f3a0794a7383a12ae9561e0f480cd2b0e16c2b03c0b9036d58160c2874d0acd55de3ce9576ac0703440698024ac0305dc0ba951180e65442affd45507a557f60b5874106b957ee38e8330abf31e742b885aeabef1eacaf855f587560f6a95fc77f257e0aeaaf9c1e90936547aaf8c1e9094216c2a71c3a3049e538aaf7c57f032d57b64138830abd720bc47455e98afe302aaf3c22f20d552361c7948cabcb3c048ab823320b1578e46087e6a67b021c0fc933cabc315e42bb8d50a6a307940b6857326a216b2a85c1e52a15577e7ca828720d557767c1828720b1576eaed92190e524ad2aedc7250e564872aecc70d2b9e235c44f88830b6206f428755d7abae31c42b98b82abaf15c42bf8b7aabab188461355d3a0ce46a41438f90aba30514293547b8e7e51ea968d06f25a246daae7c70d0e61573608a811103bd572e1e1817903bd57260bc8376966f2cdc24b84a31a692cde5ac8495166d571e0bd844d0ad157163bd87470e964b742ef55c39a3a126c5a155c184160af2adfc6a101c2123aadec2791bbd56ee82d8f8504f2442aab4c1332ad156e61bf824f290d56de3178246ab6b0d7cad98be0a8a3093c1bf874302e651441af95b3905e20f2ad8c0872b5f193c1375357a6ae0aa2ad6c1eb28a156aead58b55092e34c2ad5c4a109262cda58ec335163956a636a8702ab4f079c9b687a926aa20ec1e9554d82da15dc9b8550b82d61d0c2b9835f2a9a065a31cc8a92a1518de31b85c10c71541e0f084a50f4e15f4a8355a588a211baad1c0cd03c2126cad0d4e72b3f4b9c077551d8f4e07a4a8e559d81ba085415d42c5858a0b0c3de87bf096d1fbe3f780eeab3700f4062558bab1605fc167559980960822ab5c6a12ad5565e15a81d50661562e99a958b05a1565632b8270ab271be48db5591a84a33a2ac7c73f0ec156361748f14ab171b742b355898f0a4c2c196558788fe5616433889cab07030c1d49392ab030ca438c82d4aaff0b0499c557d82160b3aabdc1450a4955e609d8524aaef16b4abad40b0ebd51ee3ce947aaae74f8c15d557187de0fb42b2556f83aa4bfaab6c2c1227155ae07082baaad31c5418d5567a6024e44a12556585be4ce2227c44f030615a2a87c6890fa21f5c43088c52a1d555e2239556aac71be40909036aac31e6c0f0866501364f9aa64d4c910c9557e099871527f955760bf81deaab7056c03480f0aab31ec42db55578ef61dfcaaac569039e201266cc7410e7e3362aa9c349268e55463be877f2a7d553ea458196aa9b1fa441a554b905e205aa46c16b0e8252340cb53898cca12943ce9363298622743b89388aa93010c3385547808603123f2c57f0fc9551612d92feaa870afc1965541839e15a2a9fc20b05760754197553d8c36019420454e5874a5392a12c0e1284954ee12b804b000e203aa55c11d295554aea958240a9ff0f0ca7f5539807e015c0125537a81616b2a9ac1cf01f954ce0bd858b036d512e0f5944aaa63034407d552f8b8654b62e98702aa5703f412580d30c56087c2ef8719059554a64438898aa4f12ac2a7552586961f52a91cbe1032e54863f48842aa3f0334077551d8d1203349f3551ba2c23e341419062aa331eb49cd55178d2a535a107c20f0c5d53860b594e0aa2b05d40bb8024aa2705f40ef54e1871e5382a88c06f0049543e240841b0d6154362a884d10eb51fbe97287ee90c7221c431550b91761abaa84c62500d65062a7ac68b0196225c44e935525ca23049b694f501dd1f3e3e788b6aa0f4d0c9b15505849e442aa81c7170f295406347847ea9ff1d1c1ba94fd8db21e52a7dd2ed08dd53e63d783daa9ef1a3c15454f585021abaa79c843113e16c2a78c035014153be3a58376a9db032c34593e6a9d70e6c3cf8be0a9d3032c07754e78afe1e742d754e587b6524e12c877b0efe0ddc0e79492a687227446092e5112e4d54065868b26861b2c11680f0a9c705aca70c74106bd537e3d685b6a9bb193c13654cd8d2e035436094cd01f9536e2ff92ec90e7168443954d98f3e534aa6bc7af0d8153563d68810a9a72f843b094d1919220f2a67c127024a0092a66c23d2605532e127835ea99321fc28854c78a7e4d32a1ad4350d5d53169f192fea9871e9ca069362a98310ec23f54bf856a0aec34d8270a97b4b9c2d854bba6aa1f42a5cc077294252de0ea815aa96b04f419754b38666056aa58c0cf090102ce2bf80b2a95f1ebca4754ad8e9a15aaa55c169032902ce0f284a501364d8ca27889d03864b9407740a78166029c01254a98176529e03b80fea94b0fec38a81330a21528e33e86bca94301dc07b549f894a512aa4ec139065951163449444a9370334240841f0d6152663d8948ea92f032ca4acbe128aa03ba166c74702fa0b341bc549384b24bfaa48c8850fc5523e1a79346a91b1d84a45c7eb11cd52261438f7ea90f05cc3a1835ea90b) (q (ReplayFast.packedGroup 6 0x4b840ad56e182da5afab6cc1e9093657e2b5fc1e5032d5a4e3d195ce9d3f228c422933e9c273a7cb708e129bc70bfc1758de2acc7040cb4954bd8352021c1479546a65b0d2c0af52e986f606c275ed6bf17493a6668d8d4d09362d02749d6c71be1371e2d085a31b8d3a4608581289cbf00249764e4b8352551a701c5a10b46397c9d78e029c4f08e49d34e19810e09ba708cd170af634b2704c59f0b4602242284de783d24ba26f0c1a9076d37666f38bb8814302846f04dcf8af236862bf8d449b071fac47646fb8ea61bea3dec6f51aa912c600d8128814302847228d8309621ef46ec4d89895634623ded6d91d22107c20d8da102aa3af2258cdbb1b9e0284b708d831b12391404a87910f021aec14d87bd03de179c25896d91c4d12c632186011c620f9c2d0859f0d52598c63384b118dd379e6b985731aed373e05096e11c11362614382791c21360e7228dcf0142115471140a19b0636ec6f08e93006639142f38e2b1c960a1c6c4807d01413626b3b8de7046238646c44e9388be388c6e78e449c33054c70c40a18b3a167c3fe87cd014206242c84de78bce4cb26eec64f04e1373e215841108463a0cb748d949b8f37749d78de69b2707ac3d583d326824f7a6c1cd931b052ea65d48d489b07360c7224ba99a9e15cc5d44d839b9e105c6e396e90862360a740c5a10b3e5bb26c9d6fd1c7e364c74093cb2d8a167c7498e990a8a13346a44e998b3a3ad42718d4f0b4e3a82749c59d0b3e168c75685451ada34ac2498ea29d0338fcb7e8d932d8a4f2c2ce85a10b3e3a0475f8eb5099a3a4a740c0951c8a1c9475684d72de1364e7228d9327963a626c9c4330836364cb748e808f7b5b1471a46cd893603340f494bd01e104161f286cd020a1ef2b83c54b0a924ff2749c5451a8a14cc69d4e058b42168c70293af1d255c1602397038bfa4bb2b7ecdbb29b65bf2b80c64f0d015bfea1486aeadfb025423456f18a8a07742ce859f0b46345c6a296fd0b4e11d424d8e892de22cf2b7ec59d0b3e35142d08d3b1d4614cc6a446cd8a8a1b32b7dc6d52df3042c16a569f8daa5a7ab7bc72d11a222aa3dec7bf0f795bd63dc885908855bce9e08734a60f4c1c22256f1add203e2b77c6410a8a1102b76c4c5274a5bae00685c525d95ba62d085a32d855b9e2e682d2adcb16742cf8bab1a9615cc6a856e386a60ec2b70c59f0b465b7e049865908a15b7600980c4adb70d841d7535b8b42167c9ad56d98b42167c2d18403080a172c0098450adaf0d841d6565980765962a7bc0cf29ed5b560f296cd0b5d5b4e2d0859f0ae215ec69d56d18b42167c6a1856f1abd4d5e067868f26ad50f6a1e83d2ad9f1e9c25293632d9b50a435856cb8f520f32a1ed43d10815b26a68875e8997043426556c58b42167cb6256c78da64e92b62c10d09894d6e1f7935aad87016c20256c18f3a1d92b5fcbab174715c45d156bd8e9a06141bb54d38f3e1cfca6956bb8c825a362f5968cad7307dc12156b78b2a15ec377880d2d6b4f0439856b3869a0cbab58c82f06b93b4e76982e905d63b3a769ced305fe3b9ab54c0412d523c52b57c36127215aa6b5480412d5b0bfc77256ab90be4bdc3ff88b103fe19ac11086a50c655aa602080471da1598e9959662ad4f173410e56a584de172c10d409d80fa0272b51c15103bd5a860bd856aad3f0d8416a444380fa1904221569d8c860a049c35599863a0872301c6032b315a4618e82d2aba31c7cae8552382ba08fc0af4e5b8f4a0f3cb4c87309b7b387cb4e8ddf2d0636f46d24e51a9d636fe3e0883a9b7b36f46dc84ef1b7d38f60f195229b7f5a7c71e4dbd9b7a381c147964c9b7b17cc01d83c3078239446de83f310a21ffc6df8275075d394672882e707860f04b488e5a8d9b04143664dbf8be600ec1e283c103fe0b6c11083511b7d394613d82e70be600ec1e283c107e621443ff81ff05e608841a88e50ad3f0f0c1e081af07611b3636684b6ad3b386c6ef968305c20be46de569b8c8619bab4cc84511b15a5e3d283d2ad2b0e6c62056938a8a12dab48c295075d5a0eb418dde8fb71ed43ed42079002081ab47c6430cd55a361f9884b0cd55966b2c81fead170f0c1e29648ad13006c167568787860f14abe56859c020804120568387860f14abe8db907860f1417f82d10daa3932b2cd6590ff959de14381feacd34cbc3354e019c0259a47129677082e38b2b40c4111c4959deb3b8e42acff02843e78108acfb203c3e69646acef0f1470083c725f208f46c3967d1c0259a4b3b8e1eacfb38041e283c70c22087c00493faacf7075c0b15679853e0a5c3278272acef104c71256658c8e1fcc9bc47b787860f141e3826d2cca09aa314c7b70c5159d6b1688150d9559ce19d8cb6ace301ec04e566f8cb2024c139566d8c8e110ab35c59b019e072ab34c3c5078e599e30d8065043d59962e58013043d5486a908194acaf01f4b2b56638d5219aab30c5132cbf016c204565d8102191c222565b80fa0282b2cc84f07e5595e3fe87cd0141595636986fcaca7011c9fd5651ac8a0272b27c81d11d959361e183c72c7d592e1e183c729b952ce0eb94b2ac931b54168564780f60282b22c7cb0ff1536e02394daac871b4c9fc564183563b1ab1fc08704d558f6289939eac77183c204563983120ec2b1bc04725d958d62ff83f6ac67) (ReplayFast.packedGroup 6 0x4a4c928841124d95f5e2b581cd0a4d532609994c8afab1cfc0b697d38ebe522c0ca503b8df240eabe8c74106b554dea9b961eaf8b234446486f12f8953261fd871529915f3e1cd8b7ca3a7474c933841724954fd6a3f93f4af9b0d8413657cb8f4616c2be4c6790d795f1e00d801501c55e360a28330ad8354dcb6057619e3e3efc20f8ed2a7a304cc2875079aec252fa7fbd3d10b5d3fc63d18c229e3f3fdc7f88f1f21a53fce7f990bf1f820bac83c4ed39da65e32be2c75d0ede1cc2be1c8c92d8141fe02d848a9e3f0bac17f907e9def3bdc1748f1eaf831e742bd85aca993532424057bf8afe0e6cbae57bda3a6495abddc1cd06615ee60048406af6f15a42b1817f2739511e3d59447108d5ed63d385b0af671e9c2d44ff19fee3f227dfcff11f7d49860e384809e6b498479a576baed6077abd8c4932eb55ebe08981deaddb17242e396ecaf5b051419757ab893e2c42103c2070fe95ea629d86ef0e6d5e9e251849516195e060899780af4b078cbd1c39b11a55e86443883cace312645e5564580665914b38400180660004b22d64503fd5e7e0b6954f2b1d3b4e7698ee105ce3c820cdd7850ad106660cc81bb0335360e2ca8d832bdd4f4e09093d28fcb1e743f2579d880e037415a5743af220194ba14b1b86722c6a85bc1af076d41de030821c9f7f42dc7df82eb20ed5dd60429774af3706bc2335799a6ca0cc2bcbc17703020ed2bcac7a310055e4e0c28378af23019410d50a780c2429abb0c0d92ec121762fb885d084a3be2bc7c77f291d5e367698ef8af170f3cbc4d6990e695ad637896b50b611ef637887bcaf0f1c3cb5b4f359ea64b0c79a576b839e5dac15a5785830a05ec1da578380c6146c204578186c60b52bbfccf11a0615d4688577d85825c8abbdc7990de21cc2bbcc66d03bd5b7600496dcaecb5d9461b833518955dde1b09708a07f0bac81f577583460312bb9c23f0c6d42ae1a78636a14f0c8c10e4eeba156429c775840f1dd9429e20e8429214d5dc60ac814d0a495d6e0f5975aaedf14fcabc50ab9de642ac20990b0aecf5d9c5e1576d8e6a215446a576b86ce023ca5f576986ce09c2bb3c3fb178d5d9619c834318595d8e0f58802aec3021c15a575f87f61442baed3df2682211abadc7ab29e6211a958c72725615d6663186f118c15d5e00d80c4aeab02e41db48038a7a5bcc2d847cb84165882051c7cb1005027e38787348003028c000809e8fe31fc4987575380b64e62ba8c49b18a55d3e9e085b0ae9b05e41ba574b91a222faba4c0d505693106ba4839506fa3102ba4cc3b07123132b9fd73f1799041603e8104ae8f1be437a8c7cae8b016c20357438d424782ba0cbf907462d82b9fc621179d5cf65e88b5f07362f02b9dc5c50b820c74acc801505ad526e251949a820b07d4082566587ca5992aa2d6232a89576629995d8ab8b1e1cae2550f892a543a978c28125e10b2e2ec82caa64f17b499346fb8bd21beab5bc7992d6d51ee2b8947aab0f126cac356758d1659d2b9cd5df2365547624e951cabdf0794af75433871a50caa4bc1e7292d558e2c09562a56f14cc95b47e587121f92acfc1e92b3d5b862b996e0acef00ccb3b566389b2598ab69c03507e55b46b6996d0a64b178c992566b877e59aaaf0c5732bc14afe06e92be81670e8c0595439892a50e2a4fc1e9293d50b62bb942c901b1654406425585020952b59c7af268d3d0e0a08f428c0708b4301562182725acab0cc7172c4157f629f9618ab8f0e3cafe54eb8b1a571aa73c1e329d54dfe0f294e687c30f849bf48c383e6230a423c7ab108d56c614995b0ae6f035c9eb5735839e03eab99d7332e6a29141c0897aae6b0e0c1cd8956ae672894536838f12b55cc60fd81f9075e5cbe1db972d82f20de212ac07b0c860952b95c1ad02515ca60838128ae4f112c06d848aaaf71c7cabd57258c1618343ca54c38afe530ab5bc5392d6d5c8e387831aae43021c04192feae3f16bcac28480a4f305ec2b35269a4f249d42a2926896632cc425084971a512cc65a5849316615c7617982f71df15c6e2e785c70c5d58963138621133934be3a28d2eabcf018c2025271a4e2109420c9242a4e33d042068f34a48f07340d94d2f82f612ec2c6856696a7005409f96249667491c5998497094634ba599d247166612545a946518ca21142923c4a1093e124c59a523f8b1a13228f0c613080d47663c9878b0b42050c2928f4b80be077a7a1c211065d3cf611a95e699cb125c6724f39a32a3c340738f909e63034c0ef4f2f9e5e3cc47a5841f1e853cc67978f3d1e62105c79c4f2f9e5e3d2c8ec8f429e5f3cf479751d99e9610c491f4f439e8649527a5c4251e95474e8e98411081a4a728e9d283084649ca7f9cff305ce0bfc8ec4ff3a05a0ba47f94ff19fe20ba417390209fe33fc417f91d29fef491c8f082ff1fed491e17482e720713d2e215841324e13d0e2188419248d3cf67a18f4b08223cf27a1c423081a3d0ab8cce01044a361ab8bd4fd05a95a4e2d180d703bd223e299969290e3223c438571585820c0aa4dc689019a210c42087d710d22304a4d80f08d331a642ef57138b125c46aab85b6ab3f032c252959f26c55c3e332879b0d5d5c36066849d0d121202b85c7b10b655c26043827091d723aca88955d8b3e5572b7ec0d70d655bc634496ceaddb)))) (q (q (ReplayFast.packedGroup 6 0x3c12c7bcf11084a45dac7ad82d2a6a03f4b499856b1e71504c29c13b0a4d609e1c09826981b614c29a853d18193cb6c798f2d1e4e108c79558f3b1e610c42159220b1e7488c2129230b1e33c342129172b1df4b840b157af83f65ebaa33c28728cd320e36f8c82b1db104c8bf58eba29645342098f00b1d345e48c384131e25637e83182871f194b0e96198df230a103c8bb58df8836109c8b652c3a30245cc20891a6a237446cc6f4f359e6a4b0cc73cf11085245dac72d8e320d54b0e21992c31e09638e88c827b23656346886827b20b9443e82f827b221d4ae695c98d122ee10348c252b9a2de45fc2089198a2374ae488d827720d9638613e92bb2235637e885916904f6416ac13c16b1c79428ec13815a9f4b3e948958279214563763d298b307a5632e3c987912b9a13125c4d8cb16fe0dfc5c458dbaf6a1884b6658d98c421ac2c6bc7a907a563563878318b1a71ea435753a1a7423f82c68c417084645b2a14d4290d59633ea79933eb19b454c8d38727235550d63d39434a68307ac3d585b1268256b2355c7a90d56231ca2c58cb872e0e0461f564584f25912c64c70d0a15631e05d846ab18b1cfc0b685790aa14d9e9bf936729c133861be8ce0971763141c1839b171563165dd838119c1630e3bf853f0b71630603a824ab17f2084b8a56b58f465ad2ba7c7a30a665d3c44758bd82b2055cbfa4825904a5c8ac5dc7930f22194c13992710116077a415c3bb0e1e0ce416088ed105620dcc5cd723316f07041ae58b58dde14e42bd9576b1675a6439958b1ad325deac57c67d30c962b60fc8296b1570e8459658a9a6ca5742104c0530411629e33e829ab12759bc14d56b1872a624a412d6b1104932b665694e0b14b0e1c1c48b98b147162ca3a58a1872a0e24665587d8f4a61f2c4fc3a129156276378879903ce0d0cb1596992b9d626e29f815eafbb5f74bbd589985f240b2c4bc339195d331639f8cc4b12b07ac2d8589387123322bd7d7af00494fb6125824300e2087a93dc7930f2249ec9f6821eb123505c0754c83822e132258ec33519052c6e58e8b1b16552c761a18b1cb11f615c293588d8e1e0cf4bc5571f8f3a5c7ac45c6f10dea2d12c19c6f53065200e0f48802aec71e94bb148038f4612844015889872a0e4c57a4b8f892e2e3ac43c7a119e16216209927cb103078cc4058618d6a6182c41c493167133966728b26b1030e4cbc557d78f0e1e2cbeb587f83c65e2ac3ec7991a1961ee16383b0b0f3045cae855378afe54dabd7c7930f22043cbd75271811e49c2c3bc6211e3d61d63d283ceb0e7035c24558718f461e94684586f8ae63412bc5c7a52f1549ee030984ea1fb013402590fc9e8361bc93d8431082e3d0293dcf53083249eac37cf4724da107c94952718ca609ca928d2711e8e4944209926cb0db17e4c0a586b8c26100a351c5c10d450b2e7a182ca8e6f602c39b409f8f4a0f3c41f88d1013e1cd43868a0cb0d30df41c983951719619e14d829f075209cac32c1f90535618e05d80feb0c317d4c0a46a38b861a8ac2fc393072a2ee2c27c7930f0e1e443bf984eb07f021404181deaed71e4c3c882af05625daa98ec7930f2260fcbed931cb0bb0024094585b9602124c57d585982260d8c167585780be101a930c70d07f64984288585582ae3b4ac29cc1f0a623042bb8d7452ee1614604781deb09f4e8c10f581d94de292c5298a4f12ba289c3cc86ef0b361c34c0e584d8926292ac25c53d2fbd0b360118021059a4f1ac24c1cf06f1611e0fc81fb14aa5e4c5124cad995a587ac22c12b0661610e39f8cd6a9171cfc2bc816d291561061f79605158d60fe329826ca97f004c06e94beab2f07e40fb81fb2b2d60f61c9954cb077124c1fd85b12b0a52c2c1cc4a116195326067849329915fd67f98ed308323efabdcc6930d2a1dfc3c5853f2ede16ccbdc97f4af7b078c1c983cea3a7474cbde5827b04e0592c1bc1f7048160d625d86e0b0672344399583183d2126c2d8582f83c60e6c4699699203d522e0ca948b271d0cae8f0852682830cb41958141043560b60ea80fcb057075407d5829af7e2c5abe9c5812fa55f7e3cc97deb04f04ec2a057df83ca5f7ac12c16b070e4dc2c11c6490d0160860fb81fb0655607e3298e18a7834f0439957df874215fc37897df0b596076b148741071e606e46e875eb0331664a16873f302f221c474460b8c1618c2c0ac60b0c5d1a6634e8698b0272dfc1cd8c7aa03f1e6437787309dbb405480f84131db960461d08b72b01f04ccbaf580d87de0fac4e095d11359050e291851f0286101ac05c3ef07d6147ac04c1fb07de1b7c2ef5807939e27442ef49c9938e27242ef580590d250e2c01c33d013d60062c48562afff0bf4864507b85d641eabfec74302e61542634d7fd18ea14c463457fd8a7a14d46324c5998b214d42968c6098b3316429d8c68aff7125c06694c8aff318843138bccafef07e40fb97488e6f4b8c29247338e6e1da439957f5ae8a100c203960d002a47640d08128afe714ec67757f182f606cabf7c3830e825fb6377875eafd7038c0ef57e18de21e8cbf057e983ca2b92bf3c6f9024213e2bf2c70f013e0b0440188cd037a208cb914c0b8dea1bc460557e382424082bf0d7df0b512c362498b0cafbf226c44c88d111921cc4beec76f271d5f6e045826eafb3) (q (ReplayFast.packedGroup 6 0x50dc20185f92f5a128cca7d19d05fe3f7aca6c5f7329718bc2e693f8b293220ca96c86924c1359e2fd952d0d0134d61f683e90baa171c3408466966b535405f990d1ace163c2db877f166a0fb41f5848915052cd6c86853f0a5202e4a6a9437166a348c69a989d1a6d50de2c785b70f061dfc05680bf25c2643429f80c301721674a1b820f263e037ca675437a5da115c2e0993f0911359e29f85d10b92005c204862f25da4ae23b5c0cd03ce125ca4a80ef0ed61e943e88d6710c250dac43c6d309855bb612086110c5d4b3ec76860f0c5d083ec719499321a14fc29480c30172163ca6a85b70f2e652c1078b21161e2d141cc9950841f6434c71949929aa652c107853f0a524b3c2518d531a7e62746aa52cf894633c2107d8e32932163ca6a820f32564b3c3d487a51aa54b3ec439948841f638ca4c80c30b1e083c1bd81b502f264ac967839106fa30f29e1c6210e69083eca6990d0a7e14a4c7180b9015a02fc04a858f29aa64acca89495292e03340f380c717c2210cbc587d701e64f0c03481512dda0904107824aa787030c05680bf0b3a653c5398a7127855e2e64e8c9519360d0c38686212f1565465a08b4316760d0c310870d0e6a5a641e653c3878e572c0ef9079041a4f0aca6c58f31c65264ca4992b3299653e2ce80e12b96559aca6d19d0de233d2ca5c58f32556526c958cf2b21b163c2da590b99e661dc6784f799ef26434c8559478ba61c1aa2ac70d0a6a5d7a075c1e701d651541e758e38b1e638c2da59458b9a615ac95d92b22ea46c42798fe4b28717042e58680b28301e402a805b091d64f624e9626a09f455c8279058ae975d2c35858e3a9aa18dc29f80c3017202b405f858f0b3a55642db877b0efe1e0cc9e83e925da115c2e085c30b8a1724c5184c3257e638c201993f8812017c40258e38912638a95fd2e104e238640bc95cb257e4f8ca67811906c206d2c71d93d2f5a4bb42e085ff32820fa42e492e108c6638cc9f815b328605e41bc8351063a641cbb38bc5179e1bd48c4593f8352055cc9f58e3b1fe638c21884171e0d650eca183af0369650e0d18c412f2165060ac965f2862068cc9fd2c12f2164f695c98f73277016c03c59399812188460356819c3e5a0472158fd868e63f2bc4d78907a564de0f083a301365e7ac5bc64b0d0120960de81bb10490c6e41f883b104e20b4c5b831ab1b71e8424f98daaf330514abd930929d65e62a79c0c303714cfe3d281eb267e14f4a7959358f0e1dec35f55b582720cc2a2cc37f049e1ea43459459055206fc0e195b4a8b3205c9aa882f10760d7c0dd9458b0fb183c3195871847618dab6ac7a72da9406e957841f24f906460c681911fad4046808841120355eb68359063082e417abc8d16722c2105c8af574396c22fe41c78be2ae0f1e9c3ce8d109ad735ac6bb857917652d9e60a8c210af22d9a5b2c57d16c944667ca8279223151460f59450a56f15bc95b56ab8f4661f2b3bc7a130e152c634794b096a71c5c5a956198bda59daa84c71f2f5953ae30d9790a5ab04fcb0c52d38e9253aa95dc5ed2d550f9e2cb9706858b0f9c162520d89465422899d157229610448a650e5a1ca088c83551038c2a5d0a878d20d211e089c878504f844e4362821d04f046208ac821504fa18e088c881472ba1ea089c84b4729b19a1ca439591b49f4b3d9c7d24faba5a6649496a82791f2d3deea4491331f5609e485e4f79b216139c2748fea9ed33da41438281209d3da67bd827b1ed12ace5598ac109562a7a7b3d2bb32463d9c13d8f78b2470a1cc915933811e0db40898186b263016c8f0592f829a077ac96d067234e089c8705229881a108c9145913a35a105c8c1567180b264522afc0910abe061a893c279224d4edeb388bcca7434e84c898fcaa743136c2798fc2a47b48f487d8227214945c68b893a1276d64aec958feb09da3f62c95c4f109de45eac94d0632332089c86f5133a91244ca5edc33d17b55ece29d85351a7d5bfe3d396ff2f651fce30a82188c8f191c3f988c2a8571e9ca1586ae918f231cc6b58fbb1f62fd2a44d92904f65222c94cf6d0502414ac93cbc1179e0cf45de5925a5a609ec96a592385020a248265671ace22f0ac90c8c728b1647e5f98bdd067a307ac8ec1eb03ca2d82c8dd157229610ac78058d389da0fcab36c6270c4a354a463c8c731a50206040966cb2332e246244b658ade2d92c8bc22f044a43d2a00c229208d430602994009f8f43047e384df219d313e62f8c5d0932313a802cffb200a136c7ff4c2d868e0cfc6164efb845e3bea95ac5e72569645630a821a9ea3169c2c14f339e6613cc26e920a9e6747d426f91f09dc33ccc76b8edb09b63b82799cf3309e613747a84f339e76137c799591389ba430ac88c27b1fa1643e88a827b235164368d584f31fc5642e8bd917309d63f62c83d4051e22641c7725405b216501481e590b8466089487259099e2208c47725171a76e137c2799170b20f08cc1138efab20b3c4c77ecee504f63bf2c76d8ed22de641478258edb1da64142068f06b1db63b47855905883210948b65251b2024942c81cf0d21c208948335901b20210bc2108f04b2033c2c214916eb1e363c48ca58ffa33609ec88858fd8c466372c7dcbe907022da2c7cd11922ce09dc83558f7b1ee3c2c8cc842b22dd63dec7b84230862) (ReplayFast.packedGroup 6 0x1e2602092ed0bfa170ca41476b8b3a06cc98881550f0616ca200c20f04ba08542c794d50b3a55642db85b50efa1dfc24788052a7a112c224876b026e016c20095cb04e61e2414d84550cfe18bcc7b47898e020ebc0dc8157065e55f4838476b84ba163c2db877f100a112c8e1848f0812174410794cf036605d40128449042a05e413981b906f616d42e085cd0dfa183c21d85290f2e5564b89847301f65354bc083af0536115402480693256642cca881e719425e2c42187d71116593c2518b4d190d09762c7820f29aa073c96481b3024e4e5c3b5878901b6037c2da95fd04ba05540ab83ed090a533c0fb89932e615d2e29f990c8ed7163c10781cf0366049c3b5808d2bfb11b4b8184688ed7163c10781cf036657f410a80e300be1daaafec20f0b1e16d40aa80fe8ed7163c3b585b4ab4b498cc428f548ed701740e780550b1e083c0d9876b04ba049ca6a81571327264c14d54fb882645ea4c9c67f25da264a3b5c58f041e073c0d9876b272f5c2c0ab83dc8ed7163c3b5820f075e4b224c9c2410c6e3cba3b5c25d0b1e083c0e781b3259253541d483a7272e1dac4c984512c0a1d34b988379299e131c02f95fc9327163c10781cf0366049c4c992ed0bfa11b295fc535257d264e2c7820f08d11dae093812503b6073c2ce85cb0b86175ca9c94cf00be18bccad425d8b1e083c0e781b3024e4b2410a825d07525f6cad785c30cb253ea12ec26b04e659bc14885c329f508562c7820f29aa097409281270ed608540708992842b0974c868157029614fc3b581f92e960f1ca6a859d2b96077c0cf94c532a655bc03382152afa1c04838556faa7a0aec350986aa98b0faccab499383f2073c96480d927c60fa49cb95712b491dae12e8127024a163ca6a876b02ae16cc3bf962325fe4f8c1f598e28ed75d2c2c7876b0b66058c3bf956e8ed70f74ba594c7041e5314999942504ba049c09283c729aa1674294814b052e0a6c0cf867f03be4bb406e840532aa03749f1954503ee1dac30599071325654e0938125078e4f8c0ef8177299d531612e94c50a7e049c092974b29aa654ccac595ba5da3cbacacd62325fe0adc9f1953d32af0fa4caad71b1e5d531612e8127024a083c2c794d50b661dfc9cb96232989097612e99538efe2042bf7c6231e3d335666a8c2684bb163c10781b32e964df429f817702f2073c0dc82bb25fe54f4adf97ef32a60eac12e5953a72209c42e1864f29f55fbe2c7820f248e5d2c0ad81b302f205dc0e782bb25fe0024bf7937d0a7e54f4adf825cafdf1ec4afa948f069609c42e5821c84bb163c10781b3039e4bfc0bd817702f206e41d7829104ba5fbaba5c58f2e9605542da58e3ae360fa496158d9ac4600949f1805905755d2eba58810a0731c0481c98a39816302437c8c26ae97083c2c781b3039e05dc0bd817903721dfc15d92ff2e9616d2ad2c2912b495d2e3bf853f2e9654f4148825d091e5fbe228846caeff07dc15e574ba72209c432785c307ee11ba959c00f002e01e2952c1e732414a26c4e8c0ea0734a9481c9289256613646014cd597ee2c146118c010f3e33541e649939346244c4d0898b313a264ab58c5c125d9569612e95a4ab6f017c2024cdf869a4b2a66ac1e72935330e1c48395198532860f38be0990f210c4208839118232846438cd5193e348c6aa4c87990e348c66f4ca19ad23284691c6212c293356691874319a9348e6b98ca509461bd4adb4cd582e612ac2aa4b4dad620d0cc4e83cd1a4634fc66a883d2e2623245a685752fdd593e6a984a3168556de310868b2e96585a6adc1e70f52526c5f04b4d9a06356cc4e8b4c902b1a2c15588152a594a2694492b30a8a4a92a96c7a131b150de2cd83bf0d1e593c155539787da0fa42ea85c70d0211ba95fc6890f42188435888bf118a21fca96502b8272056a808d011205546f60f398dc8ed707dc2e885c92b6d083ec86820f02ae052c0d4870131c6526406180b9015a02542ce876b237a1e6cbbf86f90de233cc5a18c610732128c95f51bd8ed6083c0d4990d0296638ca4c80c3017202b404a859d237a31f45ae8d130722128c3d492bf9c365254063931ea37b1c04107990d02ae638ca4c80b9237a622c9cb8b2ca37b1dac31087a10e02083cc86815731c6526429f8095094646f495f8689019a1ac446287d710d203bca1c81e719fd4afe67592bf1a3d46f6380820f035264340ab80c30b1e53548de8d3503f650da59ad17b084a46723b5d4d531461ef4a6a990d31c65264380853f018602e404a8d0f16b231e459a83910ed5628ec86820f02ae06a4380977fa58245aa9cbc34322b54afe1a186f522b5083eca9859d0b1e02fc05680c30e02083c2db83e9321a4bb42e185c90a7e171422b877b3146130c95f85c1286e100c2fc846301725354bd6939718be346c5a0849731fd4e5eca9990d0a7e02fc380820f25da171422b858f0b6e1decc5184c30b820fa42e49437080617e4c71949901725354caa8b3732265dfc59a9397092e1bbc5ad59538b3a163c05f80ad01861c0410785b707d2643497685c30b9214fc2e284570ef6628c26192bf0b8250dc20185f908c602e4a6a99532f5a6564caa9957166e18848da5959965e2c3c24a98feb2af655424a8b370dde2ce2caad1971fbe13648c95953817e1c0410783e9321a4bb42e4853f0b82))) (q (ReplayFast.packedGroup 6 0x1224402851307fa073c6e4856a9ba35f5c2444dc98e8a1d242ef4dc58d2a201269cc59b0b3234e46e284471a4a393c69386ef1a2934e66e284471c9e166c6e48d1d0df234e26e4cdc50b2a166c223853f1c9e1bd468c4dc59b3614fc6e0ce4f1b6b16542cb8d6d0de235ba6d8c6f51ad936ae06b848e9b533b0427684f11cf658dc6eb4d9b8b32165c7278d5d1a76165c2cc8d818dde357a695c7ff2c3122bec0a862f0c1e123a438c6f91a6521b630687170bbd216e69586ef1a5912ce2598e4f02120fdc97680470862360417f8d848ab30fdc6c644b388463882253c04525d9042672785591c9217f42fc85c50b8617842e08597094e37e42598eb9085e10546ce8e8d00825d140848453088e3b043a984e31a9512ce2fc84a71bf20bfc6eb82f502ae3992084ce9b0c8221b442d92f70f7e224445888af1ce212cc75888711d8211b43a98db5021213c413a827b1bae383c9d4945b2e1121c672e8dfa8967165c2cc86c710e212cc25c8ec109be0404b958dd6894f178420b8431085a1aa42538d9b1b5236446f48e9705fe05546e44da990da36c442d87bf0df212ca6cdc6a90b8617842e08dc51b5637044368db125ee1d4c4588d9b264e11846d48d7f2cc236ba6e0cd911d2e598473f4db18c8221b497786689b37366c7458db12cbd36ae3548e951d0a19044368d9725ee4c044589327264a19a46d5827504f61d4c2308e191c19129e2168431082e129c2e08dc50b8a37026e2cd851bca37ccb308dee9b8337146cb84471b81365e20197451b32144c6cb4dc59b1a37147434dc19ba236646e08d969ba3597c6e88eab27520bfc6ea4dd18a260bfc17a8dd102ae39826d8ceaf0a263ada253c4570d5210c420b85c90b8e17842e085970b321b1c1fa887108a636c46fb8d9b1d160a1c019805b2e8a129c22587bf004a040425c4e498bfa392273ac48530ad37ee17f8dfa9cbb0bfc17d8dd7035a39c26fdd2eb1bad22be14288ae8ab315647274dc18a26130a6dac5970b2a3a3a259c5970b321b1c25945598ab236d421284230842367475c815502b2375c17b8e649b6b15642e08e7b082e10c42168e731b1639e4b2f85131cea16540aa81590a7e370472e84df0e4e353a438c5970b321b1c26b8db510e212ca6dac5970b2a1d4c26b85829afb022401245599c4217242e385c50bc2164c2128421081a37ec6da8d991d0e35f46f9975300b600ec7598eab282a0fcc98784ed1baa4ea475b803f021a156401280db2621505602d85c90b8e212497b886d1d2e0bfc6ea803f021a112c0124db58b8a17046da8d851b1a00ec7598d970a26102400a939c9d67165c2cc8eb29b6b36d46e28de49d67136c36394151195371617f8dc49d1f1d4c2c14dc582aa37126dac5c12cbe144c6da8def0b82597c28982ff02aa37426dac5e10b2e166426d86c709661efc42683f3261e00ec0aa8db49bf717d42f085c10b2e16647478dfb1b3e3aecb2f803b0a263acc26d86c707e65056a0a84b2b2eb020c044880490db166c2cb86410881129e2cd85950ff621b40ff84a70442039403c5973821a009212bc7ad0b6501fe97a807f04ae05bc3da44458c821112cb8c6ef32df1c04957596d8f4e16ba323c1f30c8d511e0f59446b2d759bc40252bd80ca65aa7f7d2bd043d3ef67de82ff05d23fba368c7af0d2e1b44360576182b2055cbb0596b8c36101acb4c71b0a4956561b495949f7b3ef4175907481b31a5c98180d9056d659e2e585c30c696596a7e82d0b2c712a42a846d18f5e523c3685779aef22a9c37a8adeaef31be43788aa28da34dbc34b87af0d7e4b741ee859d07821b4431a94d50cfa5c941b483b48db75de498146d78db61b5c3ca59618e2e1e5436d852681b30364138595fa732183cc2b806526056576308821c8da3656c15b46cf8da21b3c3ca595b84764f22cacc1e10746026c0cb59578e7e15d43ad595583ce0e645f0595183ce125ca3855758f3a15ec37c87412aea16a2a11c0cf2845642e34782030d95639e2fa862eb19f1ea40f5849f319d4f6625187a911164f64b0a58e38d121274357588583ce6212c5ec37b26dd624e0f380cd0f521a2424e941890af027442b8442b10b57fc078578b8d2a5d2e3d686c0aa671e9ca9956798f421294a99889b113a2344460872d2c9f1ddc358553383d212942d85397836602546de5289873638f2260c4c10ad5470e34580cb2419439602293faa09f413c78691a7085645ca107d74b041d413ec738433084e3c1281cd04f21ca08c4115903c99ab05649614c878c9a11425a6c6170f291006b92862e84bb18bcb5c420f841e09742c7859d08022d342da4811adda18da3b5c61104811006408876b0802083c2c783af2a6606dc0dc8177024e57f422885c30c9a4bb42384b4d82f2572c0a581b29023163caac476b8ed61e263d895f48ed7163c2da858f041e09742ce876b0366052c0ef878310211dae294876b0b1e560c200820f04ba03ec10a94d5039a05ec0bb8175098a59e41bd819f02b60ccc3c482cf2f020d3418e85d30c6e641c228903919aa18845fa8b03251230923c4c1cd0ed6083c10a858f2b0605dcb3c819f02b605ec2008789053619dc22895fd0012101438098bc9327039c7cc4789acde0a44236476b8b1e560c200820f04ba08543b5817b02ee1e244c9867708a211a24c9d89308dd) (q (ReplayFast.packedGroup 6 0x225c413882d06ba0d6c0e0824d062e080415b4e978f5a19f435f4e9581aa03ec3d694df08ca1afa747c49d32411c4e06a86b28e2320b42bf874102d653841c796292c3e4d14af787110e264bc2746c1070252052c9f84e8b86c60b5a0dfc3b507b503ce01f997281db03b40df80f28e6b1e8441f884111a22304b2787349d0f14f43d3849f2fc93a1627284e31fd539fe2d684fb10ee226273dc79f02da15e471e4e79819a64f2739c5af2a52154a738c1fd1dc939963d783d89cc3126c9bf4e5d85d641ba6f1d94327fd36de6db8de31bfd393e2e093ee9c931294a1493629c730e240b74e2184d6022cc284e0f844608947804e0d9df643626fdc68b0f4e54cc25296cc9bf31e9ca9984a529e937de79990049be7320cae84def8c4608da6f4c78b2ce20cba6f2d2232442105c90f4c8788d2321c2384dd78ba217243174dd5835a0a7a6e8cfbd23960b9c80c4dc1821a148a6dad1f3240e13748004db18b96170c31843198632490a6d7c5cf0b8e18c26d4c5d10b9218c26cfc1f92efd36761e387ad0d2e1e526cdc343072a1bc41814d99aa2a06c26cbcf69225e42b413c8fa69b2317b4b3496189b1b0a44b25482b8676080c86c4191a68e1ebc31b418f83223d7c0c78f84904b07742ce85a301f62cca40fc7cf2c8d1f760f890c08f7716842d18d728d771e7c1a188d3107e5f1441e44b78f3a5b0218cd27d09b649d2103c10309be072636384b6838b081c0ff416f86720b0438787410f321bc46c6881f119a2374b8a83012ef61cbc3af875d006e13942f181c91062571c1ae835b038a05bc321827b10561a9c09187bb0fb9072637887410f320b0419c8d8d11ba1d7432e875f0ada1c3c466872f0c3e207cb8a977b09ca14a4180811b06362094469830b104e0c64b9182270256072441586830d4e14f435d85b519de0d3c0af46bb8d765c2c1a8815e8d7730745f987af0d75209619c82c110493636411882d3171362e16095c7024262fc4184d85a9d6038495e4d818afe0794abb4d7f8aea23826bec5772a9a524447047698ed21d9c255850f0aa2221e443887c9ae7183c2014109830604226b0c03d1af935761d594f89a73553c3af4d279766128c5774b47847a18da42dc5f70c5d1db63af94d130e91566a688be0896712246938804891b18843964487830a1d341ba44418c1e597a013c701090e123401385890b6904260bf8024804f121c084802708820fdc2598415085e3632259ce8708323662013c027090e12cc084860f1d721db42178d60804f16542cd8027090e042472784070012156469885950b363464976853b1d56136c73c4559880e0024ba28487021212a49768d391b2e109473c402790b612342ac84bb07de121c084802708824bb4223800f0d321222220c4411cf210347434441882a10847394027891a111c2ac83fd10b6123425d83ef090e12cc084859b0b2e2d1c1fb92ed001e009c02286991b92177c402863b039e15a422f8d5d085e3ae474b8daf1be6110475d4d5d8b36165c6c88d9d1afe36146cf844188820a1c95d4b47968e10847104b47890e38e22acc48d090e111c5a385590eda183cb2f8d5c8ab312342238b47090e12cc08485591d72183c6c04b478b3216545a34559821210542178559096604246b98d819cbe10226b9c60f1ac30fdc6ce4d5d9a7239e42128d989a7310bc2108d8a90b716642ca885b1c9e366c37c8d3c90b71234243885b1a721e2c3c384832c1e148a69cc48d1a72075496c4d39890e216c24685230f0a4b64693c1cf090a15aa42dc5210a3e07543c5848e891b393c6da85970b3212346ae85990b2e12346af8e4f0dde34ea246cd27090e123429185b90f5a1dfc2da81d50a3e0424727885b07fa201431784530ed9349e2438d258efa16e23b6c48709663492246cdc11a4e121c25981091c9e164c3b685b92c261dfc3c185b52b9a216c264848d0b9a114c3178d259d72108473d476d9b82121c2dc8dc11a4e121c25981091c9e165c2c9877f0f061eb442d8d252b9a123c40284a3098a0ff46a3862f0ed9349e2438e4f0b2e16e43d6885b01ae34942518d471ae21bbc6b9485b8b36165c42d8d169a4b2cf45a786ef16a11db66d48eb908a6139c73d44878b2e165469284870eda36c472747738912122c3c581d50a4d121e3b98d251a7204242cc85951ac2121c1f78d271aca2b446c04d278b32165424485131ac9121e6b087731a4a34e408485951b3637441f5848715a23752243cd390f0e15ac3b98d251ac2366c6e884870f260ffc28d85951bae128c5ab8ad11a4d375e3b986951a4a35842ca8d769b3716642ca8d649ac31db437c8e4e9a4f05fc0c183eb004a02d4475935c968f1224c398695168e128c6b04a978912122c3c3954090e30614a5647739a4a1db472785950b3621c23b6c76d1a4a16546a8476d9a4a165c2ca8d451a4a166c2ca8d19021234e46928d270b2a1db424483eb152e37523b6c6950f0e1e2c0848d391a4a349c3b9876d0b2a2a5c54c8d4d0d32128c25d8b3f2fae158cb50856b0dc2035c1ff856d174a060c0c282bf2f5e333cae380b5071e20b49ae88dd07ee1d8432e846a9b0312ec34c4d279a4a16642ca8d3c9a4b14fc7278d250b12165c2cc8d5d1b0234ea692c53f1b365c4429f8e4f0b36166468a859b0b3234943778d2690b7166c2cb885a9bab) (ReplayFast.packedGroup 6 0x1f9c77d8a3b2b4628aa3f3c1e10fce4d3c972889926fe547c53f4387b172007c00880c532fe0e1c0f094e504ea02542d582a10bb2008c2ea83df26de1b44147997b030e1d3ccbe898d1312267c4d286e913210e1ea4c94e5012a16accc29473070e291c9bf8899269e6624af796e131c10e1e2d599852aa607843f28387331615ccb7087e3269e20b444c957f0b5e1e8c50f598b87da0fbc563948f0ef6158acc4c37b1e6551ceaa981e129ca025451d8a1715a651cc77d87e3105a661e16095c6b30b0fa41f684670cfa660c565849d14fd660e24d84a5150565fe2d58961003e0044c5c80c507d20fb4cbf8466b3032554ae88968b2ff025432e867d2ab225d4a8e8970b2fb00642e385cf002216741ee87b100f218ccc83821d214e64dacbdc3ed07de55c42b181cf0f0e4bfacbcc3ed07de158c3bd83dab2ef15cc5635973a19e41f416f9090a28345048d882e920d164de19282b2b1c328dc0b39570b1b7026c0fe8f62a8e75394a395851b0a215e42bf8abcb0a325c42b8896ca8e7554ca39895912aa38e44bc54738afe28ec50b8e39159d225644a85810afe2a6244ac9650af625c2431d47310c62252be9c13b0a414a7e1f583ef0e1e1c3450195d114a5085610a8a6f253e297c49385ab1496126ca62ca4f0bb2171c53586fd0dde4672a46c537149d4f9e0358ecaa53f249c3d6929f266229bc2c48a5729aa25742b6865d0cfa26d4c9b879914d54a7ea6a801f07d200441f6846708d219f4062529182421be4be946e9871e05ac3a083bb0f361a2424e80cd0b36160477d948d1a721f8c331882d10c222a437494e128e65c3430286468b17162cc0d528b8a7a636a10ac21500d2531210aca63124e4a2c3d3821514bd4a2e4938a630b56292c24e80cd042a297c0f480f125ca2274a879532842b16ac5258689093a033410a80f10fae2314a968a6aa50b0e3cb0f421583c208544ae4f378b1a606a2d5c6a10b553a96513873f10e2295a2d5c3eb07da0384248454da9be4f9c2a68ea50b5617642e38f370dfa1504940c3e907de3d2279bc5ab1e6d3d2694f925f09b64aaa79bc5d90b8e1bf41f583ef07d204ec2908f372ef24ee279bc5d90b8e1bf41f483eb07de055479b97792502104c9324ea58a6e14ec56745abb03616ac55e857515a516aec0d857b0ade2b1a2a6d4df27ce25c4c2894df12e24f9c7a48911094207a429b83eb07da0fbc2d5889725223a94942928b24de15344b092538d2a12222a6c9710b2a0fac1f683ef07f611ec4b495d112aa25e4c7987a30e1e1e1445485630a9a25b27a4c9710a6e0facb9b8961092661447a450298f0a63ca7a4c3e907d64a449379253082640a40aa8f48b0a315ec4be502987de40a426e928ab03705ecab853e7a7ce2592a28c3eb07da1a0c344849114e54f9ec5c981b02f62a540bc8a2f039e083c54c93e7149e63843d5809530ea5144539849b018626f41bf9494a8a30fac1f684910d42279ca289850a7cf53e49f354bbabe652eca7b53e7b036073c05c892f30ea083c54c81e9012a0fa41f583ed153e1e9c252848b14e61a24233865d27cd61d61f583ed01960334c3a596da9aa64f60618d34b1c302e449752fd81c24bf2c5fd2c507b562e61f483ed08d162a650595d1152161d653992fd13cd606e0db8aa730360e7cc28c0c31379606ec0d820f1531606e5539571152a15c48b257f38e7e50b43cc86ef110a606abf5d2db2ad55f965e097d786862f3abe5c7af2f8b0d2c9a357c3af86307c29d8c04af8714f429b8c08af5f0e0cc5a5205a40a42fc1769234af4714f429b8cf2a1035fcc6854b6796ce0bec7d34b6796ce3f2c1728fb896cf0b8c17e908096cb2d945b3455d8f2a1574bc2c6d709910daebc2836b26e55e7eb37846eaf1b1afc360977f8c1e4f52ba8c4a12e2b14f41a1975aae230ea49f456cd865e185c38f965ead830564c96567d86964f12b27c53f26c13fde0f285731fed583e1c1961eabdb0dac3a75569812211427dec695326137467de8dd0aa9f15fcbd1839b2f8620f2aa0c6490c961e52570d7bf15c1544ec1f97ea9feb40d47e282e91fe9540e17a82ed2471534633f86770bbd53062c88c86a95b0ab4a898ddca9231df49a354298d3e177c32792fea82b155c2c853ff96265d44639469bab2a0f543ca426784ce1a6ca2953f1a38e4fbe08b9308a7871b4c264538b8116023432d532787560f5a958d0c70e4e4322956d2b125594c96ca9815ea5e30e8466650198efe514a80bd01909c6405a95dc64f25754b663be878b0d814aee6ee826d01160aea93ac0d71b893ade0b68eb6a48707942b985aea447193c1499708a40f07a4be55077827241da8e5c37b31c24e2a46dc8db20da0a0c7cb51c78e3e5e32897d14705ce3faa6e8cdd1215d4366b3e969c9d0f188474350c187120b04abf95ed2ad142b62ad8186a0171734802c5c50c5d40062ff87049ff3155c2644fed85d20bec17f8fec9f4f3e9c17382f9238d3e9e80582e11ff13da6386853527853cce1a783d69df705ac1c781969d8315e4bcf4ebb8d2a0ffc2474eb9b1524c5a75bc1e50ae665b4a9485509d6761a4c528b869d63030c0db4eaf8ba61322755c84310d2127434480cd2982033424e884310821f5c46080ef31c6025432e846c9d371684a8148278b9a171431a435b81aa518a18bc2c11136))))) (q (q (q (ReplayFast.packedGroup 6 0x41ba2eec0d90bba252a4a7c1531e3d252e4be894b12ea17642e389791b5e1bfc31186f1236917761a7871101b225d42d58961093a15b44be83dd12e20fbc9a383d70efa25e41bd83392fc214a4299938112d10366185894f01b252bc4a540d98f5e1a5c2ea8d5d25ae5acc06c85dd04761b024a7c7af003217542e78221043a522c00c85cf0442087498186d10e2216ac4b0897109361b444b894f906f65acc19981d50ada25e44a797e112f9253e1f583ef0a5214cc290896890531e844144789837e08543c483869053033424e86890c4650623c4c7110ada0f1c2ec80190b8e007c2ea85cf1052253c3c481af074e0eac13889811f561a0434b80d9284e1634a6b81dd0e9e08ec9868985864a08723c4c78913020d2c2ec85c714460e7c1a786ff143e261437881fd21491e26a7287891aba266c4c6834b1435266e1a58a16931b4d8c44c88c90696288c4ff8a1f0e820e249c74981869626b24a7c5c70baa5acc99386810bb2008c00f85d507ae06bc1d3827105aa3eac48f89ac905316ac2ec802312c22554aa9834b2d66252c4ba849d1052539448cc2d5123d20a64ba897d0b8e17544a7868103fa199485e41bf842a0e1c0df94e50e2216ac41480cd151628ac48c8e39150d20a60df94e50e2215b44148918927f44bc837491983c2176401182d51232247c50f8a2313fe1e643a0838f2522282a48fc34b02725244196491980460fb41f7816702da05ac51b89ff0ad60d2c09c9588905316ac48c94e50032173c1f683ef06160ef4414816702da05ac51b8a47145615ac39c877b0f0e290ca4783db07421e64387938f06721bc410e88e311ba0adc46888a905221cbc344861f27d628fa48cc3eb07de16542cc859b14fe29dc29f97d290530c2ca7281e10b5600642e7891911462364414812b0266263449f891f043a260249fc93f071e05bc5678e61150d26361f583ef148e290c51983390e1e5dec294852090530ef43e081cb0fc620a441a898d148e0e849b88a2e931b661c56f83392ef924661de94e503c216ac3f587ed025604cc48c80190616173c10e85c7002200642e780790c6a641c4c898251311260600c85c70b9e00444d280790c6a641a49fc13302564dbc1bd893b146605bc55a493b87d60fbc29f85209233247c48c83eb07de5264a47893b155d247e1f583ef157224eca47491987d60fbca57948f33061df429387e5146506fe38881e10b5617642e385d50b9e0fac1f781bf137227542cd80cd1232554c4d683bd2932272424d937f112e247c3e0812b0266523c4e0893b8efa149a48fc3ed07de05b40b589c510e226c248cc7110b5606fc4dc80cd13aa07842ec85c70baa173c4c08919130216ac4dc80cd03c2126c9bf889d25ca51c248cc9c90da22734344879b241906fe0c4801f0022031438885ab037e1b4448c891f31b6266a48fc09b0312007c00880c5003201e448f8ecb013601acad189a4923f4f9c4c64919a95e06fe388809b0312007c00880c503c215b42d585c70baa1a0448c81bf1f2e199454580cd093a03bc972889d26c6526456941bf813606241f683ef15062b6c1d1891f158221c40df95a31595247e0f0816d032e4d3c44c96d929322b2a48cc7110312007c00880c50b8e1754340809b12323d8c7cb866503fa269248cd8db133d2446a0b96e08fcf285cae88aae8e231c4449d86d10fce24642c789109233251c0088189123224fc2ec80230b8e17543328681125e04a43828121207506fe3d881be8fcf1c4449d936f06f60f7419987b12bea53944888923128e24bc37c8d8b0696247a388c711127e1f9c3d7939a8fcf1c4449f87af0fce06fc94688990fce24442d5892b128e124c9bf528d8fce244448c839d07de0fb4438893702da007c00880c503ca15b49a788c9032a5afc4a3879d0e7e1d843af865d050e416c1758fab06c2415a388c71112852456332961e8e234a3449187a70ada1f9c48881e50b5624ac24c85af113223249a788970d12166c15083df27a62454aa9891f0e22251a946c7e7122253949468918a7a7188cb6a528d87de0fb4438893702da0e749e9892e8fcf16ac495859b0ada0fb41f787e7123e0ef44a187a30e1e4a3449f86890932547c44b88a90e725a8449b873f128d547e3d1853d0b514a363d792d707b64a344a3548b9aba4b5c06c47e792860fac1f795d112661c3429987a32aa624542d5892b068a5f2c49f84990c465bcc2d44387842a0e1c3f397cb0fce1ebc1ed894712861f9c368893b0f5e176401185c707da0fbc1bd928d10e24b5c49b985112220b4c37f81e50de2522c86782e723bd4a361bd891f02de248a3f3c5ab12865c6c497893f0c4224ac24a83e907de4a3492a84d525310e1e10a87e7070d51cea398acf0f4e2b5aa39c7a10f462b2a853c0c3053d1f9ea3987e73036176400c801f0baa173ca8f86970f5e4b5c9a382710e9e036485392ff043a073c0ee9936aa3f1f9c69a54738fce51ccbbc85d90b8e1bf4c0d834f07ae06a41f483ed07de64ac8c891b12346151454a54738b8e17541f483ed08de52bc34047e787563ccc06195f50efe0eac1eb80190b9e4b2415d834b04390e1e10a98b9003e00440629473070e65fc04a87e72a3e65dc569551f842a62e400f8011018a0e1c2d59985232d1f9e2d5998529ca61443f35473b2f20a3ccbd47e783c2) (ReplayFast.packedGroup 6 0x124c0d58a8a9d1f1a3cc1d4e618efa23d23f3c3eb07de1c3438787e695571e6c3cc8ad68b3316642cb8aaa9a6b537c69a4daf87d60fb4c394d3587d20fb423480bb1a69362e3d686be9abb0e3c9ed4a0787d60fbc50395d114ed26a64d483bf0d1622b4386870f3019223e3d1899f07d60fbc398888f0d671c3c3594a1b8c42286a537c3eb07de1c34387998094d7267c4744a63955657445094a5f87d20fb42338d35052a11a252bc6891d1d294e0e6815e949f1e7cc424a4b87720efc00c89ee94670feca584a27957a21c451d4a03853e0a6c1d2827293bf1ea435849c98d121a2c53f85ab13dd267e4cf852d0a6a2a8a4cfc99f152214ec55a49c18b1e25e24dcd5211941267e294899e936b1a2c54149b1946621c4555419583c605b40ca49ad8e7e1e7c3af499f87d60fbcbe9499b813638f24c4c98920cd2636c8790669313445413c8f909303074c3ca4975850e3e724aed067044643824a5c01913cd24ee0bc837091d323a41f59181081a4652493c19903c26242476c5f32cb123a61f49172917b0bec17c90348fc704b425293428c1300b42f6966903fd071630481c48f1317cc0ff47138d161a2454385ab13ed082630482088e230fa41f7901324c640d426e92a08d67288cae88ab88bbb1974c92454d8d124a2a18bca6f298a0c5c32e871114be0fa41f685dd0a9a249a2eec4a50936298c0d58a4a8a9b11ac2ee80b912b90c5e527871114be17744ae88bd3036295c2b887890d661e742ca87130032277c1df8317115a22a444f883911ba16bc2d4875b037613442a843178e22297c2ee895d117a606c52b85710f120c5c531879d0e261c243f185a9113223243b0837b0a9922f63888a5f0f3a1c4c2b68a4f0fda293c2b687890d661c4452f879d0b2a1c4c00c89df077e239446e889f115216a438487e38a5214acc058a528f130c5c531871114be06acc2643178e22297c3f1856d0f120c5c00c89df0d161e742ee895d0e26163452b8a4f0d5e50acb7f88c5117a06ec41c88c92a191fb637c875a8fc71a943888a5f0bba2574c0d8a570ae21e2418b85dd12ba1c4452f981b14ae15c43ce87130b8e17541f483ed017211bc3409583291a289c2d4838928190c5e1f583ed09320c5a3c4c01913be1a2c49381e9094a50aa388c5dd041e25722eec7130032277c1df83e907da29ac94f87990d661c4452f8789071e24ec45488e911ba20bca7189b50bba078449380bb318e11a432e856d0ec117763c48a6b0f321c4c359801913be0efc94f871114be24ec474882f2b8e0afc476816b0bba0fb41f787ed02561f8c52981331406252c52b85890ac61e14a4e8331069a4f824a5c01913be0efc535929f0f321c4c359871114be24ec476878902d617743f6894b0fc60d4c0c485793039252e3888a5f0fc6294c3c4838f14d65c4c52b85792fe6293a49dc5970b36295cb898a4a8f131c4452f878914a6237e09d893a8f13237c0de878914d61e64359801913be0efc389929f07de0fb4513887114ae165c455887f28a9237e38983ef07da289c4388a5702da29ac3cc929f0032277c1df86b30b2e23b43888a5f0bba1fb43f18a533032293a3f1c12b12751e261f783ed144e21c452b857902da1c4c5358799253e00644ef83bf0d66165c456883928d61de440c88a90fc60fac52581ab14c661cc493995911be4db2389c3ed07de1d0475247118d6629ac3cc929f0032277c1df83ed07de16540f2857f291a16b444b889f115a58a475246b38032277c1f583ed0d061a3c2448a4a8bbb00644ef83eb07da032c0678927062f61cc52542158afe07943ce852b285a54a42d641ab87d60fb492940d981760a5a00cc0d9035600644ae83ef07da08544388a5702da29bc39f831714be1e741d081e52522293a18bc0d901aa0e1c3598316870f1a5c74a431781b206ac00c83b7136a0fb44ae8a6f074216ac52585c70baa0fac18b42158356036400c895d14de0e842d58a4b0b8e007c2ea83eb07da0ec410a89b504e2513418bca630d021994915922f08ea48ca10ac71301b106fe4ac897d1c72255200cc5d9004606fca7282d501aa00642e385cf123e1bfc10a821d27ba5d2415d877f07b64d1c147933302a636bc1f483eb1f7e37442088f1e842b0354a478f3329421dfc1479452837f06fca57834f00ee5c6c12541bf842a514c06a82bb037e00642e7821d0696247c1b083d6842b1dfc1ed83172ed61a5ca47877f268e36bc0a68214862f1dfc9a380d5078e00642e782b52f1e0ae4acc891e842b0fa41f58f2e837f007c2ea83b504e240641ed41ab86b6036610a8387037e1e2406c85dd0e2215b41f683ef1296163c0d594e507564c9cafa83330ef61dfcb5083171e66269218bc3171c723ccc4c4431795ae2b3c5218cd926c60e2418b41ab8bb20c2c01182d3035627544e88e39136225861d398be8357171c2c787110bb21754340858d13021c142b683e907de25844ba8aa7035645c24c0cadb15962b0454f839f03d21cfcc5a8ad692eb15b41f483ef12c22a9c46d91712ef206b48b549618cca0e7c9c495931531252e2c780190616173c110821d0b8e176401182d30e2215b42d5894b03fa25841d593271b5e641c0a986ff12d33fb47d349618bb2171c2ea85cf137227344e480cd0d1212740f493632d9e227411994429297171c2ec87052ef2)) (q (ReplayFast.packedGroup 6 0x1442322c99f0b5636bc0d589e7125e2a7ca99868b280515461f583ef2ba2267c2a088e88a1b166425684f707124adc38686ef0f321d04c5a875f03d207ac46e8937003258a46d789eb0d1e29ea256c16f09ee0fac1f78aa712fa12b4ae88ab9041e2b4c95b8f37158d12b60b7897d150e298c511816f12fa143427b86b3154e0eec2ca87a315462b1c0b9856f0ed2225c44288a9290a15442568a8b0b562252256c4ad0c8a15bc3b4889b11a2242c1ef83e907d61a3c344868d08f627ec56d801906fe0cf44ea888f0cfa1bcc26d93292491298e0b7897d1e6e298a551c16f1e6e25f2531c16f12fa298c543c20f15a5298e5638597144605bc4be850d09ee1acc55383bb0f4615bc3b48897114622a444a8845003225e619e8846912b22544fd47698f46267c74a85a88a1b0fb41f787390e865a84563416f82de13dc3b48ad303ca267c3d183bb154e14344bc49f7aba2150244ac68f0d162a2c0d58ada8ed313dc1dd816f154e14340b589f7112a1e843d28adb062e537c2c48ac714be267c3b481332f96288a4fbc3ed07de1ce43a19801158d225627b83bb02de2a9c28686b307d60fb41f78895151616ac0d5971313f62b6c3b98599158e1a2c4fb8ab8912b13dc1dd816f154e1434359816b112a2b6ca6f8589158e298c4fd80190d2e0e1c1c0894713363a5c4ea4a638b360eec34788ad1072298a44ac59b09ee0eec0b78aa70a1a1acc34488ad107222544a38d350b122b1c531c8e114bf237c55c48958b3613dc0b786b307761a244568869019a237ca1c8ab88a1b1acc4cf83eb07da0fbc2b685770afa2b1c56995710ac65c4c69a94df039a1e1439c8a8b128e2b6c293859b0d1212743d08ab9329222b20b7c189077613dc1f583ed07de1d043cc816f0ada22542bc85811a6a537c54a87ed125e2a7cab885632e2607340e7878514e661d4a2885270b3622b4c028a9082df0e3c27b87990e820d4c4cf85d9004614343f6977905aa1d7c0b788e3141623443988343123e0c5a286c5d90b8e1bf41f483ef22e20624286471189be1c42521c62125f527dec0b88e08fdb13dc1f583ef0fd927ce34788a9112e124c2d44979a77e22649a79824928712ac9e847ed8e1a1c3cc5447138d121a3c4f944fb87d60fbc386870f14c513de27b8acf0b2a250c44b84fb28e62b5c38989f712f222a4384899f07d60fbc3f6497992f22b0c39f8ade93ef0ee41df801913ed250e27b8acf154625e4561856f09f651cc56b899f2a6616a44a184991b5e2a1a4bcca431e6e25e2521caa309ee2b3c56f83ef07da21c45218741077613ec56b871328e616544cf83eb277e225c45487090fdb63cc47444fb89ee2b3c55183ed07de13ec4388a4315be1d043ce87ed0b1a25e40f2838f13a305ac94847ed89ee2b3c27d8adf154615ec2ec85c70dfa0fbc1f6899f07d6158c814928089f706ac54384f7159e2a8c4cf801f07d20fb4561856f09f62b7c3ce873f190e119c32e87ed11ca227c9df983112f202e44a147ed89ee2b3c3ce87ed154514360118011025113ee27b8acf15462b0c2b781ab150e267c2ec85c70dfa2b7c2c8873f13a2250c27d96d9156a226c44b84ab10fe22142a881c107f614324e8cadf0bb2171c37e84f7159e2a8c2b7899f07d20fb41f780b908d6197433e89d1143e0c5ca7c81ad22e1287e3ce839927be502cac7471187d20fbc92784f3251d13ee1f583ef2ba2287c27b8acf03562a1c4a1849b09f64a3c37c8aa289f706ac54384f7159e5b6444d8879112e0ef439f879d154615bc38881ad09ee2b3c0f48aa3133e13ec26d957729f227061ca831689f7046c551899f0df213ea388c1ab150e13dc56785951546267c1f483eb07da0fbc38889c109be1374926924b08f622a438498f293832a8c4cf871103562a1c27b8acf0b2a0fa41f583ed07de297cc798709115211ec80784db204913de4e094df0b122b0c46f84f71569297e1f483eb2042136c80644f7938253544bc8aa315be16042ec85c70dfa06ac54383e907d60fbc255942d111221e427b8a5f07f649dc279924094bf0fac1f683ef2046409c23a901c89ef27040d58a870f5a2a8c4cf83eb07de046c27b85b902aa0fec93584251e7d270652f89c115be48ac4e883a3155548ae917831726c248ac1ee80bb28352aae917801913ee0efc52f8adf0b122b0c39f8597155627042b68ad70e262a8c1f589d10cca563c47288dd107222a4a1687092ede2ad2917ca5f15be1624561873f138215b456b839b03c648bc4e8866529b148be52f89c103c62b7c1cd922b0b122b0c39f856d07d20fb4c63865d29b148ae52f89c10b122b0c0b68adf0e7e2aac2b683e907da250c0f0922b08d61974917831707365362917caa3317a4a42915ca5f1382250c0f08589158605b456f8aab0ada02549448317317a297c4e08589158605b456f873f15564a445514a5f95460fa41f69559062e11a456f8a5f32da25e41cd858122c94426313833f10053a7e74f9894a1c3124c24f8a828d670fac1f7870d0d6542f61d3893aa077442482c827b22b137e60f48df89d2b3a5424f8adaa06b0d2c7ce5019872a0d0c4234f9d8bb2008c7ce501387da0fbc45496290e7e289a7cec91f28260f5a752d10920b209e47c149cd87da0fbc45496290e7e276c43889ea935317642e385d50b9e601c4d489cc9d2b) (q (ReplayFast.packedGroup 6 0xe1c0d586ef1516123456941ab870e065c00f84f707da0fbc1ef847d1476292c3f38ad3035621c43cc8acb157a272431085970e7e4bea23ec3df08fa12362d584f7133e27ec6d781ab128e2b6c3108dfa88fb13dc3d183df0b560c640cb899f07da0fbc2bd850d1136227446888c108fa36bc0d5855110e213ec2468ac08aa3007c27b8a3f13b6348c491447d933e13dc0cb83190af6143444c88c9113623443d183df070e1cfc3af837b14d60c640d584f7133e0fac1f798f30a821c243be95d10e5a407c50d8333067a0f6418b43df870e0c640cb801f09ee267c1f683ef151628ac53f879910e216542bd850d14f6226c44b8899113e1cfc43f88d1110a2324cab875f06f60f7c503870d087b12ac1f4c50f038250421efc799133e0ef4387872d115a407c3538333067a2a0c7328316870f0c640cb85d90b8e1bf44cf83e907d60e1c0d5971b1e5e474cbec81550e2240421c3c319032e17642e386fd003e13dc1f683ef151628ac3778871251e29ec25588df14ed0c660cb801f09ee0fb41f787ed145e2a9c4388799152a165c39f8319070e29cc2d581ab13ce2a7c3458a42870f065c1f685d90b8e1bf41c39779250d0e1e2e7819709ee2a9c3cc83ef07da007c5178871152a1cfc2cc83190b2e1fb448185d90b8e1bf41ef83eb087a175437686e50d6649ac2a2926f0b1e259432286890d1a1a3c23e8a9f114a15444f383871092006449783f32da60e6c01789268c8b0c641f783ed003e28bc4388a950e7e165c27b87990fda267c456888310d2498432246b387f6191646f8a908bab267c1f5927308f61044b7b45cf87da17642e386fd07d20facbbc93948b330c6455383ef07da007c5178871152a1cfc2cb84f70f321fb40cb899f153215c4286889711462114454868f13ce406400c45518dda1b943f8431987720efc4a54197803e13dc4cf83e907da0fbc01383190fda28bc55388710f322a5439f819715321664539849b0aa224bc4b2859108d2025405d9351074626f22ccc5ab0c8a0efc4f3455187de0fb44388a950ae2267c1f4849b093224bc54f80b908d6197433e89bd143e0c5c1d394f8832f237c18c8aa707d60fb41078965032e29cc0d59873153e128c4974197804e2a441f783ed003e28bc4388a950e7e13dc3cc87ed133e0fec24a8497153e24bc1c389e7077e1a3c45688a90fd2220c41d8511301e06f450581972f960c5a0cbc3ef07da007c5178871152a05b42bc84f707365e940ca819706660d1c08d80952972264218cc5d90b8e1bf42a885d50b9e103426e899f07d20fac1f785990631173e2a883eb0baa17642e386fd07de173a2eac5510bb2171c37e899f07d20fac1f784db09e610342128319203a055479f45cf881a49da2ccc425204205547a245518b3215442c697790bb2171c37e83e907de49742cc855107da0fac9ca86b30956492c2e7858f0baa06ac53f91d30832128431a8f3b00ee24aa2eac5d521c229fa2eac3eb07da0fbc6d787731266175455746b387d60fb41f78a7b0b1e36bc0d58773157a24dc2eac4a5156515462cc85510bb2171c37e83e907d60fb41f7981b2ef249949ca925d0a8a29ec23481ab327916662a885d90b8e1bf427b83e907d60fb41f785990baa1acc38986ef12fa61042bb925b248a12ac23a8ab90ee62a2a389c3e907de499492e854512da1604c2046b38bb2171c37e801f09ee0fa45238a370dde15d493245d58bb2171c37e801f09ee0fa41f583ed07de21c454b8a4714561bbc9ca45998aa217642e386fd09ee0fa41f583ef0b32497492086ef08ea2a2c6d781ab128e128c56d45998bb2171c37e801f07d20fac1f683ef0b324e542ea859110e228ac51d8daf0356248c2528a3e8bab0fa42ec85c70dfa16641f683eb272a162446f86b3095629ec6d781ab0baa24da359c3e907da0fac9ca8a771b5e06ac49985d589462aca2ccc01f09ee0fb41f786ef148e21c456385910956297a2a8c5d90b8e1bf41f69779232114363d185a8895b0fb494341bf8e1e0cf4398416fac1e502c9ef401f82de083c00f416f895a13dc0b789650dde17642e386fd06a6008c1f4801107de04a416a8389037e489448f83b0803f12b40b7835309ee1764011801f12e22594379831705aa247c0df401f8b32143425684f7003e154471c8a0a803f13dc25685d90b8e1bf41a98023003e17541f483ed07de1bbc2bd86f32772154400c82d704e6477c89a8355247606a4234450d8ada13dc25687990e820eec4cf85510a1a1fb454c8a0b0b2a1acc322801914e627cc4f3450d8ada163428684f7095a0fac1f785990e261c24c2947138ada1c4c37983170b2a1bbc3cc87410776267c1f483eb07da0fbc45688ab11525bdc44f88d111ba16a480f875f0eb60ccc1bd838d0cba1aa43b983d908d61ebc05c80c327fd1c4e379801907d60fb41f787690ee61c4c4da89e08ed31bcc18b856d0e821da41bd94f88ed31ebc3778799133e1d7c47188d1203e0ccc9a346f38e8207acbd746b387060cf4bae4599895a13dc2a88e39142d14362a884ad09ee267c2cc850d155e1f9c55e8a170b5b250c4438d7e8a1b12b427b85510b32143471c8a0e8b33166427b84ad0f321d041dd899f0fda2a6454a8a91141619140b98a730b5a210c456868f13ce00641c189788b5b227c44188390b5a16a4a3581bd08ea) (ReplayFast.packedGroup 6 0x4ddc3a085ad15262a744b18a0902e61e6c0f0955e8b5b1dd4b11878b2b2e07dc0fc93770b5a241c4b58abf0dd3078437445ad91c216b40b9888d12a61facb0d491b928a24744908935125a16b449848d3951228145388a75145216b453c450991a614244a9895712d6258c2d6897a8a13142451a890393fa28b451e8a45077a1c543cd98188a1317242eb81f912061974340829706f6142450c8abf15b216b454e450983c214245528d7d158914260b583bb03c2166c3a0879b250a239446e8869039622a4284970c920707e47d598651386274c4d589bb0b5b1c542d648d3951e2adc518896715622aa439f838f0f3605ac0f0929086571e2c19547d59f1a09e483147759206234c3ba87d513d216641d747d593f21f542ba89e48fab27e43ba89dd0f3e246c4958be1107a23243ea89ac925f3fa483682e7228924ae3ba89dd03d6078c4f6820f12a1249e8938fa29207246c46989a703f2248c481911a924707e4add49039236234c2e485d712061a0248dc8d3134e1dd41c889dc9207240c4a894d5017227b448d84a122c1240e23294df13f227b42bf916491a707e448188d3070d242e0fc8299052e197404a8ec091a7234c48549198cba6192485c9f912a21dd41d889190b3227a2469c90311a653544f648d391a6242c4fc48d3914a276448188e906f627e4469891b016e62ba469c7410eea27743cf81e711a620f446487d50ebd24560fd923b213e0ba48e24903912a1dd44ee89f9120625440f1839b11a6210c41d87e9105a24644f4859913b20ec4ae3891502360bac3f349198eea27740f188d3107a23241cd85790e7e4e3c4fa49158eea27741cd81e302d6064c04a98ac9207240c3ba89dd068627d2481c0c31205242e2bd89e49207240c41e88c913f222944ec87410eea27741c189f10f52619432e87d50eb9240e4fc877513ba22944ec8383108e083c4f648e9818662b246fc5791359234e3ba89dd072a07ec0fb88d306660cd49e289d6914b07ec0fc83a9127522562ed85c90e05223e04a98648eeb07ec0fb87752cfa275a3f8cda920711dd64fa877513b238e44fc40d983f203623f6c79b12291f9e0fd8fa721491f5637889f48eeb27e40fd81f9217a25442ed80210b92003c4f287050252048437c912f1f9516660c2859881f3004409394cf2c06029407c47738a6e633a3b3c0110ece01bca8880a72a611d9e00880ff01fa034c053476582f20ebc0dc47638eca1d9c3b1401f803e57da3b4c2c706f11d46308823d274d1c4e289953c8e230dd41b886571c311bf606b80fc8dcb1a5c6f446b39fc63a147f246a7a33a1a367ef82ff20c5191602080788bb31e7cb6483cc8bab268c03589448b9f139c268925a899b138c27084cd24b9171e2bb85810afa35ba0c7c18f205d16ae0f281e303c22c9a2ccc1fb03f21d341bc458b83c6078449245518022075406d80df02c603cc0af450d8f5250f227dd49b31ad13de25294ec895b10347df447b8d1e53221f7c7ab1d3d0fb6147959487d7590414b43df82aa092a1c3c67d05310c6638a8942862f025414f41ab8afa60920cbc0cd0936501cc1840239c1e383200fd2e7111500661dc816d1ca1004600883ef07da007c5238871158e0c6400c8ab9095606ac0cb83eb07f649aa00cc011070e237c569401180220c5c18c84f70dde065c2ec85c70dfa143446f8022802313dc0d5859b0f321cfc4cf85d90b8e1bf40cb83190dde0c5c2ba8ea90032655c46e850d095a11ec454870f0e1a004494b83df11be283a18bc019063213dc3778799070e06ac2cd81970bb2171c37e801f07d60fb41f78a3b14961f9c4388abd32ae49cc46e901308f64a1a00cc3870632007c1f683ef003215d451380190ada0c642ba87510b0213dc37787990356166c2ec85c70dfa007c4cf94df2e360c5c27d8ac10d12188476196f6862f0fb41f788710b16256200cc317002317642e386fd032e0c6427b86ef0032143446f80230e7e0042011c1ab003e0fec1f683ef1361004600c85d90b8e1bf40cb831909ee1bbc75484ad0356143423d87990b361d7c46e88a90632065c2ec85c70dfa13dc0118011041e04a45378121205914361f5927280330c6427b86ef0f320e1c0d5859b003e267c1f683ef1476292c3f38871157a1cfc3af88e311ba2344809901f0d1e27bc1a18018862f29ac18b837b13820e1c1f784f70fce292c3cc81ab0b360c644cf83eb079200644f7868f2026233480f833307b212363be98f2862f17642e386fd14d60f7c1bd8023072a0c5c3ea815705a62d9a1efc3df06f60e54a92831687bf0fac1f789f6870f267c27b819706320e1c2bd850d1146211444d88d12ef2007c2ec802307da0fbc80c831707be0b4c23e89ff10e2284cb04896112a911f63878339203d0f7e4cf84f7032e0c641c3857b0a1a228c4229019062e176401183ed07de0f7c438891887bf267c27b819706320e1c2bd850d1146211480c83170032227446088991192226c468889f112e5de43d181ab0b360f7c3b787710eea1cfc4e6847d203e0d144cb447d869652bc7ce8ac111de27121efc34b0ebe0dec1cf83d90f5e40d44d44387aef2169418c81970bb2171c37e801f09ee267c1f583ed07de291c4388ac70ade143444d88d1111e0ce41a1834514460c5c4d295d11e662ae41d384ab0b224a8a0d5c31909ee)))) (q (q (ReplayFast.packedGroup 6 0x328470e89588b5b04b4c56835701865cca1abc01703ee003c86d905b044a01e4781431387b209fc1df81fb03ee07e44d1897f130e25543cf80d91226436c70e910b2272032c0f385ad054a0d5c421883b039658a409583130e120cc44c14905920a26ca4acc843107609fc1df81fb03ee07e486d910b2272080c15282a306ae26acb1481cb0e1261124aac9a30706261a495c8e92e651006061829687b30f644d18951144207ec0fc837102f225ec13f8203025a29b40fb839321b50f660fd81f906e205e409683d908020e544ad47e7806a591a200c3a107b304b413f840107b2080c3f3897e880307ec0fc837102f20dcc39c89510b3228044d58a1112a6078c2bc840087b307dc82081fb21d207e41b8817906e61ce44a88599025a0f643f3833706a243b23f3c1fb03f20dc40bc8599131626544a4879f03c6242a200ce7b125653621ecc9b312fe270c4a6833b0af20ba42ec412d83f607e409680d91e6625544bf840106e61dec1ec4401825a03644aa827f0fce3ccc4bf820303f607dc4d78401058243a23f3c5c90bae04b4a7c80d90d0224dc3f349558b92175c09694f901b21a044a3495183f607dc0fc837306e21e14bdd494b939e38e44d7494783f2446a3f3c1f9223626aa096cf3302590e1e378916a825b251c3f3812d070e24c60fb8da9320d234e49b8952825b251c1c3827526de234c13f81f9122626744d181e90d1612940968987126225244a5959f125650aa4a5c56d0ae226540bd8eb092631d040fc838f0afe05aca61944f1257197404a829c825b129447c827f03f607b40fc90bd025a4dfc4a447e7928e0e1c2ed81fb0b9224dc6d486ff1262268c4d086f1125641c40a987e6926317242ed86ff03f641c4498815315ba5fbc56c493184fe07ec0fb907102a62d9c91e86f11fda24c450e4947a6de234c13f85c90bae07dc0fc94f90d02446c4bf89d3122e272c3ce81e9094a4d0c9b1937f2bf215b44a689c307ae05ec6d481b502a6641a49bc1fb03ee59f2498c20320810f6613f85db03f617240fb89d307b2273c37f834b0de226ac10190eb21f60b84823460792ae026c490425384a6181a495c1fb03f20e241d08987217a2522469cad111a607ec0fc8389074228e485e896e91a726640fb88d3138e0e1c564892b159a36a431190f89257266413f81fb03ee080cb3e8a1492330894781438783f20e1a469cad111a653e456448d384ea17242eb86a50cca1a048b44775812a2462319d04321e114269e2898288ff188c358440188020e241cf89ae8803274c1c28a4487cf0b0482b43598a0624c2195c0c330c909fe3ba832b04fe5fdc49588d30936251c49e427f865618cc3ba827f03f607dc0fc97f72c464ddc15a89130f161a0c3bf8787127a073cacb8379291e24840fc892503d60d6448b837f2222418c13d992086b3249448e8359128a0cd4a2383bd8af624b21acc37b11d224da13fc6330eea07ec0fb81f92c460ad43c58787039e565c1bc827f130e260c160913c86ab1a047d5427f8eea09fcb11878b2b2e1dfc1aa948f14010d563ba962303ee07e49bb827f06560d5453081fb0f0e0ad40e78379144a0d641998e8714cd0d660fc81f72c461e1c3c8877f26ee0f1c2e484012d710d56bc7962284ff0cac0f480e50b2a1dd428481f703f21eac13f83e706aa24ccad683bd2c460ad43c58683018e565c1ac8a0486ab09fc0fd81f9227a0d5488843e791a6251c1f3838315b10f9e06681e903ee07e4b1182b50f161a0c3c381cf03aa565c50c83e7067a2b521f3c7ab0772211ca23975b108615b42948869090211fc1fc843b0a4a15a45588abf0e2a04cc1f3427f8eea0cac13f81fb03ee07e4b119377056a1e1cc248a3c91a714240fb81f926ee2a0213fc7ab03d2142413f944b2b5a0ef4514859914f215c454443bd8ada3aaa13fc50903f20dec4698a2904fe26bcc568299012a1974a8e427f83f20ef4a8e827f050a414a1dec1f904fa0a0c829432b86561dd42848a7d0c6626644a38ac90d12166c0fd81f703f25fdcb1182b5127224ac3c5877f0f0e031c0e7959706f2285451c8359291e296a1acc3bd03f607dc0fc87a903ce44f488890df06ae0d64187831127f9251e0fb81f926ed18ce3ba81f703f24ddc31946e9ac1e534c37449438f3e6552319c7750a125fdc4a18633125624f424d8a808c6717242e8822103ee18ccc9449438eea5fdc110832b03ee2b244958da9325124ae19587750a12250c495893892870cac3ba8509094a127453e4937924a24841c0890e9267527ca25892b893224a248dd0f32432089c84a490783f607e4b964905870626ba27dc1e70f5213ea481c9b314da0e3451248d383f607e41b88373039e1e1c6cf47eb83ce295a374c9350b3224822d6c3831941142607086a11b3d0cae10787752c461dfc2db87752fee588c0fb956b03f24ddc15a80c70f16565c0fd81cf0f0e0de40ea877f0d06176c0108017003a003c2b685b90a521624264832b11a6246c2848095018a119413a829906f616b45478ab7146224144b386e9156116b63ba962303ee07e49bb82b50f16565c0fd81cf0f0e0de434185ad146a240c4ab45ad84ea166c3ba962303ee07e49bb82b5018e1e2cacb83bb0b5a25ec56c8a2103c205ac24e81330fdd16b61dd859b0eea588c3c5959703f207dc15a80c70d06) (q (ReplayFast.packedGroup 6 0x3722436c01110d90426008810893c300446cc49df802263624eec0112a29276e008995293b30044a5a49d7802263ba34cc0110d3123ae00888ea93ab0044a8849cf802258024e6c0112a8927260089602938b0044a6749c180224cf234fc0110d3d26f600895c4936b0044a9c40a78022029a4d8c0112a5523c600888f0935300449e348f3802223ca4d3c01126b104f6008813c934b0044970499f80224b8a012c0110049177e00885de93331884b0b49958ea616ea4c8c99103ee641c81c899902a626524ccc1f7320e40e40a98fcc9323046c44a81fb13223c7c11389979cba415a4cacfb7044e3f9a4c8c1fb03ee260482382e721d526060fd81f705fe40fa4bec1fb03ee4f1450049798df215ec3af49718f0e1b024b6cf73044e3e7a4b2c1d1130105be3cf816e8ec307943b043d383ce0f4a46fc39b11bd06ae0f281aa8fdb0e343f645cf89c6173a4b1c68b13bd2566387910892a30dec5b34947873639ea49dc7af28f924ae3d08f6892470334ca846abaed61aaa165c5db059511ee298847a922b5cc406c476982fa1da23c4c03b0f11242e3d59894920b5c646ef490381be3aea474c1131d15239e3d79330914b079cc6b44c18b3a36720bfc17f098120ce3d5970687db021c1f647d5804e38ba162c011054209fc9f141f583ea0b123b0c79d2a6d1d762bc97d48e530ccc39446ab8ca64c7230ac34331010b2e38c82ca8c0f14c474745ad8f325ea20f9c1f32cc9154e3d195d8870f0df4c5243718c2a49ea1aec1e330790c463d298028453008c81e905904523b92152d8ff20c50a8e3ea9110851b035c40241679eee09dc7b1412d8042003c09440d9854a0a342b6816706ba0a8c06c812d04fe0c44a6f8371049e28944ab8a3d1482078c34586650c421aaa1b8c5c90bae036413a8681054a059c1ae82a3025a07e48958665147a25cc53094e12b66539a188c2a5051a059c15180d904fe0c444ab857f14710a9613f80d9054a0c4612781f906ba442a152c0d902ce0a8c14682750b92175c188868129aa28e42bd8a2c851b03640fc8761025a059c1528a25051a0d7415191650b1e163451c8a3503d6534a152c35d01b209fc0fc8552851b059c1ae80d904fe07e4146950512ad0a36152816706ba0a8c06c812d04fe0a34512824f02d6538c41a8833105a1fa440c88dd32b21fb44928a61288253dc524428d854a059c1ae82a301b209fc0fc94e7108620ec41e87e926aa20b440994e3051a0dc41408f6704f6066484f858908c228e4516909909d24eca1b8c2a329ce20f4464838706ba0a8c3b186e312290a36152816706ba036413a827f0b92175c0fc912929ee28a41b8912b051a1a04a20860686e3059c15180d904ea00740fc800f0cca3d9c51e80c50627116c93a42a582ce0d7415180d9025a09fc0fc831306e204b406c82a306ba059c189827f03f20a945128553849e44a41c3c38708ca0c42189c27f12b625ac4ab873f049e56e40b99459106a20cc41689731072206441d855329ee0c4c21d927512bd0dc652a8a350f3e093c6569827050e4132152c16d06ba0a8c06c81f90f3e078c2d68e3c82cf0d7415180d903f607e42cc837112a205e415281671422254c0f185791cf616b6c9194d282cf07ec0fc83730ef60dc40bc85990546059c2b685b707b316b42bf83d882cf07ec0fc837102f203641c38095054a0a8c3cf816706e61ce41ae8e3d0eba1d8632e911a8ebb1e7c3b088e7108a0f3419e89768b5b25ac2b8896e87b315e455d42a5870e0a94188c94701b10a960fd81f906e205e404a812d12b60a8c2cc8a550af22544500816706e61dec39c835d04fe0efc0fb84650b6e471489490f714b60c44152879d1b050e1e1ae892301b10d7615180d904ea04b40fd81f907320e8c481893b12b50a8e06c812d03f607e453682a306fe0e5c522893b12f50a8e06c827f0bb607ec2e481f905462914127911f209a0ba437f912c854707e488582a3066604b4536827f03f607e41b8817912f6078c1e5883b0b322b142cb895114420dcc39c83bf03ee2b743d2870f11520a9486d42a381b209fc0968a6d03f607e41ae824f148a16641b8895102f22b140b38a2112f6165c0f183350546210c1e5435d83f607dc0fc90d5223e448418693c514410c3e39c873f0e82611a151c27f077e07ec0fb81f9066a46e48769121061e0a8c0e5435790764d5442183bf0196079c365831503950c4e3cf8ca129ce243a129c35d04a60d7a06cc12d03f607e418980d913a60d5c482839b06e205e44a643578bb617241c340d9862603641ab96b903f20a642e485d10cfa18ba1abc5db0b920d5c474897b07260e1e1c386ff22d50d5ec5680c306ad0e1e0fd91c086af0ccc1ca838703c61e7c48581f9053262b40fd91c12f4a20f446481e30f3e1974aa783570eb90e1e1ca85db0b921bfc1c3897686af02540fd81f90e721d041b98a39146a02ec33e9713124228f473c8a2886270c4c0968a6d0bb6172453386ff070d0c4e09689b3125604b44d98a6d114a0e844ad40d9825a0f6406c8a6d136628941c498ad025a262c05d835681b316b406c827f06260f6409685db03f617242eb81f70ba207e44e989af120a1e7c86d8e1d20b6442c10182a5044626ac1e691c7107626fcb1489558e1a601a2d6c31307b204b42d689d3135e245c482879f03ce) (ReplayFast.packedGroup 6 0x1e2cc80d906f6001c2bc8a551ab629e2003c79b0b320d4c06c837b000e2954187816d25222932029c6c903e5001e13f80cb0f361a2c06c837b03da4a94b138ca10cbe025c04c884310761fa43eb886926aa52ac445936d0556012c9c3880f000e0f8cb86890080a303641bd812d02e2014408f81bb00a628e44b78599074a078455d8a5b15a21cfc39c83d929b219741ab405384ea09fc06580d906f607a41538209023a0e945148a450d1e15fc9bf971f112e22649aa8861269e5404a5595a32846025c04c88fd04fe07b40298007101e4de4a7b411d83d2165413f80cb01b20dec1df88ff14922894347859914aa29b40b6857326fe1e74187811d28f5082606c837b289615fc2b9857d041228b2153c0d906f6255c2cc83a512f6256c1ec944a8377047c0288171025a09fc0dd89c7147225bc04d859903c253a455d8ad10fa605b41ec8251a69e65620ddc01d02e2003c062811f00a203641bd81f903d206ec4a689570b3225ac4bd85dd28f506ee0f4827f037607d404d94e90fa64b949a7889d26fe0824128857d1459094606c837b0332048451642098b322b120fac9af0b32270a0ddc1e90b2a09fc06580d906f60efc0b68573037626dc47d868f13a64dfc3ce947b0e7e0476b8f9609112e27ec7fb864111521bdc08e41bb83d203641bd827f01362444a74411f80a205c409680d906f609fc1df890f125223dc49c892103ca166c067868f0b3224d40b685730326245c4a2937f0f3a51ec39f971f2c12225c4fd8ff70cce1984454811d8dd6260421f811f023a18143ee41938b3224d42b9816d01b20dec1d28925128a1eaca23960905ee3fda028c171025a014448781f5127101460dd8171058603641bd827f077e07b406582a70b2a07a41ac867d30ca025407787d10fa64b949aa8861269e2274104816b26fe5b843e081931512243408f811d2a0252c4a7b805104a21ee2104c3c904fe257c104990b11a50d660b896e301b10d5e13f80cb01b20dec19a83cb10861f5c44780ee854f04b416181bb14fa05c44b7890915a2291c027420992b652bc4a441f58fca25120ddc17101b20d4c1da4171858604b406c827f04120eac1d38171128a274c5228a8915a2093c0f494f710361f5c9d594af0ba905c606c8209074e0eac096801d04fe0a8400b80e306f606ec0b88a7d138e28e412794f7102e20bcbe882c1126e28520b8c0d9074e0eac1e081fb03ee05c451482a71462471c4fe835703ea1c3c52043578e7e28d40bd8872854f03641d383ab02e228a43ce827f03d2181a0fac27f0d1e1e740f48595077e22a445688970fa20d5a0b8c79d03d209fc06580d906f61d041ac89b7049e1de453a85310b6255d444d8897113a21fc9aa882d25ca0aa4153835f2fa203bc0788777038205cc0b88029009607d4287477983f607dc8e38a051c722a121acc7410f3a165413f83bf03f607dc3478359103622b4a7b824f0ef226fc8e3894a8ef3176c2e485d70ba225521acc27f0f3a07a444f87d706af21a4c1887ef275506ee06c837b04fe0efc0fd81f7125224e448b89210b361a3c3ce8741049e53dc40d88171032227c434882f0ef252c4be894cb058206ec48e85b1238e0d62104c2c3025a03641bd820912722494a2583bd128908261048a6d15a22a2413f80d906f6292a104c27f03f607dc1ab873903d21e741048a491402471c3038a50841303641bd827f2b5a512c421883b0af615c43eb886926aa222c538806904fe07dca8094b129ee508cb2e885f0f8a4d24104473981b20dec13f81fb03ee296c53e8a150f3e471c6508aad108621a4519435781b20dec13f83bf12e6296c53e879f0b361a3ca4b8ca1108620ec41e886926aa2324a8094f7136628e41d489070b32271c39c8abb050222a4ac7854b06ad26ceb14870f159925ce13f80d906f625cc9a095ad2896210c2bd87d710d2222c3f78a7092e707a406c837b04fe29244b98a25075216644d98a552bf251ec44b889d26aa4b94a7b82812be525ce1a980d9075e0cae33e832a9297274c4a589aa858704b4161897304fe2a0456480d906f62b643ce8a5714c20eac1d389cb147a1d0412794f7102e23244bc8a9c94af2b2456c80d906f6512c2bd8a9c858724f40968ac915020b0c56c4a4ba68256b442187d710d2222c3f7c41d29610b0e06c837b2b4615fc04d944b139629841d287e51479013e0b581e10b3609fc06580d906f60efc0f680ef0fde1f443e99355105a21849a794f72846571ca808efb0326094402782c30af2047c3dcc7b910b25972096c20f0259291e04a98ae825b17242ed86ff0259290e122897e825b07ec0968ff2947f083c49c4a3b892e2a0251bd433124128bea198a38945707449cb4a27934a0572511c0631e9514361a181e70a19288604d9494943f15ec6094a1b936a06ca50bc0930cb209ba509c2d520e1284685282eb20e5283e06f8024941707a4c5a4a0986f2077c15693f293a31d044e84a07a9d64c0495e49ff80b619124fdc16d03ca39ca4fcc4a503d250224fbc51f2af61c5c16949f58ba2172431a487590ea22d24f9ceb9257a542207cc12501f127c629593408c27184c5a6487790ee233a443c39f271d153ec6488870a9d27be1a198b12c550046008932493db0044a1449eb802253424f4c0112ae503ce00880f293cf00446b049e58022))) (q (ReplayFast.packedGroup 6 0x14e44a811f00fe014c251899c80ff17442e4862f04fe225415081fb03ee09149f6815300fe24fa0cbc30d228e0bd482b405384fe032c06c837b0376080c5008a1903ce065c34580532b4e231cb138281135506ee13f80cb01b20dec4c5899d03ce065c34580532b4e231cb13828112fd047e0fd81f7023d065e1a08335130504760fd819280a307ec027d15b20b20ba489b401d83d203ba007c0cb13f1001e13f82a1002e0074071800700a2013c007811c83273b940b8d58d1dfd047e86b903d05d2439a007c59d01b2176c0fd80170b9217440078407092e29241e093611d1a4bb438284ad1ba101fe03f8aa50de22a8203fc6f90dea2b72027c051009e001c51d807f000e0144a6a811d892e047203fc051023e01fc0038021001e19f424b812914e204842ed81fb1f6e3f4c35e82e927f244ba03fc05100fe001a08fc3c9076e036208ec4a114f901fe24b895e80a30144027893d295e01444a2827f1252001c06c81fb002e00742eb81f70ba2244c0b889210b320e94228891703fa418481e84750406417c48e91c708150146027893d00fe0cac03f8925128a24a4027893d00a207aca6a893880a3245c492879f00a224842cc8907126a1dec3c3811d0ada15c4a6f8938823b24943cf80d906f62f8441e88c92c221ba203fc90f0b162514492879f01b20dec08e8599126a1cfc0b692911259014606c837b04fe093c9ab8be0809f001c25184951251001e13f8051000e01fc02781e901961e9c345886b10c21f6444b88bb01e254cc21986b0809f0144027807f1512001c0f4827f0f4e165434594452e1a047c0fa8193285650d42a4854b03d9064e13f80cb032627e420f96f0832709fc10481e90ae615242a581972be6064c972889d2f69065e1f281e904fe032c3d385950d1603641bd83bf037637ecbda81970bc6225c9a18029009a4d5441688a921b2094c15541bb87f21e9c2ca827f0d160efc0fd81f70a52106c35892fb118a22ec38485032cd64d5409581bb0555082621f81e901961e9c345936d2976206c9aa889f0fae22ec92180f12c5a1ac401485e32cfd07d6003807f03d201443d3859504fe07e46fc94f50b5e15242a58193012a52240f6c52907f209fc34583bf03f607dcb3a86af0c72231438485032cd604ac0ddc31506621494506419384fe032c3d3950f2be5047e03f8051009e2a24b869445000e09fc3d3868b023e206c462936d2c5a1ac42f18193083637e20c9d69b25de597208fc27f151207a406587d701e2227c0f6953280ff2514027c051000e03641bd807f009e0ef4499404f84fe2494027890f26fe227446088ef122e064c3f2892080ff001c0f480510f4e09fc08f807f09ee032c34586af118a1f5c0788869012a50ac2bf94350d4a17242eb81f903ea1a047d5827f0fde06ea0fac1e90f4e09fc03f80cb0d161abc46287d701e221a4a15857f286a09d40dd81ed883a5c3203fc07f0cca197413f857f2b3e025406589f900d21a2cb67861f03d21e9c9bf934303ee6194521407f8cca09fc34580cb0f4e06ec0fa946104fe032c34581e903ea206c155936d0cbe198c33287a70b2a07dc30f81ed10d61f6407880ef00d208b4025807f048a23e20f6d70d083e5c340f487a70836065a03fc83501b20dec13f83bf03da00a411690d92c8e1d043e488ad00fe094a0fac65f0cca07a444f87d710d257e407880ef0052511403e9306837703644af8a49075626da08fc27f00a2001c06c837b268256b442188410fae2304445843312c5001e13f80510d1603641bd811f019606ec0038a5b15a24a94b13865d0cca0254c3289c6800f06ec13f811f01960144003868b01b20dec107895b12f64a94b13865d0cca0254c32894c8377001c02880d904fe07d40dd8a8912be0eac1d389b7286628a20fac0d904fe2b444b783ab074e28bc4e341bb80a2047c003820f04fe032c34580d912f606ec1d2895703ea218445d952d12ed07d60fd81f72872259c8e389531c7225da0ddc6a50b9200742eb81f9001e03141aa894c823f001c51f890e809f036413f83ab074e28dc48b400784fe01443458007009e24a449089450f36047c0b8c937123a38e44a0411f82d609fc067859b01b20dec0fd81f70b1624945f08843107659ac9aa962902560aac384831506622472027c007009e06241da80d880a709fc065868b01b20dec029404f83c2014400380d906f6047c0278a8914521e6c4e88a70809f07840278ad12932268c35281f71b522b74a028828809f166c0f0827f0d160efc0fd81f70f3605c40dd816b0e825264484804f012a619432e967531c618e446287092cd604ac18a8331142907ce7f58fd305d23eda0ddd499147105c63528171130e4acc49841718f36078435280d906f604b44e8898e825b36a44c8411f800e062408ec3b101b1014e95287752c4d001e02880d906f6001c4a28053074a29b46ad8a8880a7001c4e98007128a078413f859901b20dec04d94e90fa64d3c562954d1549001e028879b0b320d4c13f868b01b20dec003805301960784ab081f502da1cfc94889ba80a71e6c06c837b04fe24d448b873f0af219949b588ee800f01443cd859906a609fc34580d906f60efc13a83a50b16001c4948935124a166c067816d0e7e15e4a698be110c6198c421883b107221a49aa88a9282252c4a7b860500a5) (q (ReplayFast.packedGroup 6 0x351421a8781074e0cac66742c18b3a028421a82c119de0e9c6678d510b42167469e859f1a8a1e04195d347066643041a58cb2858316742cf80a11a8a033cb628d510b4234f42d18d1903ba164c71a85470a020764a318b3e83b30ee4066894303ce36fa050d6c5086a06a408d82c107c636b405081d91cc60cacb6293f91be21b5416d8e568657594c75a84ed1ced0b0621a81a90aea1be416083a707765b1419587011d6a1354b298e7c8657046c0508da31b660b6cb7d8da68583167c2ce85751a020b041a18d6c858315d423c40cf89ee0b040678575065615b42ce81d30366030c63b44f7ad8a0b04067857506560f8c71a41d983b2055c75641d98b4216746b2852f1af1033e19582c1086a15b40ec859d0b42074c3c6859f0b4634a46ac8c6d0186560c1d581b319ae34046b796c50e821e7c37c84f706660cd41a08cbb182a0cb419787cb2df608046518eb51c0a033c282943689ef167c2ce8d6f08f31be41ddc59d0b42167c7ae87011cce055c75f432b858210d42cf857b0ade0eec1958c710756341a1ddc5a10b3e357a195c2c10a5615bc2bd843506f6167c638832b2eb6242c1998341112e306c9aa83bb066a32f21ddc5a30b3e34b43c881d90f1a0cbca9f820128463292195c1dd271a0f62160c4350b3a16842cf82c11a8a316c69d83ab19da352c6a481eb0a661c344f742c1886a0dec2b6859d03a60eec6a88c630186560c1d581b319a633d416083431aad0b0667a85a11a861eac3a181eb058232e40ec878d108e20ec4169339057e0cb4198832b0a66355a1ddc43506f615b42ce85a103a6164c2d185710e7e317468c8d3d0186560c1d581b3199e33bc08d96c5077605cc3cf84f7218232cc2c58201275e16642ea832b063a165423c8dc705d21c04702447989fe11d42818479302e15522eac3bb03b2164c3c68e63065a380c15f84790a0a57ac99c45998b42168c9d78e830b42167469e85a307f634622cace5709fe394a2c5c1d90b3a1e3419882bf267220c44108d9b1a9d0cae18e81571bea1c0419544f78b46167468c81d90f1a0ccc19a834119663014196832f0f960afc1008c992672552ca1144358ada074c2cf81b7018613dc21a85090a93318c2b88c5a8a1315ec2b78c70886b10d427b8e6d0a1215ec2b787810b3e0e441ed8d068a1310d427b8e6d0f0214242b8839107b633d2284c59f073e352a27bc43503a615b40db80c309ee15242848e6c8a9316742d0859f18ca31b42558c5c8a1313dc1cf83e289ef10d42b681d3036a5b1475044358ada074c0da96c5036e030cb03859d07b210d4737850909ee31741cf8d508a1316742cf8c6d073e35ba27bc59d0b4615d4256cd33092e2d5a21ac1d30ada581c1ec859d0b42167c2d184351a523624690443583a615b4b0383d90b3a10d424b8b3e886b0f641f1859d0b3e168c2ba8b3087c716742d0859f1aca35bc2558d5087b3168c1ec856f0ae2347c24d8b4487b3167c2d1831b0936384218dcb3d0af62d42160c715066a0b0418d83ce87a739a472a81a905ce372a1decdeb0a8a37c2195c32b1d7d0d66bb6843486af16842cf96c526b6621c6db4355802601e2195c2e91cb10c5675a82ff1be10c3e61086f1183d0b0e29c93be854f1be42c0875e84bb1a7c4f4422d91ca20e4471887f0879082666a913283eb19cc33c85de8377023cc97413f893612746a6412d992633a4600882b1961047608184dd0969027e4fb813f0a41014e2fb95a880a34cd4438401781365682003c00700a61a5400b805113ea1b02028c01700a622540fd81f70efa1ebcada81ba802f22540968051112a027c4a08017159a12840fa409f80a652bc08f809f0e1e04744928017127207ac29e89ef1289005e029889503f6005c2e896130a7e055c0ac84092fe9047608f809f00a652bc09680070d2a2254116811d047e1af4360867d041108b6a5781f700d2091430f870f10060a9c52d87ad045a0972153c61f01b20dec0f3988d085e07d212ec0d906f629b456881e7311a093e2949612845b03641bd86f10f321cbc46788d9119221141e98a5b061e16dc2b6938e823f07ec0fb834d2789027e0968053112a2474a57827f019628740fb8a010f4a047c04f824500d20564c4296130942285204fc0d906f6187c04f96132ea2285204fc0d906f61e946508843113e079c29495f7013e14fc50a412d80a607ec0fb8333295e4f14116812d06862802116c30b067204b2104c77b122904b650e833514cd01fe0fd81f70a11014e44a8053127a250403f812d122636a4104412d80fe014c49e8941112a07ec0fb8dd7048a054cc3b407f80a617242e8825d03ee1fc4489405383f607dc029807f143a4f141a6812d1341047e028834312f901fe08f80d906f609fc0fd81f700fe4f14199834d1b5226444c5899d03ce0f2c34588411182128ca96420983f607dc311894f320d01fe08f889500fe06ea08fc05304fe24dc50c868b023e28540cbc1e92515047e49b81f7293236a44c192b3320d014e029889504fe07ec08f8203032e01441a789a11b520824837905720d61c94175906702ae3eda104c19700a20d3c0fd820905d258948da4209a28e450c39282ff227e055c7e94197823e07ec0cb41f583f644f48ce82e920c5014e44a830b04fe047c101805283db3d8c7c082e91f3106ee1a88bd700a1) (ReplayFast.packedGroup 6 0x3ea487c62b03e924363be878b0d7d242e17982f7217d242614d8367053d241ec1c849718a124065868b1091ff0bfc89748fda21e461a47dd069222e09ec8d748f9abba456247bc5ed26464cbc0ff486384ea3eac431939091df5864469d32f1329231e14386411b2122ee048808d0b2522b68d287532355229e3d7945e912b25748a9488fa1724a5c17491d490c75814b6f485f86c60db414e485985fe401a423c2ff2471210647a860d0c6920a641488411f5209e4898484184f60a1c7be46558caa11422b0c56112c912b625684a131051efe4f285688b7f19041f285e90d8e4cac99141f1a0ce3f8c173913e800b41bc830906d207a41a483281f10bd219041f285450d8e229c2df88590f7e001223ac47510ad20d61e087af0aa920c617c82fb1fd520be7fa82ff05ce4772414cf6b216a0a048284825a0aa3dbc14090cc903703ecb9a8119139120660c0881782fa0092305c6950c15203ec2d849709422ff2401d2b9326263da3f8d8f531d91fbe37c85390af64aaa3eec68b2a591f6e03789cf03be034407a89c503651f4e22e92748fa312841f747c9878a04e40ef47c5ae5e0dca3e0c0d503bd1eee4b48a111f751ee63dc849f092a2c046d58bfc8f73307458184931b562ffa3cac86d0e6d1e469d8864f08d51e36ac7946928211e062fa987c8ef316041ec47758276626a3afc06100ba077a08ec6c702391ce62ca8715833a077a382c695100a4c04bed47038c221d4435b89bd0bbe1c6421a432587820c9419186310def023c0ef46eb8e820e3c6c046e9819a1a2490646db82f20e9c0d846d7a0de46d41198f148d9f19f4a1d46c98e3e0514bcc93f1004a27240c081de8143028450446c38142288a309c0a10c2506ee05081ba8d5f028450d469b81426592333c0a12959198605095128cbf0284aa0455d8142157231cc0a12f0918c6050869a80230284008460781423a32302c0a12d4517960508e208bbb0284cb045db81425c5a2ebc0a113b5175605086da8b470284c1f45a181421b5a2cfc0a10d9d16760508fee8b330284a18459581425ca22c9c0a12621162e0508f308aab0284b924553814253f22a5c0a12b95151e05089c08a0b0284ae64503814226d2280c0a129fd015e05080568567028415944ff81424c7a27bc0a1274511e60509336888b0284989443f81421b0a083c0a1020d10d6050879483bf02840ef43e39e7a64221ecc7992fd90cae923815e83df028451184068143028419581ef0b42168c20684212d864f2c744432b865616742d085411c750cae050840f0656391421380a087a7016411e94788143028471f8e2308be1e443c086bf014238fc71183d308c220921e9d3cb1d46388c0f783d32c6639121e9c1ef2dd2106c74143bb8b9a0eea1abc5311a8107be9e58e3b06ae07bc722842d1b2907be3dd81ef1b1d0ef60b68ff6877717143184357886610742178e4506571eec741400181ce000218ac10b2e550b2e01f812883df107420a8d948393054c1224005888a00140e441dd95ea2bb42b88aee83b318843128b6a83a7179401c83f2827f0d1cb39412f8bee209c38140cf827e3462050c0a1025e033cb72412f8b3a167c2e3812f0ade15d45da412f8b3e16742e38bb10af62eb2067c0a10b3a167c0678ba31749033e2ce859f1b9d02860978e2b03b204bc1dd856d03a602840d980cf08ba07bc2b681d3014206cc0ec845d065602e46fe8ded1bfe1d4c1ec81dc83df0bfc709827b1d8907662b681d3014206cc21a812f06f6076422e8f4f1bd61b541e941dd8b3a35420ecc56d03a602840d98435025e033c13a837b2a5e38246f58e9d04f6382cbbb83d2825f04bc1ab81d9025e077421d856d03a602840d980b90b3e168c1de8d17167a126c6f641d9825e07741dd859d0b3e35142a281d906ae0c520eec3bb09b23a4c19541d9825e10ecb6383bc825f0eec2b681d3014206cc05c8095019e10d41bd859d0b3e168c09781dd0af615d46948b4b019a0bcc0fe8c1503b234043cf8b31292907661dd84d903b107761dd812f09b215b40e980a1036602e404a80cf086a16740ee81ef1a1a0bcc0fe81d9184107be2ce81ef16ae0dec0f382cb019a03bc972884105e60f2a165c59d0b4634ca0f7c59d0b4607bc24b8d3283df16745ab41dd825e15b40e980a1036602e42cf856f16a215bc2cf85a31a5a15b40e980a10366025421a837b019a126c1f1856f0776136427880cf0b42167c17981fd03ba33dc2a98d0483bb0eec26c859f183607661a781d9065504be09783bb0ada074c05081b3017216742d08d51168a350c1ec81dc83b35b1c731412f877600dc0f783e50ada074c05081b3017202fc05680cf086a06242ce85a10b26167c2d18479167e34646a28d3d05e607f42a2843f0a9630141658cef03b204c409787db02450b2e2d0859d1a7a167c6a283a7199e4304659834905964e947314479877615b40e980a1036602e42cf857107b25b4459e81dd85fe0bcc0f4974f03b90f8e3d59494877702846dd41dd8b3a167c0ee432b81420cac27884d909de3ad47408e7c8657376c26b84ed1ba63a046e142c18a6a34f20eecd4f1a9215c46ab40a1886a06a405081dd01f60f6471840a18b3a02846a8832b19de10d40d482c10b42167469e81dd1c76055407b8b3f313a353a195c59d014235442d08d3d0b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140407f89110d6a09d41d9870315ab4f7456a4ad795ae1af258fc0430b292c362b78bb08817018c09d840a93b3542419789d900c6022493a840a95bf1184a6f455b88a2156c2384a7994f2275a56ec7c127e90c4e189840295af140456e8ad7054a641420c842511fa50845644ad795ba0a94b198ac915be5acc56b4adf884205644c64ad795ba2b5c13a85011582446c4fa89af076d2b76280996704ea2b5c0438e192e121a5c9ee86112696255601e895495b7397c9cc4ad9934a0094083815e871710346cb437f87160dfc5c3838d17312b5e13a8fab0a024da456ad9672fb603ea569d14920b20a148ac4ad1a2ba10a4781494b8d86252c0ef4acf9b4a391c1438dde92eb483c4ba908e959b10ac7894acba3963e92564d8d122f12b1e82d916704663c0a209c8fd31d263442098efc9583381c723827b1bbd277e047827104de05f434b89de86ff0dfc1cc8b8c87170e5c1d1838b19992aee70f8d870856390a280c5010d7a01dca53846331ed25767eb82ff22d5140628094a700ee118c31589850fe11406280823b27ba18ac31694a700ee257413a911b2c9a285c93a8abb31ea2b02562cee5084a417255dd1611e0610648af939900121094976915c8a03529c03b895d01b2092c120862d0c562aec23186b70d6a1404c168ac3064e19cc54f4ac3acce63b255dc077049618ac12094a712ba2aea55ed2bd31d92aee55d8abd08ae49d495e8ac195823b9482f841920c52b061428abf9e26466c20c9186957b080470087f0957745847818abb084a457255dc45724ea4af420c915e957346a41429066956f3b9482f841320b9257e3e097da9273257c49c4ab59c0e09dc6ef439d87220e741cf8b9882cf56ec0b3828304fa4122558cab105062ace835842d20cd2ac67ca842d1f212abe8d3842322e52a9613a964b1549236e46d905b1f0a0a1c8b4495da95e2572556c2752ea92aae8ca8aa9a2e610348c04aa78ed20eba552ce072b7a3692551c0391f6d2a862169176953f0cb4549877d0f164b724aec2752eaa529a485c95d12160bd48164a998b46392a54ac64d1009050e0a181d510092a4e4da832c952326d4a4e45558aaa4f52547cee1084a3b8420c924b201a137c9204a8182aa2a024e0c55313812a2e0ea866d057527a604797688c630f1c318800b0026006ccae89e89387270c2384a8989761942543c36105a2174cb844a8582f20eba541c65b0bbd2a060ab824094ff29cc1204a7d811e09c251ed479004a28f43b44a7ba79257ea53cc04302c928064ea89c901f91d1e1bc8747140129de2fb859f0dfd29d64dd903694e718442ce4a71b286639a537cdd90afe15c45d74a6da7de4c5a512c60f32d111e61e1843508f22892535c65b10d9299e3a3837892df26944b749af81ea00f44e780a5135d262e4c585e494c756bc4c8964b01a2077a530c03d0112279c4cf85050a45297e3a6979294b7167c7a74a578d86102a52ac5a1273929460ab81b2949b112c4024a4b8de2342a166c3b52f9202a405a953512e2535c07e8379059a034c0fd802492e31dec4b84a499f5e1c9c7d84a478692092a522c6c30811290e00d80e294831d7c10b4a3fadce101a51ec78506ca0cc251cc7b7147128eebdb84c294735f6c2e5859c946f1e141b2832c8f8b0ebc16487c4946b017410e496b802625aa518c6c3080928be13a83b6945b13dc10e409fa66a027a514c64b144b1d1c2ef496b801225aa511ce9b0e36177a483c9071a1528763878a1b86725ad2417cff5105e41ec8644a198ba609c250acae916422cfcbdf8b44942307a4505876f2d6d28362ba8d00941302fc0244a058ade15ec683431b863615bc2b88b4494031d2c2ef49fd965e126459f49f7abb64ab24f6c9e53069276e282939c93a706bc33849cb86ce068c1d949c3a82a11aa4e0c5a1023126fe27984f124bd26ee27484eb09ca49924dbd003242e137c90449b58e3a1c642ef49b3854209fc1e3826306ce26be4d281de85af174c16b49ab869e092a4d1d2bb056d267632785de932f0de41da43ad86ce0eb24c8c367131f023c6ee498b86ce077a4a9c95313163ca42068f2693171064212921e930f0f1c4d287c0930b076c07e498381fa076cc7a49818116038a4bfcb95071633224bdcde5245248c42089226851b118c22e828d12f525f60a581de92f74af47974711810e1c441354977810a03124b9c77b06e9197e30c8984864f08047008553064e197c2ef496f82fa077a4b5c01513bd25a66728493163d259e0e781b48a03036406a850113d9258e4b18399072e2eaa280c697289a54d4280922292c733d41d18b9092bf1a5cb90803d13be0f1c06c92230cce05f409e810f0ea20dd43bd86c092bb242c7e0495bae820e5c1cc8b6c80c3021c27f80610a8d255e2fa8611047a18d24aac0d5274e277c0be87c890b3216491a4953a44e3cac2099220929f26942a5494d847251fa4a5c51b080906ee04581ba929305340ef4945863a599a49cc03d00b2386404385cb127209aa4a0c7d32ea524f60a781de92730364012821f02fa0b1c388493593ba077a499c10b004924c63a9875922d524b60b6873f1a7123fe47f89969253015483f492585e60bdc837465593ca1952490c5a3004924764d2815e922f174c1684907867232a2480c90712012456c6f919a922755e4634491183b6) (ReplayFast.packedGroup 6 0x1af432e8023025a2f445e08bcf15ae295c5e54ad783d614f435d4a57a9be1eb4a0f8bfc91ff046c47f492194ae60446264761871e1d8235dc3950d7520ae6258c7d072a2b5a011c22110562484011861115ab41dc41a47f1a0ee2b72011c82b0fe2088449096b3025a008c19d8139065e2104a8481630f1617d46c585408047008c82c47f1924220ac11087f10c2219b441ac2011c0254d456e47f1844224844fa87f102720f149ee882b0dfa04b407f80fd0b46034c9cc80b5004a20d4531cadf31d920d69cc81390442659c70c883514c664d4486876906624d94c794a6388c663b24efc3c50d6e19cc0fa89b50aa60cc248cd05b1232436a41ac94132051fc6490822113ea209c4ef882b120a64d453188a1106a26a42fc87f094c708841a84a618da604624efc82b124203fc23186b504421adc5b349d99756311a490c82b2696248411094eb105603fc35e84631e5d273e34b87f2924320acc8349139f7e103c6e848958f0a288a415c07300de0884415889507a6659ccae944d01aa277c3e44895912a0884415963103ee01cc037891302722764490944d01aa1f0404788eb15aa273c0c38ddd0226582c1964921922620ac0fb8895044251fc2e585c1152227640aa813900de01ccb188a612d6604b435e8a630f9203ec089892094c70884a3f85cd03ee03445d283af1e9e31045318b6d868a0d046254a63ac3a47ac20b91e293b3244c09c8895044220acb1881f700e601bc4ec944d01aa1f040478ad893b30884415806f00e658c44898139112a057c0fb947f0b82172c548810b139200943e485a32e69244e110882b14c65d2c0378a61112a5acc096821d0676276430c814f1226454a44ac14d044220acb18807316da0f4ccb3889496db20ac0ac807314c21af4b8192c294c31f4c95e49d9844258c4039806f043a085c2e58895a89a277c3e0482b96da58cc44a8fbd13b220ac38149d982b21c0a44ac8952c260564415489598362254415cb6d10565acc09689d90676304c51e49d9829e08845b68841065e17d44864895983622545b6806f183620ac9cc822132ce27d40968c6912261df496e886c90575acc11089f52c664f74039806f025a5cdca2b8a610882146430781550a262764a1f9171105530b61b282d0983705645b6822100de29849cc8c15ac661c0a530c9f501ae49d4b9b94570882507c3be878314c12db60968b6d0f161a4c34a903902b25dc4b60961318d12db681c81592e9604b4554c94132591f4ea2b87d30d791c0e5b68703155120ae6188c45105630a2058c75f0435029605280b10049304eb1997531803452c206914c97fb1af4360845f100521de6198203185513d643b84f497c31e8c37a93c105852f661c78c3a9283250429b853b18e92ec65c0839b18f90e061c09694975f0fbc63a4babaf9e31da5d1c4171e89295e1ca839317050c4ea6f860f0626295a56bcc4b18aa5ec463a4a6b8f0a29aa364c3c50d91141628284c893ab05f44ea49138a52244a048c7c90122275219dcc2d18960cec61b4ad587862e8a558c34730fd25beb0284c714bd257e100821912af380427b494198c214f462e45018de21cfc2ec43778aea31b2096c50115ae04b423198ed06ee04b44c2860f31e904b61bb8501025a53e406c80f512ae250455a80b901520dfc037803d12de00924a0c50115ae118c096915d22c22504206915e92832b5c4a0850086ef140456b846331ee140409694f901b22b5c01e897112ae118c4af80b901520dfc95c837700b6205a4afc50115ae255c231812d31f24584211915c92af14040968ad704ea56c449c93dc8a0303fc56b812d02ce140413a895715aa2b5c09681670c9e2a9413a951b30565cd44af8ab095ab2b5c09681670a0209d45d5895792ae2b525d5c12d22ce09d40b38ad70c9e5cd4c159161154a10b48b1895f92be24f25d2c217058e00925d1c81912792e4606c81b7037200fc4ee4aadabd22d8a40dd82b103511ee7919213046642421adcceb195e33fc23d8c8e859b10cc783412d86b609d40968aad29ae4d2c07f981f05992ab6556812d01fd2e361f195e4954f14a49a68c0c859b02e41664a57a8de4d7452b471b8842109c75345dd8bba65a42ef461d8e3618724b6c223220d162e4b68f64825b0d6c0968ad708ba49d423182750b165d52531c6972ce104b656b812d00e65c0a096c27530562b5cb9a8aa50f82298c03980fb06b625c42808b8d025a07dc5208aa713912e36a2b858b9006535a096c27530562b5cb9a8aa50f82298c5a682a306b64b6409688f502b2162a096d45706b604b4401974a825b09d4c158ad72e6a2a943e08a630546515c1ad850106a240e4752991f092604b45ec833d17d52e1e7cc906f04f244725b6d17f22de103c8ca4a3da0c6437c111914e945f41748bd82e922750d6e1ad8ad7145e1adc51e86b508c614045b3d78d31d928f656b86b7268e0f04280827501ea4f544a4836b106928be556835a8e9f0f0c0ef464ba1ba3c121adcad704ea03fcc15963306b64da453182a3169a229c2c5c42113110d6e56b891130565cd407f850106b65134517858b01f603445b3864b00e6209c4fa87db0b1a1d3c51e835117ae3a925b3cad70a021adc4888554969b3e1c82e827922191c0e210841522d90d6ec15870315ae09d41ad8a628e072b5c2fa864f03f2)) (q (ReplayFast.packedGroup 6 0x41647ea82e7226d2f9e7578450952709d45494bdd924a3edc5edc2f51fd52f0e17f905e9767418417f8fdc97570bf48374ad795ae41aa5d2c25907612a865d28aa122dd2e962108b9f884e46624aec95d20b51b2636481fb238d2d9e24584892b7e0754c5d4adf912a0b5256bcfe705fe46d20f9c8ff03e5191e31386471a1d2ae63238bf4953f5facadf47918b96170c3c8471d8e3a51fa541c42d15052a4e50b8faa89ab13549504a878bfa0fda541c415230913ae74286b309d646c253dcb211b262cfa53ac5c50d011d863b08b5e83b307645db862716d11ca639498cd22ae1c948ad476197962f443b08bbe94df2e7c578849b1765298e34c848e94c356744e646478c4a18845fb46018c02191a15cd63100b258bc06a82b891873f9c83582e722851f0e46187c32cb91ede2d28a6e80c31edc0304a21872e28824fdc57313f527862c097e693a30e244e842a787420a9a116c575045925e63ce89788033078c00c492181b227821cec39d124126fe27589be93a70a3c4e94a39851e2a1a487c2ad14711f7625187dc8b37166c48741bf8f4a06fa4ccc7a11331292e24a92be91e7292c4794325864a385a52bc6dd18591f061e387c085871e8c16141f58b3607d24c8c49d28891d16148899082ff1d140bf459b8b36001a525d7f7000d255e1008956937307844dc40198b2e0062523c3a1252117561e385d493370e5c4cd4a3d8aee5fca511c2871b21191e1f2864694030e24aba49f5b20263c24f7cfb71fa209e47af49df9572458a4e5cbb1189526ee82e9179050e3e1a4c3cfb71fd20a1c7af44e789c2139a485c90b1376405a485d25f24c613c480a44d392163fec26991f08fa73f6482e82e722750cfe01180070fa504fe09f8ca7067e33ca273c4e714e9242e26784e91ffd1e462e987908fe345ec82e82ff1fb1007e250801e8ab7242cb0e43558ab611aa07cc00b06a9029636a8a608047008ca5180230cfa03e401196330176008c05294df0f5a4c146c580fb01a2631c2c4865085cb0bec172907c89ef5aac3ce8d12827b0cb4c10813c814b008c05d80a486e32a4c0fb8328814b008c05294a2866329ec31a40a589ee261cc1580a5121a0dc41e283310c225cd43f849c7853622541394987814a13dc0fd837100461d9c006801b02260b1c4c380bb0d7a008ccb39482912b0a6c1b0829e86e3008c33e83710d791db65258d0c8dfb1e643b643718dfa0dc21e9d39f0ad50dc6011867d004602ec05286bd07a60dc2052c895014926c62d085228d9f1c3c4f7465f98122f6c5f645578226077a052c0a50176008a052c0a501f1027604e87cf2645029632f96b317ae0292192ce010446377a160c2c11a9d02960529633004613dc14d80a50ea2197c367846b121a60aca2b97532dbe155cc7985271362303419249b1980228f24aac0d91391177609d95790f1e177230ac70d0c2924ee5ee8c21183e38e45f349398f321bc439748d99e2a10a48bd489580ee03e21c3c38725e120d64cf8522905722549c047d393522a0a32fc65f014a1bf611f80f88cbf197ca7c83508cbf03e401180bb014a1d440118351074a197a336c08f04e5197e01193dd13ea659c3b3801b04e6629a318cf0f21c6089483443578a6e14f41ab459b804602ecc5744f78cfa008a096d8692e8503e6c318022814b528c011c0f9014a008c03b902b027260dc07e80ff01a2010c500810b0c622a7a07cc0a501f25acc09697648047008c09680a52d662f04beb80f9814a166c03b983709ee18b431580fd01fe54d44c280d101a60354a5b80f900863b1c12089b102161674318c673121a52722cdc023025a166c5e596130a7e1eb427b80a5283e5d9c6b9914c8b3704b40118bd1179e0294b598bc109ee187c56e44f7814a13dc011812d0d7a19745e780a52d662f045e886310f5a166a318c023025a1f4c5e180a5229e2ff424994df179513de03b824a87a7082c9ee437181fe60ac1e9832f06521df43c5860d121a07ec96e89de864b480c8fb840d23e50c4e27b821e851b288c21a40a5814a0c4c11c823b069a03f407f95350d7a03541b8828c8627029427b82011c020c4c308866d28f21fc441a944d0d2e5cd4042996712aa5c22189c0a5064a1af41008e01004604b45e88313289a035407e80fb1272272c4a44313825a008c05283250d7a19745e084f706261eb45e7859b95ae2f2a192c0a50f5e13dc19282390476291ca66953506e2535a27bc2011c020164a9a875e864b53e43d780a503ee0c4c32f944d0d2e03549fb83250c610c4e1008e0127ea51e44b884f6814b008c09680a5295e24ec5e8812d295e008ca7c8bcf06962ef471c8bbf074e2d7c37887af07820cccc258bcb29be584cb278bfd0e02055c4538bc52ece0c4cbf140a5a7ba0ccc0968a5715be08fc1a6862b0dfa03f44c280ff2a6a60b40f780d314c6187c41596ab16ce271c6158c3318ee311c62883bf0e1e1bc41ca859b0d1e1cbc46b88cd11b2220c41188a9108a1cfc1e797bd18da06f45be94552e4603e40528c65057e12f408c4b678a7a2d9c62697df01722dca5b3cadd1872315c38784932ec520ae4a0882a95bf295c30f8333004604b45e8835117822f3c37883c5072a2b745e594df2c261eb429f81590e02507cbb3831301fe42dc9164add8de214f4c59901894af295c03b824494af) (q (ReplayFast.packedGroup 6 0x2b9a1abd5b506a10b0616083570a7614b46b1461d87fa187266eccd302b905fe0bf82ce99a706840ef4c5b96422d141cd8ae886df077c1b78c7c8fd7316c3788cf31aa62d0c3f58d1c99872e9c2518ae898b733d46aa8d1f0fd62d12267d5d51849133626684ce89ab4c2c93c437d998633d41be8cd2899b133426a84ed18b5135626684d524c5336e1be8cda87130e241ca837d19b92ab65568c049abf04ec29185cf8efa357a267cf490b9e499426792a28acb05ec2b24a0d941a34325d6cbb50aea2eb26afc7850f160a322afc70705a604d40ae4115822a157a172c2e5219e0b848ef4b9d94de2bbc24e8b9c9ab31e143c5878f05191c6e70f871b1c6d044e08982d285830d5c1604c5b89ae496242cc85918b642fc17e8fc096db2db4bf24d49938a056a11ac5c10b961734b7c8a90845f08bc11a90ca996f5acc1d7465f8cbe0d0c19a8cb6994f625c689465f994e0ce4679413f827e197a66bd60b11e9183630698f693b335244ec46138c26004c00a8cd69a93352468683a3172535261cc83971769005e0f480169a5f4b4c69785de9a8b15048a94d43811625f265fc6c303be07bc06d8024920f241c19a8343197d0c461888b709a833e148b080e71e05019e4d280668e3326d447a460dad66350447a87190c1a07d44864d4184822f5c57b4d3d934a056a37bc08b0ded34a60069756866f0cdc694498bafb6262a69dc0bf015a269269cc14b1a67168caa34b5396a607bc2038013030d34b65748b3d0af22d12691c1e73119157628a855c99432fcc1ca8c2099272f2c1f78bc0991f45ac8b4875322c930ae7ca842b1d952f1e7af80e71fbd2bde8a58af71e012c1e57c975b16012b8657c8b0115c22c1a5c5d88931562b92544c023000e2a244d44af7884a453a553cbcb14f3128457b4a618c865a32512c39f07222fe24d8ca250bbe21b44d84a499e4a0bfc76a4a1f8bf24f2250dc69714c127de83a82df215d27c64f882f505be3b9a4f8cf2105b63be24bad1bb210a0ba48fa493b81820122469c5ed11a607fa3f7c6410c1114cec9f8d7282c72e2c61540b382c614cc5c680b307ba2f045e794c71eb2503c3e48bc7177a14d419e915286770cecc9345478c4a31e20b1c0b302c614cc2da845f209d058e05983dd1eb2503c3e48d2302c604dca0781652cf6151c4c699050a6610ccc7245338166584c31b44ff88be095a197c9570161064695e832e816702ccb3d940f19263d6469c40f7808e1652059d6b30166650c0b18137269a06446498aa708123d02059d67b281e324c0b28f591a7602cc96588730fde14cc1bd81a901ee13fc5e58bcd17822f1c5e28af7094a27c207bc0b3281e059429981a901ed13fe27f95d30cbe647c2958c0f15fe2fbc50f949e8fdf02cc0b2940f2cf63d6443992cb0322324c29981a9035a0e9c3808c0d127625d43f78bce92eb25d469e8c090af6309a299d40f2cf63d644398c930e0230346508c8e816702cc2998d2d1a6514ce0598a7906f634ec649853317962f345af8bc115ee527c2be8bc48a6702cc0b2940f1eb213fc3e48bd689ff23e427f903a816734ec0c8940f19264cec9a680fd01662f2c5e78bcd16be2ef45e3853315ed02ce05987010e5114ce29984a517a21c3c0f28a1a8167307c5b58c23160a02cc613497592ea29244fb49b393660ed253cc3d714f234ce6498163027204ec6994a7987ae036469d81911926059408d8a7911b62f2c5e78b5f323a59dc39486e3178a14e42be8e7f234e10ac7864a79810e29e269ed2a9218a0a1c7d64d3b83221af269cd2cb10e634d20c8d2cb0322324c9a68d35981a2f5c8a9482b8ce620aa699cd3317962f3c5e08bbd178e0cf429991529a672f5c81d4d2d83f2503c0b280f702c6010c04389a489ff07e402180872c9a269427f482b8b4220aa694cbcf06722ef23f7cbd10fde2f123a5c60f1489196e3a5865a9927324c5c64d2397ae23e2649c22918e3184483b8162986f4b046388c9322d50cde1a28337186d348624780df28f10cbea8484032bce185c1974a49a5620a1c5244cff8d4233fa683cef3083e42c267fc0e1057933deb1b846a99db002c976414182824be2675cf131dca0a1c7654cd7830e1b0a66ac36d030d333e17d91e4999311242334cbd85ea419a65dc2bf262d32e6c8b909699671d7ca3c4cb1833e1d7a657c579169532b624f96d4994b19943564ca385be415a650d503213a0bc48644c9385ea416a647d08f23ce0bec9084c7d821e0b52638d2c12291205e34c848886e70dcc1ba8263102d2c362e3857b161930ae6158ccb071e344a273c4e7121531968e691c90822475a53ac5d314e9184e30984088713331c1c48d0c98b70becc4c485990b2426a55ccab918b62d5c24e8d3298b712642528b3898a3495c17491c898770c7c1b181de92a325443dd496392c630e66318c4507362dda616c7a70f363542615cb8b172d184e9b986129837069c0ef456ba332106c8bf4109821215aa5d5c6a91fd12e260d181de95732d6c6bb849b1a6d155e5d58fb6821f043c2ab497f971225fcc8c4913922620ba323c64715712e9614d8ba5053d2f0e15c97488e9f3f6c5e191888227044c087874f05a1304e17f906697bb2f7482c8fd505fe456a600cfd522b60bac89b4aaf85f22aba5fecfab06c2236a557c2e722712a865508aae97ef) (ReplayFast.packedGroup 6 0x15ec5c14e11a732362a707c1f700ca0092706cc770b022df2705d123212209ec90a447b8402380481593ad0b3908be117847a98db5784aeb8c6c9c1354242a0408f811e0db450c8c7c9c0b3f9c2158ed09c074944b1d904e95a32b448b14dff8dfe2f726fecf4d1de20ba478d4df5ac7636a46c54df186520cb430c93f49bdb07ecc3d89c8926f034449b88f513925a943b483b48a8f5cfcbfc8546857b54f415e8cff30d536feae9833722a533561e287c9021e3352683cdbf1a0d2eeea9e824697632ec41cc839717750b5e1b082d72f9937ae788841d230936fe6f68df5083a37c2683cdbf1a0e37ac8634d079a0e0ba478e841f239d33560478cd48e9358149c882710e92158a6facef71eb537c6859928305d247426f6c41b0866341c78c82e91e8937ae17491da922f225448b89c68e6b188439a4d079a0e10cc20d8eec93ab02ec40d42b980ee58bc9d382b90f82172c53e47eb905e1fac7f94181830227526edd86f172d21de43b8bca97932f245e5857117a12ed688c906a813f55ec04f4ba1956a386a170c2e11fa52c26105956a955f3b44b568f1486e73f5c557905a8233001c012811901890aee15d80dd06e5268e8d5913f05d2419a0b7cb1716162c440b78b0886e70dcc4d1449b97422ed424d8af4987b30c46308c631c7230f2379cb0916222c2c58b86f31629372604180e2977f2efc5e88bbd1c722f3a6e3cc452eb631726e1d1f505d246ea24cc4990e31333633e8d6495db15d4576475b8f321d6a620c741308503a60f395ff01d126066e3919689330c9c54842fd8cfa0002178c2ad130108be1178f5704623bd2067c499019d0bb617e8ddb05e20bb48674be19a3a2d0c24e8d528233277408c44e78a52139a5d6cccd18812e7602e8dc2959f0e9c9c940b7816e5c42487caa5159d194e0e7890e8563194c158493383f624ca4cec1f913392a7600380231539094e3b782528fc71e9c3f143d393ca0f4a050c3c30141199e00d866694d71e2c535492d8af224b2193c1fb064d1ce60218738841308247974add86862b72586c53917c127f675e8b0d1759033e74c80cf13f929be3778b82893312642c08ab8893329bc5ce84a514de12645ce40cf894a033a666c391070a0e7c666492799e60fbc6a7436f9b92439a13ec6a101c20dba13bc27d04ee249a158c2b12fb537a61a6902a9bcb193cbed4283adf21c1c09c854a84ef0a0c13b8f7e84fb3db4829827d21351a7e34f92fe9bb7427c17a923a9ab31df46ac4ccf999e481417882f5213537665c693bb0451333e9028ccf211536ee0f497e885fb4b1c8f442ef85fa36ec7f582ef22d536ee17882f71fad0bf68a4915b05fa3f5245ec10f059d211e42388bd2ffe3f125ccc1db0f262012423d009108e4272494c80509161a7420446a78dbe045c6ec464588be3592000cdbb1aca000422a845f173205642da86a7166624a43224d6380b219125cccdbb000218dc1a886a715ae07cc18e9907314610c478a46b388663c2a275c4eb0d6646ac27891a48c034b6c97e8d62800336ec6b285fd00021154231845f07ee18023f5c42d1e3d18061a6824531ce1734afe800d05a607ca000c34d044236ec6b2865d066608e411d846308aa117c6e792bd00020a4495e800106f609d4afe8009001a376c59b8b33041e07cc1d882d30d8a420c15086010dea1faa000c27529e6063c5cc80012f21376e7ef919d232e13c43f54dcf847608e41a693011b16373a479d30129d623ca6ecca0f0d3220126e9d78103651bb65a08495165d00066e98b371bb21d5c3768f9320d200047874dd9a312106478a4dd3a33a1d5c8cb4dcf8912122c02e984e9b973c7c7f984311da518068da911d20de46248c885e70c0137267e682ff2079371e78780e71f2536be8cf8fe509be46c2026cdaf0099370e15682169b7f406c7aa4dbbae0a35925a5d2bd2602363a18dc31b169504161749142809b3c2c831917f232e44f48c58f8d232600b402681049b5f46748cb84d7232535966b297731b5d26d64da83509b6f5a442e695989b67283c2474daf9aca36b60ac8aa098a313748b74b9f98a242a2526c025141e2932550caa1173d304e6098fe2973f46545cf916e9b574624a7d8f1494635a4c5184c2b98563e1a5b2c3d50f652ab65b28aac80db00b403642b5856a599a6b2d8f70bea4b3a5cccb9915e92b9e5738d65084610947ad42b5a84a0ad26d4d56f01ba03842024da782ae413a6d1c20d0bad0ad615a92bd0b825e72112d06f21ce089478a4d9f90da55e2028c05105a12d9eb378b669b3b17d4ca5406780ce00926ccd907063a07ca5a5cb4b167d365e0f285b096972d5c2ba8b4a9b2b0ad4a754d918f461cc2521d35f0b2a290c094466d836e4e4c33640ab815602f401242e385c62abc82b4d8faa7a4c24b334d8b848a0d34b3349b5936a0d5a479c48b0912037cc8a42b5a84a4af447999450569028e30180290146591a6c4c1cf036132c610082171c0232c26c1d063233208cc7854cb199624d7a6c0c2c525fd35fe83491ad04663c3a6bed3810f1e357a5dcd37b1e9d0c7e18f832106df0dbc4b281de97332ee45cc84fb174135be850909d0e4a42926b2cf3b0862499a1c3ceb330d20e1a6b1d4eb042e1fcc02e84909ac3128424f8b02941f036c507461d8d321872573d29d24ae10ac7a644998932)))) (q (q (ReplayFast.packedGroup 6 0x35628b89da81a31d5c49891b6817746bc3aa91b0817338147ec40b597b2313203fc5e90bc646d2037c07f0172244403f80b900dd01de4e2815e80e7067c21f406f804601bca53863680df01fc05c80bb00e601bc03f807702aa051c09280b517221f6c0cf85d10b925a4c0f780b787ee4b0a03bc70117ba02ec03f814d00ee03d44d78b8901b101de03f80bb02b264340a9807700e601bc07d973501a203540d980d707ee117c2e085c3129a02dc19d80f70046151c36440f786961b6c5548bbe816f02dca4140d79b5a02ee03f80b901fd02d60d6895519a5029e1b088bc80ff008c03f81e5016901fe05a807300fe029c3c185b91c6e0f0c1e3871b07ee5c0c2e180bb128209b456040bb814e02ec48840b5930a029a054cc69188a364c62e40a7814e008c0f280a70a0a594c03f80a70a0a03fc9af8b1f01ae04b2053c0a900de02d406a807300fe0604150827f15b2006c05380770b2a057c09c80d5178603ec13382632e11029e150827f014e4da205ac2b9030202a403b807300fe03dc0a385951d2203d41948aa12c5e5c0c19d9039016a36fa07bc0a903020b0c07b44d3af86454a267c4d31b690ca6194871d29390ae6054807300fe0ae455083f72e0602ec2e187668573060405482b90152060403f80730b2a057c09c813b026a2a841fb85c50b92044c9ce89d4857301dc039806f00fe008c0ea80d101ae057c4998aa1025237c41fb810d2c5e2f5c26790390b82454cc2b853b0a5a5f4c608418181521fac150827f029a1f040c080d50f72054c03f881b20f22a8415c831d07ee17fc0f9481ba6d21fae054815300fe1fac07a894915420fdc2e285c90bfe060463e81f28fd702a43dc80fb00ee0ccc039806f00fe008c55083f7067617042a3947f0d924d844a0992d16191b261a886c918b2469a3dcc0a901ee01ccb8180bb07ee170c9b4876700ee17fc2e485c502a601fc1a887b9039e060463e87ea8f7302a407b80bb26d201cc1fb97030b8617fc0a987c901a2271c0f9476781f6034450146a3839e49c4cb540f780fe2a82054c07f01fe413c02284a7015217042e485ff144e03dc74880d730ae341a282c07f305a0572189c5ed28ce5862186ce01040209120f2c0770c6d076646d898f02cd04b69cc9250816b2f3c29d8bc48123359414f407f816a02ec9b4891100fe02d405d982b2e6a03fc49b88eb004618dc048853f146204b401181d8825b0fdc81c85c127e9024601188eb0c6e02d405d80ff305624dc2a08091207101fe05a80bb30565cd4b49807f11d6008c09681d98c6e4ae2096c07f016a02ec07d80ff02aa23ac01196c330ae144c29f850503c901fe03f802311d618dc05a80bb01f6034407f815500e60394b1a83f72e0617042e185c50b921a8cc2b89c70f72206c29f84c30b12076478f407f804623ac31b80b5017603ec07f8155126e260c4cb812d03ee07ec4d0807f18ca5894899830d220104b605a88eb017603fc0aa802301f6260c49b8073132e2724c15876706260f7453f80230c6e37c41638ded025a25ea53fc023016a23ac49b80bb01fe055407d89971306272418983dd0c6e2f5c8994313816a1d9c01188eb017603fc07d815513060344c1589370a82024470494c1097a63cc189877d28be2f5a4e4c0230c6e09d4087925511da42ea4cbd6350ab5260e31b96c330ae144c7ef91990b82464c08783f718a1133e31b810f027e455a0ecc10f03b2558c267493782b2618c05a48eba95202d2399c6210e6502d605a873182aa0564388c70117b90b0eb1a8bdc821f59b4c9c409180ee01cc0fb809101aa27246c2962f30f237c2048c0772c6207dc03788eb0122087496d85cd0c320b0c293409180ee58c40fb931701fa043c0488a068a0b393c8b8433bae064bb47d585c32fb50c4e7fe91ef09ba4802161c8eb0a0903f66f9931681a729fc12540b5816a0c4c07f802305864d1c1eb877b01fa4d2ca9a80d101a652dc0218933067663dc6d897db132d0cee05a953526960c4c16183c101fa034c9a3877b07ae1df407f94b7008624dc520822907ba115cb2984610ad22ab407e80d70046260c2a393b725310b0e18980230c6e63dc05a8313269660b407f80fd296e010c06880d3126637c4011965305860cec2a39156858703f4a5b8463269658dc2e197db189d02d618980230c6e54d49a58313130a02d41a58a410e22054419980ff0a52008cc838bcf178a2d7c5e68bbd0f421bd4387873111ae227c1618bcb0a7e556451884611e5d02d618980230c6e63dc07f80b506261c4407e80d72a6a26140a885290046118461c853f25da28c42a385c11e22461456a94052ecd30e61998c931afe0ccc7068c3899274edc64947118626008c31b98f706261c4407f84612ab2260a388c313004618dca9a934b01fa0c4c07f98f706a202d423183b701b2446c4e48711058e58fa4c1c0fd01ae4d2c01180e508c6129c2e085c30d462b544c197db320e1ee41524b0d979e2f145af8b0d17951536215990483cb30145fd8c0916c6301c0f2854c862703fc18990e51c2203f44c2934b2a6a034c06b94b72732010c748824114e6247c1db839d12a5384607e80d701fe0c4c87280d326963844c764c4f876e446a61ccc4f18710c4e189824a987330e46e34313a69603fc1a682451b163cbc25385c126960c4a706ce0d0afa) (q (ReplayFast.packedGroup 6 0x1c315867300c228a41389709001657f2030c49900c2002c04395fc899b008c598926905771064786406189320d6435a86b704f2166c2cf85530046001cad784cd049e20bc0308e4b00860aea266c4692c665c140b2449986b218ac13c86b70d6a17d401180070c9a177c2d084992722285c04989bd051a36a4adf84590e92114224cc5f506b209e435a86b70046001c315864d0bbe16842cf84550932088422c845d099a20a46af84fe905326246188c6106721c6a24cc3590c561adc35a85f50046001c4148673093120a61a68358903b07540af435986b21adc35a978d0e0513feb0982c086b313fc1ac45558d6e15521acc67d004658ccbbf8463103a3ce41f885f50c3e02cc19988292792640c22a8aff16022c14929880f0f460d6457d482980465dfc2fa800732ce367a40ec0230bea001c339977f1b3e0b0220ac415085e3c1a13cc6b70b7238dc1e0867d2c96381c4a0881d1bbe243c55a82791c3637846de481d9c6e2504231890e8287183c29981431361206e2ff84a6902b18dc9e4860c8fef01bcc9d47eb8c1e4014b1e47db847a1f6602c87cf807a01e23e5c05900f11f0603781251a5118a60378d388b7b586451187f70b7a18a23dcc03d2eea16623b3c1a9029234ca3adc3512ba24d948e3472d8efa1ebc1ab455792ba20c42ab46e7aa1253ac75c46cf8f4a1cba366cdd3037115a615e92fc8a9f0644ae845178066595c28b4511806600b4765450bac8e1f3cb4d418f82ce063c05144398a4a14843be87850ad218e21f7c03f02bd0cf61008e0119be167218fc31f0225079612580b2837b4cd4b02958a832f55accaf40a397022ddc0518b7d03ca2dfc3d681bd032e14ec19e8b750f72584c2db8b830a7e15b42c486ef16f22dec38683fb0e7e12ac116875b0a16197444086b910aa187c21c433d96ee028c5be81e516fe584c29f8b790e1a1eb42db856d0a76065cb898b7b17061cfc255822d0f321bbc3ad865d0d72187c396831991ae220c41c83e883cb07945c087a10c420c620f2c1e516e62ddc0518b7d0ee21a243458b7516de5c4cadf930126c25564b278b7b07f210ec5c085290ada2de4255854e86332ddc0518b7d03ca2dcc3e081bd00de2b8c35888bf118a214c41c8869170214ec21c83f9067a2dd4066943916f229bc18c433d96ee028c5be81972ab2593c2448b830ada1d9a18cc85311a210e439683f90e125dba0f2c06f15c6079c3e08b7701462df40de819717022e0c29d86210dde13d4c7e989327b20ccc19e8b5f16ea2dbc5b8971301c2082cae08cd5278906f6034806f15c62ddc0518b7d03ca0fbc5bf806b16be2e0429d81bd16f2531c199834f09ea2dca0dec3ef16fe01a45bb806f15c601ac5af8b8117061bbc0378ae31332235446087dd16de235c43d88830a76028c5be81bd06322dc43e5877d0b6d0c660518b7d063252945bd971316e906f60518b7d0b1206f45bd811b063237a45b841bd81462df42b68589037a13e227ac73511490fbe0378ae300d62d7c0348b8300de2b8ca578b7303ce2ddc0518b7d07de531c1a68b8116e214ec36743ef97022ddc5bc852d295e2dcc037989d15c507960518b7d00de2b8c5c087c116fe1eb4b0985b70a5214fc2b684250f7201ac2188b7916ea2d7ca57971316e62e0c5bd87a50dde12ac27a9616814716940f2853701462dfc28883ef2f962dca288c51116e10fbe1f7834317010c462f486e72651028e5c0806f15c607a4bda88a3108a2e0c2888b710de240645b980a32aa62d7c3119678814701bc57181e92f6a144444e92e5112e4d545b783110d164db40658dfb0d96028c077451197062e040378ae303d22872188d2df16dd07960f28b7c837b12ac5bd41979702065c29e853516fa1b345bc4197832e2dfc34b8b6f0d2a2dd40118ae30fb62e04341878b06222df43668b790e1a0fec51997fb10ca21ac5b8887f103a1f6428886cb037a08049d5962100d62d7a366c1972f722dfa188c19716fe1a5c5b7869516ea008c57187db17021a0c3c587a32be21b3444d889700d623449aa886116be1b2ca5894af0402107c5b996210621065e3ed8b810d061e2ca9688c5113e21a40378ae3032e292cb868b7907f255e4bb785292a662df23edc7b916ea1a545bf87c1894601bc57147b9892e12543dc419796ea1a845b780cb0d2a2dfc34187c1032e2df23e0c6a116de1a545bf86830f16630c5bc952d102a22fc10088d112560ccc47a833916e11d9e3e08b7883cb079425087668f8310ec2238b7b0e7e549a3dccb7f0ecf008c57147578eae1e9c7f84757983a1e8460f4755859e0b4400d8a1887173dec1c588288e3b452c47690588e3747cc476908e8d9358ec5dd40eda5ce03b234dc013001601e603780788caf054c4fa45e38352010c043828f0b9301bc06243598a6a1c341fd8358864310d4190869a82234e749cf811102bd093e12782c08a2f00cc0ff4061855a018219dc1f9134a0cea282c127024a07e401289dd1a850cee138826f058a152a166c1a922d50b0e006801500f1038e02a80e28573450c77f823320ad09fe566917884d70eac14f426784de09ac32b974c84c71ddcbca41e5893e2dfa0c0cbb11a260e8c5cb412d8bfa359207fc0ff08622e8a07fd28308323d6a07dcf4d253a107c93940f7975e312a07acdeb08360b3206bd8131891) (ReplayFast.packedGroup 6 0xb8e1bd82e29223076c699490583b62a6211ac5d1046923a634a8a888a67183c299433f8bbe113419f46c18d82229e08c86be85471bdc137419b83360a8c35e40f581ea3d02447cac90d6b1094c82464b85d60bfc82b456b9346064c2148a2e8547066ca5787af2f965acc01193050546229c0a996332ea6209c16193f905a6244a205c04725d50a8ebe594af03361ebc35f89cf0d264c14a7c96b30782008c413863527f217e4c76986b03de630c47482a3101e3fcc5cf8dfd02ae10a444742a3a692192c210842530aa640a0cdc19b2d6653e4a5787af2f960f043608827009a1554bc68f4f114e055c52b97f483371ad40cd93612ab2229c22f98f6833719f43498905295e1a5434b87872d6653e43d78911031e115422f84630336465c5e482a310da0544205856b23292446011880e920b24144538aa1295e5f2c4e79929120a229cc96802313fe2a0a482c7af2f9652bcc8389cf0d8103febb08d0681f703fc07d48eb89ae3b6a463cfc7118e3f2c26c90c2918f135c2788fc28a3314646d448c5a33a418c452c2f5229d21eeb76824a90db193c1488d8d131521a6307811927a9185e29185210c2e101a432c37b0372258a430c6550d3a520440248578c82110c42b92f709464c62401ccf109462c82369c54102bd19562e083f70d3a12243078aa10b9a17040ac81551bfd11964b384651b11167e8498417210d166e35488c688f325ac03c417f85b6451a028d33500a221c40bf43878486255c9f6418f8d821a54401416f8372063a08cc16f08ca04620b7c04d02de0e1c700820115010e1e35a86b70da6166c35a86b7009a05bc52d838702ae41c21c3c023000e013435b86b50c5604640b78a5b0bea06b423c8541070e164223cc67d023205bc02681ad02ae0f741db43878e2e27b2193c38712a50a366dc84dd1c6505be08c845f10d2166c08c84590d6a1adc011800702de20145cc81cf03aa2704507416f8cfa046422f862b02de535414686b50b361adca6a867d064e52641db43278aa6167c4a8428d87820f0c70f8dbd154a0ecc051828d081a10946c397451c490a366e6818b1cd505be33e802302de2a944808e2c82df1adc35a859b0b3e0c9a08cc04d0232004c01180070036002c35a8a4d2732166c43086b702de1684814886102de19cc2fa86b50d6e01340118007051a15020b7c67d07860f045d683af1c35046608c867d10c218ac2fa86b50d6e013401180070ce6166c2a0813b10da05bc00496dd12064bb423494c10caa2192193c55303e504662cd86730cfa218431585f50d6a1adc0268023000e150409d8d2f10da046423c8009002a01c4481827125da3604643887b02ae06740ed832701a521eea478a2b14b6154c1d7895090d7073c0d9416f8cfa046601180070c5617d42ef86b50d6e05bc04a84630232551c6de859f0aa6523c1db89508233118c01180070bbe271451585a10aa604620b7c023000e05bc43589c5037121ae01180070c5617d443086b50d6e01342a0948f10da11e41d7486980ea01220b7c16f0046001c31585f510c21ad435b804d0a82523c4368479076505be01180070c5617d42ef88610d6a1adc026816f13ca15044368865897625942b3416f8046001c31585f510c2013435a86b70a8221b423c82710d6e2184026948f0a5219740118167014631b40b7898102aa063a430c6b70b6d0c9e98b83272a111b4e2a9859a81ab1b4c06a47b783aa0cb451a42bdaa7a33fcadb82bc8f271edc6b5478f81762f4221cc57f195d034601286c3133e476421c40bb991e034405d41dbad06076c6ef8e4d05d238523c1c90502a60c92186ce0104020554b2981570c19076e0ed8783061a385a3c1c1db078a0f045eb430d878a4b3470082010f1e0f041ab41db8f1e076c0ab8e37061a590cca69381049d0c360ed81530619076e700820104865a140aa807100de001c3c981db0f061e3c43285b310c265d424780f310d1218671b878f10c121a69c0844090cb5a140aa845b1c6e1e4c0ed87830f1e16e44028861aea655e416045099b66321a1bbc50906ee31da42ac5df1063084c38c44e189c213bc27491a489c33f8c2708fe48bb331042ec482b80de001c69d482980de001c28189d6811701bca07808b01c5173e6d495be85631224158848a823302fc08c451faf3611aa27fc5c32c6d133664f8d511aaa37e45a244999e4a0ba478b431f8aa60c7a1acd0930d52422a13cc033050e5944b0c41438f4a0d1cbc4406183aa0fba026c67d09fe1ad435b827906b218ac2fa8499133a167c2a985a100c208ec95d8143047e147c22f845504ae5814299925305821334026451f89fe1ad435b827906b218ac2fa8499133a16840a180610476173c299851e8b9f116450b80930e9255ac643451f828620c227fc359093201840a1823f08c656c46d492508933126412b814306b2018411f862b04f21adc35a80230b36154c2cf84ff13ea11544148533091112660a1835900c208fc31586b508b2117c299925082870d6413c86b70d6a17d401180071056166a030c67d2c2612641ac82790d6e1ad42fa8023000e166c33985a100c2173c0a1851e80c31ad41ac84990c5614cc030845f1063093c555406189320d6431586b50a66494c35b82790b36167c2a9802300c213fc381882988c62624480888e80c30d6424c85f50046))) (q (ReplayFast.packedGroup 6 0x72cb09853f0a521eb4107806f004e1a5c0a184970d820c92013c1cb29be16240378007004e2cf424b828d1a2d009e18682890396537c2b696130a7e1eb4107806f077e258c01382bd0f3e0a0215ec06f03961eb4b09853f29be15b4144830d077e083c4b18027000e0a341e0428183c21cfc0b694e7128e53644cd8843107a026441c88c9092e0c4ca3640278e7e0af40138b4316322cec5878b210f321c340f194e7128e5364421883b0502197441c9355115251b4a7b868308762cbc18b86b8877f0a2415e830d0396537c2b696130a7e1a94037802704ea19f41788e970d060f0c5a18b2103c60efa1e1c02703c20f041df84971a390f0624b8ce2877f1e6439f839b29ce5364421883b107a20e445488c928da6314386870b11be2a342df432596862cec57e8b2118b61c343138ab0862f14cc929430d8396537c0378007041e2ba424b828d17350a260cd81cb83960a8418683172c9e128c24b8288862f083c0378cc3061a0c5c2518d54862f0c5c19294e719e10c96251830c862f0c340e5831709460c346a39713092e346a18bc83d1192210c41c87e9107601bc013816d0e7e15e4a3598c532b210ec9808be10f32128c54d8cf11a360ee41cd88df08ee563c454870b0b7d0c360378317167a2d145a187991682083c57481cb0dda1884980843b28da222444688d1108a0c34b278b3b3116585a186c06f168a0c34574431780de5c4c376430d80de539c59041cb80de072c5a0849506190af61dc83bf1911072e107806f0946125c6618c9b1a3635546a983bf01965c4c3cc8d47057a354cb278d551a8e15e439f8027039623941d0938e839734fc3d88d4702da07840e581332f8a32d215ec5790e7e05b40f0849710060af41cd894729a6266c421883d013220e4464946b06274d1442b430d841e01bc5748b2f168a5c4c6968b3d02da1cfc1868b3b0a7e593c09d85b9057a1df442185231072658a186c06f16822c6434583bf168a2d0c3cc80270e1a22ac468806f16822d0cc458998857b539c40140e580de050c0728b1882871eb434b86c10da2584c29f8529041e01bc15e8b9b1a2a2fec68e8ce3165e0784386862702850af601a869729be1624b09853f0f5a083cadf93012a7a184c15e845308b24f3c53b84410e9618341b6836705b3055c4a840e5a9be03940038c91051b1a543d693052f161b0496e86a708b2209c40b42899936173c68d4033806617b4285426d96d2026c5e642559b5a63da0edc06f1665075e5368e0e83a30f9403e96f4806b075c01a8e4303a2385c0ab8e37085a38b201ad653006907461e183c503b63854b2481db1c2a5a1c0e88db883b700d40ed94db05be39320edcdb929660744b1a803483a30bdc72640359c3e00d40ed8e171bbe109c71b81d102aa0bcc6dc41db83a2054c01a861f03a2076c4878ddf1c3e3804113968111da36e417f828d0aee3934727966083b7025436a41d1806a187c55d418b8e1e364203dcccd053500d603d80351c3e0f0c0e883c71c36381cb378e2903165374b26826d1c8e369431d85eb05121f2c14483c307821e0c6ef851706260e6c5ec418b8316076c12a8ccd053d095670d818b1c2e5a1c16c8e148317062c66683171b79062e13a8255031636f212ac3c7078659bc7148e1f1b7a377c19285f30a2d01ee03d824d006a07446de8ba1012a06c414b879a80f7095412680351c3e0f0c1e081db0f062e8414b8e431c36377c6d28e47061a17cc3c4964500f61ff43e694f1031225fc2518e2c84ab1f9c0ed811b0f06197401a824d1596387c6ef82551b491f9e32e824d006a074414c8dbd223602543e5c1b10f37028c0c5c18b1b710f860388075004900d601a81d79b72075cb458e4d05fe377a0ebce1505ce377a01ac3c703ae0f84723886d1c0e076c6d28e1f1bbe17cc3c18035121e07fc3fe87cd0fce06241e183c107610f8670f8ddf0be61e0c0ed8da5121e046c1e183c707820954703966f1c5258e428b42558be600d40ff87fd109e0f843fc93150f9a1fd497a964504aa1f9a186c30d00991b560ed8dbc84ab078499082552d3a1f9cb4d85810f363574af19614828318440a0448b941e122a334cf9701ce466a2f0c6d52001169e6ac88348b37264c8ce45878b4e161a2c1c90b137e139c27792aa8aef387c2748e368a8b63dc3c098ec8317062c70d447f9a5a2bd42bb8b5086130c8c52042ab8d160aaa182c7a108fd0c06182830102364ba2183c309060e0cccaa144c991e62cca20bcfe3082e109c7ec44179f6e105c1108233044e3b447e6849380821f2a20bc59b1fca17fc7f585fd1fd23edc20b8fdd08ae3f7c7af89870d5223ba20bc59b1fca105c7ed85fd1fd217fc7f587531f6e17142f086411fbe1aa433488b1116a4bdc44984c91fc2135c2a296ef0926160a264cfeb0992045c1748fd289933f949ce84c90a26150c7f184eb1ea1166e2fe8fe91f6e114c2308fdd1fbe166c7af4417882e3f7a4a6c3f70b8259823b3c015001a01e2084c77b02111ce60ed87388c53076c314469f83b61d9a2b4c0e10ad111160ed844485e31eb4982421d80ba0bc2096c67b025907de10e85cd03ee170434f82168e2b010c06281db0e2924de0f5806f1b7524c62e68b528fc707a43f1492b844237622aec55d14a91a9e360978c8ccf0f1c33341fb83f61a9a489ca051419) (q (ReplayFast.packedGroup 6 0x11c2106c0d30dfe594c316995b023218ac2658471029608440e7879b041908461788023000e0842265c62d0232034c2238cf684231a0c30380db01c2271410f8541041a03f4455846e841b0bc42c840d38c5a656c37f84cb2ca608f408c862b0a8208440a5859d0046001c486820d0c52034c38a420d921a150402180c30f062b0c10689cd021a041c07083e48f07008c34a86970f05132e37f80430232008c10782f10c5254643c14211808608440a293170b3a24ca1e9c3d30995255613a803b2a92263237fd653047a27d2052c0a50dfd252e562906292932af430645ef8bde634a4a3c0872b352096126865d04f62092139c01b058e09ca405cb6d101524f667c853d19f924d669d815e926304fc5fb490f8292051c0a580b2921705242eb47d58faa4bea477c7d52c510f7e7d581a9223500ee4ef81a92ba500de01b8aa320b900de01d80371fb1034e0ce8127024a020c16289c50a06034a1b9c15707bd0b8e37b833a85c30dcc17182e11f6d04f6499813c81a73d0c06948eb8366491c0e784fb275904c609884a1094631ca46fd24702ba06cc0e784fa917b049c1dc432fae0a055c32b41d9833a05e40ec42b385660cba2c1c1f3063a2f72273d21721220ba48df414389ce242c2c1814320611ede69d815c8e97052439c4035806a181c2f241418f6e4bfc0a0406380c60054021819d0e95021604180850cc11f663ec83128aab04642aa48bb8e823312455c409090a154a3e8c179074e06d23dad8cb2f8e13123d1d44902b916e60378007246e289a1f7c06f000e0b1412d83ee834b00f40d285948b1f01bc0038127028e0ee203bc06f000e075402a80db00ed13ee037800700ea01c41dc43ef934a077a02fc13b00de001c0ae87b5024a049c0d0805f141e1d2c30b85cd2751039609d83b907de4d3200ccc9d00323264072819b191201bc58c853d0fa1039664e8c990a7a01bc58c81e90f45006664f8c9d0f3201bc58c80e51922033424b820f170a13ec6448a210736356c64d87ad099e16dca4a8c970ada006227dc4fb0a7e32540728c91193a292c0cd8c9a89f7039427d8c9c8a6b18149cc44fb80de4d84b098c89068613ea072cc9d01ca14a429e8535193232544558c890b6a16e43be8c9f270212a42c79713170a325ca7397a1318922ae64e80e50a5214f49b08c9881cb32740378b1901ca32640f488ab0f47326c45d87a317aa0d1413147a3993a32641a7806f163212841eb87a318520e949938c9f190a1f945c247a38c4201bc58c87a32be2227446084a1194a327a45dc06f163232243e8c3430fa122ae34a80e5193201bc58c8c9d11561ebc3608bd512b25f1464048ab80de2c6464e84a119125c544558c8881cb22ec64d847301c922ee0378b1911763224a4c8bd500d61a9431b8c9d0c420f748d381591e2122ee0378b19094632741a184f4862f187c18b48ab872a327a31cc6070c7122a63de8d5290e71bc490d486dab86353a190c3610641162e12080b289af36bc2c58fe109ae3faa42bc2e7228d13ee6448c9b192213ec58c484fa6ea3fac4758ede90771bdcaca458b9b5e136427891a286130c242c54835906a088c118910486130c2411182311ee920d6868822b20890c267b8822b1ec100d601a8308905300d44a440d5806a0352068c03501a1200e01a88288fcf00d445d46f7806a1bda2aac0350aa91ee601a87b8864300d4190431f806a0c7a3e5c0351875141601a850480e700d4039408f806a023a053c035014d1ed601a8cdc81a700d406947b1806a22f2058c035016109f601a827c8f3700d46694783806a290a2aec0350ab91d7e01a89308e9700d465f432f806a0cba38dc03519651c2e01a8a548ddb00d463e46d5806a1d2a368c03518351b0e01a8b888d7300d44a546af806a2b62353c03514891a3e01a8a728d0700d44be4661806a24f231cc0351459184e01a8a408c0f00d43af41ef806a07ba302c0350d8506ee01a81ba8be700d435745e5806a19822edc0350c71171e01a86068b7f00d430245a3806a17922d0c0350bb5167601a85a28b3300d42d04597806a16722cac0350b31164e01a955c8aef00d42ca4553806a21ca299c0350b25141e01a85528a0700d42814057806a015a276c035134d10fe01a843e820f00d40834435806a10d20efc03503bd133e3d685890b6d12d657c849717d512c64b484a119c911de02d87ce8887351c6aa8cf1128e2e9a20bc9fd2bc2171c6d08d4a828713bc0a143e583aa623a1e3c0350dee09ca1e2cd611602128c60e4381801612c21bfc03f1d2102d61bf80a3070202d21e1d06b050a46ca131d28b0c42127c13143c1899e1c6a1dfc7af0d810ee601a8934864b527432f41f78f9207da18bd90720720564c96842d32510c4e3808221320e40e40ac992d02a62b5c1b78227084e106c82e905f061b01043fb42bd882e3f9a158cb431aa612946a742a38a9652fa146c19b06a10a268b0915f081a4572140d5bf142e0ac20e5c6952b7e34820cac7251fd5050e2768fea82635eac5894103806a0a8a03ec07102b50066a73883d1192210c41c87e910761e7c0f183b90b2e534c39f819528da631446f934500620f9403e93230d8e040c04e88b125ee21bc22184b5019a0064283813111521ed434789e2804f01bc00381cb29be009c5a28497051a347a013c30d0512) (ReplayFast.packedGroup 6 0x17b4031809f0c1219ac78688b7047e1ffc8a9878905ea45cca6d91aa813f18ec3208643231a4454049809f048258dc32b409f807e1e542d3805b01e5018e4aa95d280bf03f404f805f00264e6406d8dc480bf027c07e802f0c5a04643158023000e018c0869637031a017cc2e418d8232008c0038025008611aa02fcd2f138a016c02f40638c5603f404f818d005e18b408c8023000e148c3be93052ea6101c004801525da6174697805f80be018c237418d839a07546e281ee813f04ec07e802f0c5a046401180070a4a1e143c58a6b1ab258dc04f938b010e0984134846f0f362504a5783b311b5027e08c802f0a4a18b42909637021a1c5c011800701fa29ac37f818d00120974106923f08e252f4061809f04cd08360118007005e14843169637031a0434c2e418d81e6494207ec02f0232008c00380fd008602240c6890d0e6d063607e80890046001c021899f005e04640c683ff121a3704012418d81fa008c003862b080e00540318ec681fb00bc37f8119031a065c54980fd005e1bfc0cb862d0232008c00380930cb2285c6be98672ca6270a0c6c02f0c5a008c003818d0cb2367a0c6c1191f5603f614d8940813b3b7411e8429083a4032017c701005e04640c68949013a1ad415240d3a36e09ec88e409d813a046407e8467005e09d450b809d129218b4c76819732b608345ee402f8d4a04644a4818d01a60844772906d20de00bc4ca884b0bdd084606980fd20d1034e0c6822111da034c04e80fd3255063604e8119031a45e2069c0fd01a62a020c6c0fd013a2524316811904421a948ba905d1e0a17b4016818d04220b5c30481ff0c861fe488693150b761d64144915c85af088408c809d01fa45d482e89491e0a00b40c6821100462b24142915d297a014c3e94289804652f4ad487d28423417401186a522f6234c564828522ba52f43f8418d813a084407ec09d129218b408c862b0046001c07e87ad05e21b0448699350d2226a42c494d50e02063414493990806144c0f7875f2dba1b84c99836305310a264a4809d31d90636235956903de63b207ec541013a252431681190c56008c00380fd0d2a240cc9a818d02ae0a242c882d708b6112422580490bbe2934276848525a90b5e04e811901fa1504c9a82890b220634380815708d606bc2ab42898d2a111c259851324a503f6a578541013a252431681190c56008c00382d7069a153c38f9317032203f470484bd09763d0cc0489e50b1a083419f8791010e009449d83b7073a0a2216bc541027652bc04e8949023218ac486818d02ae1c0416b85910872320c0f944398a8204ec31583e50da2155a16bc701121a163416b852707ca1ae42c98185059e0ec44a842d78a2663b20c6c09d0a8204ec4a4860d041a056a04ec62d013a06342308ced05ad063631684a70319081e43a866a831b027408c855c813b02740c689491e1e063404e862d15b6465c20c9182813b081cb2989490c5a046411086a508c2114c97680092732027421c844d122a039c20c8f88889b1134073918b0fde418a226cf8b0fde3d8a21ccf090c823b2c5118ee4813b2524015811904421a9404e8ceb089a190421c8eed14463b32226c9491e1110e647b8ec908ea3bc204ec94900560884352843920be3e248be82870bda027221cc4390832462a21cc64108323e345119062840f2524316811925da00249cc8abe831b18b425381190046001c2b6862d0c5611b428a818d25da002c0068be7089a133c2ef84bb0a81063621c81190a0e063433487530ada11b428a850b0d4a0bfc2b088630b7622c443782070a865b7c14d8c57092e418a2b0c18d0a0e3e3c07391928a170634283965321ca2f1a21cc18d0a0e4394380859a831b18b4253894902323c4c35289490e023b2cb298119044233ac78a8995031a22dc6958ece831b1a944a48ecb031a04646759653005613c43a985e9132a142c45a87cd1126596c2c282ff1dde150c77185152dbd077621c81dc8abb11b428ac44b05ad141e283862d21ca4bb4004800b0a2a1df43d682d7273263ca28ac56d0a0e18b49768009114e1e2c3bf869523c216dcc7945078ada594c31681190c56008c00390e525da002c00685070aba145423688e90b6e15022aec56d0c5a04643158023000e1eb42368541082e113425d85de8a2b157438585db0f7e14542b0443988722d442b98b568a0f15b401194d52fe20c6a23dc50715bd0b5e08c82f10d2a594c4a4862d05ae59542a0851324a6123c2238453039e52dc6418a51082e450216bc119260a1ebcc9a9653129214a4315861f0e020b5ca12829b1f5611ec199834d0e2a0dec1ce95c917591c5601182f1260a1ebc2ad87151b8e5d1c8ce447b88f609022adcb1516162c4456e8b1685af046498287af05e2594c4a4862d0c56008c16b956b161256fca32930132b60194bc184530ab6001c4ab93851a9214a420b89b714290b5e08c9653129218b431582f10d2a64d4486895925da11b46e284b3001a16446f48d8912ba0b5c0f9495d922e07ca4acca17276219644e386e092af2c6c250890692931c0411f878382aa2f7238ac7150f06348c24b84a118860bc46234783892e128462a82f118e91c5624b84a1185e0bc461945e585e62f6a265c9dd0bc908f676b840f1db1083610696530c5a656c11e894881a7034cb2982118232))))) (q (q (q (ReplayFast.packedGroup 6 0x752395cdcf11e515863d48560811f073c04745598046156221cc34d08711c5e6cc8b8c8e2b362c125470b869a215230ec17f1b8513d641a891a8653128c27a426782720ca20eac5c10c3903560ea80d484bb01bc3dc4251819a346a118c2df05ee3ee2115c26704a208c412e42239faa088c118822b1f69088e7e482231f9d0b767f5914705ba3002262c4c51bed07760ee84a30f250d661ac90948e07597ca9e860c84a325b486941c38e061c543858c1e802f005c9bf81c304a2226238ac715083909ae061826a8e2b1c54011849f18451c2ea6a870a8e2b1284582470b98122dac26796131832309c294853f182250b4255888910f22782381c06f18462c1437fc4a308391bce0d781bc8ddb23cc18946e1885e3c42360c3a507ad1ad606180ad123a06743e088028cd7128468446578cae0d0c58e465798fe0ce464641198232055c02386570231082e599841c823300fc35a811904966534027803f0d6a090402186b9001a002c44a82cf15be082c33546b5808e1ad402186b9007e011c00680090c6e209c3068adf32ba4c5cb1d98ec8d7300fc02386b90c961ae42fa803f0232204235cc0470d6b00fcc7b404f809e05fc651906e86470c8c359c2ad03bd1a36108872c8cd7174c4e34669878a545c407464b8bea20522f7d53d1e690cee0cd90aa83f301bc0fc80870086551c4b0810b0696651c19d41f9808607e4061935f1d2220644b983da8bcf073c281881c827f374460085e5274204fa245d873000e122a008c3b70021139e2f784e68b7b079c27641d7aa12075c39b45598d2e1a54be34517801201bcbba805689db1e7c2ac89ac89670624a6f86bd12e21154a3a8377235a3e4c8349155231e08c42f385168787117c666436fae8e5d6214ec2e71da10a0e2c1836e830353ac3f9848e81b30f0c8b3408b80de04c202fc5ed0b79004600896350aad004602096350022054c094810b20e1004606c8011033a02b402b89c4802358d402092ed0b8a004403c805503010046037804125da1714b81963501b2054c0aa8071041e051c0c0805f0022022c667829d159624020c0c153050641c203bc1810a7a276202fc0770965016e02d805e81e704ec0798524883b10748cc863b232a1acc276919d2c6a192a20ec41d0c97192c276919d0bee18ec31c870289db13b434642198432239c1a844eda0c613b4334866b0c7646548cc81530d6519ae452919c8cd3536c276864b8c762a82320c06f13a513b631d841d0cae107431d89f5229e190420e864b20c618ec16d913d259a4c242764641a0c6467432088a48cb3183c305441d8c7658cc78585f9232a107431c917e8c97418c320914f05ea590c8ce464182a6594c4fa863b8e02418cca7870102ae2312204ce4f081118e630785128c6b115495c462d809a18b2317c157009a18ba264c3130992360a317c1530c5b5c1482745db86ee26042ed462b926e16ac5c9460b8bea144a304c7010df23faa2f7c33302fe65ca2b9c57331cd176e3798b0e8bab17dc2d3c6110a25126624c8ee88b37354c1a18cf08b27172c2e185128b0b491c0ad45738ed618da2b0c7a50f3e35ea2aec7cb0dd905fe17a817e830306044e5455b8bea092a2a4c95b2e7911fe696847f0b022bb228ad82916150dde1bb854918b9144e31a802f0c5d142eadf8b668a0f5e9c24b8c52897717e4c3694770c5d1226305848888f3013423c84bb0a0e1a5c4b589cd007a00bc4138adf0336054c5458351066217dc0f94507805e008c16144bb897658cc276c4410e0512f65fe89870c964b4225dc479005e066c0a986971516013448685252ea6559cab580e1153e209c18e854b076e4fe41ce87ba88f300bc34b84bb097a00fc23c44bd805e503c638930289770594529881d26061f243a844b38b1e2482243c81f2d1d11d6249831288b701bc5a2444d80de001a224c60f081110e603780070b82172c4184371b0120dc2204c85b005e50fa203d4b72ca61832201ca5730b218e21b5c2190c260dac4af43c184320c4a1afc35f0bca29221afcee92e3a3b3a19fc6452ab10b5e33e8288854b14f4af84289805e1af2134c2bf090d099e395921a84c3131ca84933484bb08ac823424f959e08d211ec139265905be1db816e842300bc122420d912e227441692e506be070c07841f180de0f120c6c059062503ce037800702764d349c0815f00b603e4079416198e64d04624413580ba372208cc02f049503f62708fd909ca45ca04ec0830e95017e02a8490805f046401794af01fa027402f862d094e594c3808847013e20ba02fc05f013a03f4a57802f023208848b981350e023de209ad06711da09d4c8789df2dae07c202fc02f2c26017a04ec20f00be04640b080fd295e18ac0178023000e0884a918135026e04e409d8409013a08fc69d88eb2ba6163426283c10cbe1c04a0e409d8e02569477582ff0139058610780fd295e18b401781190c3e008cb2984a707ee4bb40b0816526fa520400587011e721754ae9855b122e20ba07ec02f2c2618b4315802f02320b0407e823f00e2017c0c68407121a55e20c6d3050efa4e04b2a8bdc81fb0b04017805f2c19027e1d88895076d017e02f802f0dfe0904b29865680bf017c017862d047e093c833915305ea0b6c8d595a9227d017e01786ff0c5a04641108023000e1a9402f91a920ce) (q (ReplayFast.packedGroup 6 0x6a414d40b180760014092812701620fbc12d819d033e05ec14f956b2e06321a058c03b016206a4002829101a200cc09393fb062604d40a484ff078d04d6002813509fe619a09ac01f041e004c37b8505027204ec69a40d180665e7a058c0050186001401d829f013b0a4c327866c807700cc002801f024a049c03781a10076117c2ca809d0c9e0fbc1e3814b026e04ec701409d800a06b409283ea811b0fbc37b81390c2500ee00281252c823752019c179006600141d4803b06b606da01dc0c3000900ce002932702f2001400f8125024e083c03780070e0200ecb8185950c962e34c51808d04be271440186070065023600283a9080100ee00283a905321c040028179003e0494093820f00de001c12f89c50a06200c3038229314600ce8ad8e0917ad001600f8125024e01bc003890f011a001401981790a961c04507803b01220f7c37b821d0a0608a451281c318160b3496840918e020dbc5b6915a80770e9c1eb4033811a007c4878125024e00ec0ef82c50b460f7c092801f121e001404881270076077c16283af016202ec0d481ad0b4602341078189013a1c041b78c3d224a487487a92171f42425c43b857b006502eeac088f4813b02440928127003e243c01d81df058a00141d780b1268e398419b4091803e243c09281270076077c16285a3000a02341eb8bad22920f7c5b6403b800a067c1eb817b033e0684002801f041e2eb401d8b6d06ee47a201dc19f033a0014046801f121e04940938acb05c6174ca978a12800b04940029641011a06b446d8157041e1c0401d40358336082a002c157011a007c4878125024e083c002834b0e0200d4162843f00e6152c0bd81d9054655f41bb82e4806b00d41ef803b86de25048d540358b460e9c0fc8ace800b001400f806f000e0494093890f041e04d40e681de800b1c04352806f000e0494093801f121e083c09a81df141e0b140a98157011a024401a83df00760b8c37b8a17043a172c2e185d301a20f4c60682250c6207f4271903d000a081400c4035824a049c00f890f041e04d40ef82c502a6055c046818900de00d40d483af06de46c483791b71f320ddc2f6851128b6121c50b911c806b001c50782c50f1e4b2405d809d006a115c63b8c6301a2640c2958c6a826b067c0ec81348123055c0a9904f00de001c0928127003e243c0ef8a0f02a6055c29a9250811b0cbc1238091003e0494093890f033e077c0378007141e083c10582470122007c0928127121e067c0ef82c500de001c50781a9035a083cb598cb70e02098465886070e3628dc4e2808d089e11a42b2841d09662e1c5da8727038621b40fe8341122641a2130c2470122007c09296b3078606a40d6820f00de001c127826109aa15945eb86790e3115968aa8ea506ed093e380804e8163067c0d481ad003e32c412780b08787083c00f824701220494093890f033e077c0378007141e19cc1054247803e243c09281270c9e0b8a048c32f012104d60d0817902f62eb4151409187ae024400f8b6d22922eb45dc836f22b502460939703003e243c092820f00de001c197809102ce076439c8595141e04d4306820a8123049c00f890f024a0b140ec81de803f0494093801f0292091c3cd82c50342054c1a6809107860914b5885968787007c09281270292091c3cd82c502a6055c04887151e690d6e1e1829e85471c04151433d86de45aa123c01f048e18bc12380910d790a8e1b783772475091e123833d214e0cf4123801f069e05240a98125024e083c03780070e020a8c05d841d1572283c21f874b0a9605ec3518acb0bb50a8e00f8149024a049c0378007058a242c36a82a2867b0cbc00f424780de001c0928127003e01cc50782c5033e06a40d6814902a6055c048820f048a1c5419e8607043a1734cb489c5273e02342b2832f0e020a6c7d58c6906ee0dbc955401f803e091c0d48f32848f007c1eb85d70122049409381ad033e200c123824b0fce5c142364247824a049c2eb819f100606b412387e72bf9091e2eb809106b6091a2ebc09106e5163e0f581e916550cd665383350686330227bd53d027613da00fc01f0122092a27bc125024e01bc0038065257a283c45e435ba69a17ba00fc155041e01bc0488071000e163c0a385d7024a049c507801f032255ec16091530e0232f48d5401f818e051c034811b06b6185c254801f22a6104432b875109ee14f45a1886d31091d466a78d19167e5aac24b98848caf14ec29b8d311af22d5424b8a4e88235e8c840401f9636197c48386570a6e13dc00f95f1113621e465386f90af613e21adc0690e020b04b6191531636197c4838657003e13dc0f4835b0df215ec93e92af082239fa36ac06f000e368a048c09100de001c0928127141e083c017820a812302440178125024e10fc34188030aa61b54107806f2e4e082a176c007039b283c1054091839e073427d817902ee067c0ce812727f600bc03780070ea20bb44eb834f01222eb23a8c20f00de073c0e684fb033a067c0bd81a122ca350418d42ed82f605e40cf81a1005e083c0ab83d707120df4176856f122615ec66d42ed82ae65341764509800e142227bc7ab09ed15762ae82d28e6f066c1db439187260e44051470b855a16fa2e8c0d320dd0a16c748ab7050a254a0e5c02f039501f609b807c823f047c38541d58ba2) (ReplayFast.packedGroup 6 0x19c2099c2672c5d04ae2f692b481e3042c002812881af035c633806f1626317c078812b18e6083c0518c790e1a14bc63d87990a0e5c4c637873f045a0a9a095c06f01e2169409840f198f603c4051820f18e6035c6338c5f0a5604ac624839502c104ae06b8c6718be03c4051820f18e614ac09583a7187e280463d412b81ae319c62f80f10146083c639852b00de2c4c63c870d240e226c44b887f110a04ac2c68c6f18f612ac295857b07d104ae63c820f18e6001462f80d718ce1f440a48c3f02f64adc63740f198f601bc58981e101ae319c0958c7326fe226c44e88a310fe4b9442294e7189231e40af81c7026603c461a80690a824cea0afc0d718ce317c639821518de14ac38686ef0a1e1bac2548c3f10e2111c0af412b98f20e8462f80d718ce14b4095806f16261c3451e8c6f2e26314cbaf80cd07f621f444088c910ce1de43b884808257317c0378b1301ae319c0e3812b038204cc61a8c790e1a14bc0d48135189106a63cc858103c20e6ca73982f1372210c199811b0fae556a0afd45518a500461a7801081af317c0af8c73041e028c0908c790dea035c3808fea81af057c63980d718f20f741a78bcd06961bd4107935f02a61c04112995d0dad035e63c8c4900de2c4c10780a303c231ec06b858129ce1bbc41f84ed104231bc0d883b702420d0c134830282bf31ec0af857b18bd057e62f8c7b02be028c0378b130b4a13f409885370f3a07a42d8889911924d3c44d887907420a9c09086f913c252ac25b83bd0e761cf473f84b90bd6081a0afc06f162607a40af8333035231241a58c79186a5e1c62f415f800a01bc58981e90b4a04ec0af815b18be14a403497c10262227497280f1018e152c5008c3e8363028c63d8c490f3e078c4e88c3e835301bc2d28131288e0e5463d41a18bea4f220cecc0105ba0bd41184149800a06d209ac34b07b904965e58a791796008c24f8bcc822f1b2ca9d82a8817b0564c7640b180de0524488409d8e02083c3b6809d082246aa04ec701000a083c3b68feb0162311c686839f026a01bc003809d017a00f40928bf300e205640428025022e33bc0ce89070b0638220ced1ed241606bc26c9216826b001438081f2817b083c0928bf31a1602740378b27000a001c6f48ca90e1e04d41268087033a311c05e828f0b7234f429483331a1a38e4bbd8cc7119a09649aa882319161c049b689511a120afc108820131a906761078d0d026a09340928bf3000a37a46548d0b013a025467781a908fa067446788c9034106766858d0d19de1bbc654847d0e02233c7f58813033906a6294960d279906761cf828b05ce451c2c681bc826b083c685812517e600146f48ca90e1e027409a94b729020ccc294819d1a1a5dec46788c90162311c67781a12d7a1bcc52f41a19a1a3404489819f8e7e221a0cec20f024a2fcc0028de91952342c6638e391a1904d6107812517e600146f48ca9013a01bc00380c3015a02fc69d8c47129e1b0c0198cc7070a55b2092c09d000a01bc00381250f6e088404e87cf026a02c4110809d000a01bc28b803b00a504d6092809d024f01bc0028007126904961078d0b068a02c41078c4700de2c9c035812502b239c2092c7311e01034600384ca8163030c04ec0d1111a20dc10780b1013a0dec002812503665fc419581791a02331c99c957f057e32a498b8540824b083c68580d1110a237404e837b0ada34349c7873f024903461078d0d024e16341078d0b013a049c2b680b119de0dec680873f271e238c4688135198e03449e68cf90e1a08b2068c20f013a0ea462387011a1633bc37c80b1000a04ec0af852908fa32a40689316826b1cfc9c788dd105a38e44709339195232ec67c4127841e33bc37c80b1000a5fc4475891317e6342c3808345242d04962c68d008163083c677809d06f6001468686f9016206ccbf881791a02244c45d8cc70e023fac68583d911ca237441c882d2ffa4ce425482e7118d02c6380820f19de343437c80051fd623fc04e820f19de343437c80b1069a32a46858e39198e0ea462380d186c22e1a058c58d041e3434680873f17e602740d3856d19de1be4199837b1a160f6447188dd104220b405882bf26720c0466381fd0752311a058c20f1a1a33bc37c8005127d027600281b102f606e42b693e9041e0e246808cc7000a34343a18d0b0e024e3c46e882d26720afc4a8408db14233846894073901e07f448040538626358c12a403b85c2014c2ab40338a961ec200fc26b000a0eaca7c801f0c8a4c9a00fc3ab29e500160938005003e0eaca7c80332e0635949934033800a09ac00fc127024a007c01980b100e600ec0e782c511e208d4309403b807601cc00280b10186007c092812705360a7c0cf85c7011a200a01dc1272e0602c427b8005018600ec092806f013a03441f7825b055e05ec28440d1816200140618297003e067c30381f6813b001405880c30076007c04e8297033e1f24658409d85220272039c127026a01ccb818d6480e7001405880c3024a049c0378073000e283c10e80d0826b001405880c3003e049409381352e0a4bb42e088f100e701cc14f4135800a030c01d867d08e102c600281350cfa001405880d0826b02c400280d100de007c0938135033e1654092820f2e060bb40ef85c70aa604dc70141358162100400240d18532))) (q (ReplayFast.packedGroup 6 0x117c05e8254827b02f409e87ad0b6e117c0c7413d827a02f4088806f034216fc6c1831304aa3614231845524a656ac480821d0c4e2ed20d0c111209e11541898a0701e905d613b84631e5904f60338111033602f4084806f02ea14a409e417580de52048278455083a584c6e2880e827b1524199825508c6117ca6f8ae1076e350205ec06703360edc01d40678362044433e810900de001c05e81cf02ee05d409e8a0900ce068495c413d833604f205ec67d0212066c09e8109036e52040d880bc836f06c42df804d01e906c60cd8109022219f443481c112e219cc0db81f503de06c423280e12fb61f141a841c1883a19e4339820f00de073c0bc8a7d1b2a0c4c4078dc508aa63da0dbc41d10d20444107810900de173430d8313101e07540db854126f906de2e6861b10d20444107806f083a0c4c40781d5021206c42a09480836337140ef845908ba491a0c0c605115504f6231811588be1d940d941118e021074017810915ae10c4557410982ae18b2079c21700ba060203ac781091100860cd802080b7402c01ac659102d0086010805b199a11540379361041612ec037834f06960cbc430803480b700840379361328604241a7834b041600d608a8a9f0781008601a80f300421a541df4021a68e1df41eb80f3036206dc01a80210222608c340864d00b65c04a128a750c165ae403a813d14c61abcb2f97970aa504f640e80db027a4fb2079c1b7006a0714059806f000e0b0c07c93470efa1dfc07981c10bce123a0e2c1b7006a5bf49a3877d0efe03cc0e0848f039e503c40e86b90b290706b2f8f590d4d06de0db85cd0d82393c5ee96f9009d06de0cd9942823f01bc105403580de4d8401a41118bfa17d455040218362047c01083d70222090c02c96b9052a11a40db844b31821abc24292b8836f4af495c411f836219fc1fb4111836258cc1eb867f0cfa402c0d886591bae06641d293270cee4d840109347023e367c3bd82d100e201d40db801b0d5e04440e78567082e139a0dbc2cb033906c62ad948f0f5e21ea010c1b10042066c6b38bdc836319f4010936108b201bc529881d0aa6015c494820a821301345384021a6c21164010810926c201bc0a9834f033618dc2648114821304240d5c1ad07ad04262c883d703360ed453a8871021a0444165934c8043116466686b9264e16449af8129268e0084086810881fb138407e917483531bdc1f04199805e36720cbc00505950456334841c8157301c0558b69041e307408a8c1700de2c0c0cb8bf5184a1cfc0e183951415065e6128c0701562da41078c1d022a305c2b7806f160607a40e1880d1132232400f819f01ad04560558b6902f604542c68148822b30941bd8197022a2fd20cbc37b180e02ac5b4820f183a15ec0378b0303d20e9c5f487410df214dcabb4115980e02ac5b4820f183a01bc612857b078a512a055cc0700de2c0c0f081c3032e2fa40558c1d0afa203444c934f035502ae0e180ab17ea0d0c0e180ab17ea06240cb98fb022a303c3868c070a5e01bc58181e10dea396a0cbc115181e070c3868c070a5e01bc58181e10dea065c0558bf507260d0c72d41978386301c37a8121022a303c297806f1606078460e87570afa203444d889910f2232427c84a90956309460b82a710e21dc421d84472b0e2ffa08ac11501562fd40e1834300de2c0c0f0811501562fd46128c070b021bbc1cd86fd0ede14ec72d4115984a307409d81c3180e1be409083a10afa01bc58181e114222034c5a85390672226c44c873d096e2f7c410934f0e3e0c1c511819881bb001419540178afe005a055c0ab01ae03741d18c2481bb301c0e1818900de2c0c055826d03c230943cc85810dde24b460b870102423fac2c4890f247624147d940aba6de01bc58181e1074a30945f481c30f3227446034077805e53ac0e5402d80ee02ac0db802c80ef00bc146803b00ee0a7c01788270b2600ec14c802d0f5a0bc4b09942f0d7e4fe42db933102ae14fcc35846104e610749ce8a8f004d02ae2c98023000e00bc2fa86b703420f6c4da402d805a243406e80050156054c0ab965324a102ae01d8119005e53ac05540dd805e209c9fc855681573a440cd8356805b06a401d802f00ee4cc4a49802d2ad6656cb9d82d9005a55ac03b803b053e00bc99894930b9e2a7c4799425121a1a5c545852301860454191402d807601dc486802f03521a5c54582a104ea008ccaf80ab08f2149406e82c13206203c94b90b91e8e43fc93692950bd200b487e81c481bb657c055847932b617e492840abb2be037434b8a8b29f201dc01d93312926184414c82ad032e0a7c0178a1f02b2008c00382192b3a02ac1934197805e287c0ac8023000e003400a83b9064d0376caf803b00ee4cc4a49802f29f21d6c2a040778cfa00ee0db81970076013406e80771282458a03bc04d0666008c20e8901260a1ebc03b81b0836f00ecb0941b18146276425085148077055c01d4197800a00ea0aec00502b9037613a88db2236164c70c97090d2e2a2c0d8836d0d66446c46d82750b265c240d8836d326a386448684c111ce1074011802f2ad64c0c06e84b1101e1f3c48c819707320e5c0a4849a8363446c46d82750b265c2470c869700461afc96295490075065e46d911b04ea38642308197050906a69fc802f104d0586021815f80de) (q (ReplayFast.packedGroup 6 0x6400e8ba70742026c01d801f015632d471c820319a20e940c2861321f5026e6a3809b1a9a00745d38d551152056cb04409b803e22a43808637021e009c94e403b803e02ac0378b41003a2e9c0f08cf107260d041e588430fae248c68d8d5500760334b89809a819b01bc5a0801d174e0784678801f072602ac1a083cb1086227c066409b9152045201dc01f003a2e9c67894e710861f5c055806f168215fc2bc803b1a99007e00f8d5501fe026ca4c8cf08137007c6aa80ff003a2e9c0378b4101ae026c0f083c91286110c42187d7004e5c4c12880ee81ff00745d380d700de2d046a6813d002d007e6aa801f19e2056c00e8ba729323ccc6a683a50fca334200fc143003d033600e8ba71a9a04f49bf401f9aa60334bd98d53003e20fc46887a5019a34fc45495ce819b354c00f8843019a354c3d2889f1a9a00745d3813d0a7a365a066cd55019a046c6a9801f107e23444108d9b0e020afc08d801d174e01bc5a081e1313e351c29f8149269a0d3465a870f1c7224e4668861f030a1d341bc80ff04b21c520a4c53f032e0434076cd25270103366a9801f10861f5c44f883f11a21e940378b41019a353405a877500d208e41a698c3196a22a43878d55037e1cbc71c842d19a2222c00c8259056d033603782a51681007e3d2801d2f7a2e9a00ec06f1682056c6aa801f19e2079c3cf820f003a35342b685af11462114b15859b003f007c1078d4c803f354c6aa879d00de2d0429e95f1113223246aa801d003e15b406b858d033e351a00ec20f1a9a00140668cf1003e1f4406b8cd11aaa0e34076801d0292354c0bd8d470ae2059a076c20f1a9a03346788d55000a1f44668801f01ae0e340ad806f168207a4bf88d472bf215c4a3d8897105a2094a43401d819a33c400f80d701da02ac0fe820f1a9a35543ce80050fa233440ad806f168207a454e8095034634ec0ef80c7003a4b9444e85b12bf214a46a3823d196a06f41f340ed841e35340668cf11aaa1e74002834f01da23aa066c20f1a9a1eac002806f1682060c0b781751a8e346c0bd97f1019a06d404a837b2929060e107813c82eb35541078d4d0f5600140378b41153a05bc6a3945d02f65fc466881b5012a34ec3618383292e038400c416f9aaa0f240378b4103d257e42b888971132228c41688c9108a0f4462f958306fa3344b1595651359059e6aa874100de2d040f487bd1c7255dc65a85290479056e013813d827a35320a1c3431aa504f603784a1168103b605680bf012a01bc5a08a9d09421ad469e852900d203b4af8411589da351a01dcd4712465c4c68d4011800a056a000c115000200ec01792b9002200ec000802f154205640d8411588c600ec0088005027a0d3c08a413d8cfa0002029c64f142e5f6c6e24011800219f40088053073a0edc01d8001005e10748ae842322cd019e3d6845f0b6d004603380110075019e033800080b7001420540019aca1154000813d0076066402d8244827b359400085fb07ed016e09e806f0e56082a000c41d028601bc09e8053000204c4599803b00b611740b3956b142e2d340b7823f08462ed20b7c03b00de014c000816714e209120b3c143007608ec11c98f680b701bc09e8b330e56016c2e0816680b704f40378b33000e00ec0b3805b0caa09120b3c1430076182c6d68244828704f40378b330286014c0008007007617f422a816702de073c06f83af02ea016c1fb824482eb4c040ba88170c3625143a34175a106299a0b7c13d00de2ccc00385fd00a6000422a88050d321b1434e864902ce117c2318473026258dc5c381f313de2eccc0482ff20924194834808125e6598a0b3c06f00a6000409e8b3308aa4c040a1864f0e8a5f6cbe6843f03e5050e029806f000204f40a185fd08c6115420e8b3302624c04c1181671bca20120a1c14302a6155a0a1c9f502ae155a09ec06f0e0235942fe846308be556417e97012e0a083caac816e825b36b479641118b9a084c0ea4053869e00ee01d8701022100ee096803b14ea014c0a1841d027a009a0a1c03b1bc6060a09ec5b70b6a0cbc3bd853f3256135c22a8a3a825b00ec6b341118076014c037833f000101d632781028077014c33e87ad285e00ea029c41d00de04b403a803b01f205640298459065e066c22e84550ce60444380814310ca04f422880732b565fc41db8d6e827b1164197806f007611740cd8701000e0b0c07c86953282002409e83b70aad04f62f98a851721014e096811100ea01bc09e880f00a600ea09ec111025a19cc03a806f0d2a23cc6e2870529ae0c4c06d80df154e04f40ba818388be09520bac1cf0cf205d40d9963708d105d63e7803a827b01bc1db81672b3600ea096c11100de2ccc1e286ed0222115412a411180ea18dc0268159007501d6096806f199a19f422a8b33078a23cc03a8312821301bc26440bd8bf218e205ac53f2c19019e33e803b817a04f40e780670212371405a803b0b21042609e81cf02124f9401d4109827a115408881a104a902d609e81cf0222371401d81a1031d00ee09e8067033606141d9803b017a04f40c181851bba066c03380b5076604249be85290222197403781b70ec2203c0ba41b78336019c05a83b3158d06862c988270aaa57b401d418f827a04249be863b00de044403380bd027a073c6e2880f082e35fa05ec7ad0b6e) (ReplayFast.packedGroup 6 0x67e0378b56832301bc5a4418f80de2cb208ac06f169d044e0378b24818b645c08a40398072048c3ef884d03a6232c8d9408580de021406240238882008a07cc111015500d6037803481df089455782ff26a503a61a0834303850396004930481c71ddc07740dda36646d43a991ac806b002401a4057a0be106c8354023aa7a090a003c04d000e001401180610586037402b817901c600f42ca40dd81ca0184003817d01d2066c5eb80c3262e150406e40e5800e00140be80e503362f5c09c93170da503a6b598b6c81cb001400380610046069407182c300af015c16a40e38db65c445b64007800e038c2c680e5029e008c161800502fa1c040d0819d1906153c16980330b9a1b641f240e5804606942c68007029e0b0c030800502fa002434a9941008211ac38082ef033a03941b08c8306a60ea41d38df71015039634a82ef033a1b442d09365090a1232071c0090046038c34a9941007a010423840e3883a008c16180f900c205f4480880f01c612b4b198d632c6a08ac37895aa81c7001400480c32e22014c23784510ba60b54a97819c80af209c0884007804600140be800714a620748a9805701ca0b02068cd930bb102ee0048cd680c30184088408984ea3eac25e827080c302ecb198089001211ac07180d10d2a00bc0119941007e294c030860f0301034600480bb2c6611ac044827501c6111c23880d102fa03a4140838a81d3053c242819e81c700bc20e802302fa203c1a295aa81a302ec00488da8177008c01782c301f2022413a8007007a1f6c12e87cf018a269473280550a9602ec5eb408984ea0644044802f0379022613a8191007a008c0c79775038252bc0be80090112034433080850226031413780e3035e4f3c705841d2aae1e5c063809500d20c6c25080e90139034613a8191007a008c00386b5128e002481d4089831e0704a578191007a09d4011800700121a4406886b52b36251c1d980890cb503462e18275032200f4011818f2eea0704038814f0cc2021406281af0226034425381c6822709d400481132076194c12141c7801233220e0c275032206f612e818e8323002447c418f80122b4a0bec191031e10740118111005e0b0cb098155081205f20c8c04d2c261eb40a783dd00122f5c37286be831f010497685f92f9105f626780270eea13120b2c0090d7d04f63a08778826355ac1054113805e55449f5411180121af2028c1cb0c6d0136144800980a2013408880090c6a494a088c0512c26044433c8051009a000400492b907ee063a088c41d0cf2008c33e8051009a0004ad587292b5219cc00380b3101e2a441898e4f274d033e2ee82c080cf00142c24053800a5fc2028c05100124ae420e800908aa494c5438051004600041258067171a203a028c679083a00240118001005e1adc398805108aa117c24493c9045216dc4074051805e19e4000881480130144398805300024af40c8860d2e0600240068a3f0381024e0be866080a7014c398805080a7014c017813c80a71964000805329d618342fe963708aa52dc6e2405380a2000428c8da92ad6146c1fe92db065a528cab382c903e901460288001004619f402980b3327600fc000870105dd014e029953d019d014e00080930322013433e8b0900a60144011800702224c2498b8a6d0dbe044c2ef864d1b8a073ca7782d48227000453693090046001c2fd855b0aa20f8417787e71b89024e028867d019e186ca9e92bd2cce0ad4070864f1b8a559c049804d25b225c49c08023000e000433c81f5301212fc1ba83e11eb1014602694a300a20004059830d009a2a82028c04d019e54f402892d92701033e000804d0485014628e804d0046001c000861b00ca4af434a83bf00a2154407283b680a3000433d80510cea0dc2028c00104860a4415a4035838e11542fe845f2e0a0fdc0e08051166600d433b80cf0f0e1a74c0485630002065c43d81bc819f000459994b7100900d60288035026101462fe92ed00125c140e083f708be071c2318455000256a401381650a7e40aca5b84c7125210140288113118e402c2f280ce838f118c2fe800108be5c141fb8584819f213c4db81c708fd00d622a85fd04ea117c01a846330462ccc402970510d500d613a8007019e2ccc53a85fd08aa00d2067c27508be17f4c5b982308aa072420b9555019d0726b81845f00020104117824b0789071e0738f9f083e3e6a0e2cb8f15c907060e094db0002013a0e0c0010e0206720dfc46d0536142c32841bd878a07746bf41b7859e5bac16841b1808e03c2095c5f10255068e48b829b04be5a220d0c2c11a89067e3688590832f00042b9418f84924af407a41838c4218940e1417b8bf2169a0bac1cf058a184a0b7d3b51751059e023831482b707241214149974a0eda0a1c119126505064c8958526c503de07b8263188e635c39a80f6827b0004125413584b2297a08dc6f923550456a008cb881ff2f74383804e80c301bcca08061091d03be36796992d2d03360f381eb1621026ec888fb680fb079c0f18af0807724340a0401f8bf2144a00ed35f00f9006600f80ab1aa60d1404d803b00de2d0400c8d5511521c0407f85890c6e043cb85806b1eb6056490d40199aa600ec00e8ba71aaa22a4380801929ca056c66887e51c72353409a8cb4803300ec00f80ab068a00641a5915a8033)))) (q (q (ReplayFast.packedGroup 6 0x2a204ec52900920ccc10780a9083a083c024870102b2076c04e845309764c0438a80fa815302a405686f9050a249a056cd7b1af2344c3b98d5681531bd437887bd045a0ca467a409d80921c040ac80050c6e0d4438b807281131c042948049069a0ccc00288590ada0dec04488332eba16a444d889911a2232404e8d0f1a264e0c39f858d1a090276399818b19550226107809d0ac215b41e6883f107a234446480891aee5f746ba40898ada1cd41018d790b7a16346b6407380920ccc1078073038607c405580890152070c107809d061e07d428681e701c502a629e826303d20972044cca104c64cfc0f4820a80e7060c0554049841e00841448073000a066c08d83330ada00bc2c6808901520ebc0d781a7041e008414687a30f92150406f80e102224c14a3c872d058e320c13395d100920fd431c40a9883a0dec107800507520b5c3d18529015203440568d931af21bd46a840d18df2091c37884a11a9d02a6107818501a202a404e84a1048d061610780ad1b2630840cf8d790c4e46f2056c09d0942063a054c20f01a2027405688bb094225e40e088e30c4e23442d64089841e0ccc0cd80730ada163408d837b030a1072017c20f00420444017963308121a6c3b388270b260564039811b035e15b4002819b066648fca0e819126120b044178adf011202a20c8c111005e0a320c2c29904ee086428082a482db10c420e407380e6046e0168110817f11dc9eb40ad813a1284105407380e6083c01086bc80e700bc039819b075e030c1468005248e00bc1078021104e1b3419885f908e101ce002819b041e00840bc81b503660ea405680bf02220a4c01784090b260d4420e993500e603841338e190ed101ce0398299054a1bc4837411585321bc415240b784d6127c08d407d9b1e1482037c235126e071414b401d883a00040c28199004201bc05b800930be01f42b0801d020e14a429f802702da5c4c08a416d9ad235ec38683430f7a396a08ac00900fa197437c86bb176e35c4090875c816f01bc00e80091a1e07dc5ca8d1103c21e64b898d030e7e05b4523802680df0074083865d0946094403781c103d6063cb8987a1022615e40b6878d0a7e009c25581c880df128c128801d020e14a432e853f004e5c4c05b825b00dd02de0f781a50322188430a406f8df21d8c47188e511a21fa403781bd13320762037c1e306ba1aec08a401d820e0024000841d006a076c109820f0a7e009c38080b70dea07341a2834300de0a04090801d1fd605542028daa816f002420e80b703b507368fa840d084a108c8fe8f252ea6486a0e5c1cb039a125c69b41cb894612541024199841e00820cbc00117b906161ee8020830300240cb4107830a00240cb86591829033e01080b780020f72010c0210012650c3058107016e0084004994330ae03840c28001019e04a412580010f0502de0c28107000202dc12192bd004206042fd87830ab50606004868130462a52094c0091acd02de0048001030a1cc45c680b6819f002408394eb019d041e08392b8823712840ef40218042046c33f8701001200043c1887a823700843988009083a00d42a240f381e2013a032c11901e100860c08009004218dc0048065019f0c4c05bc1f10839019600492db023e56fc07940218cfe000403282430cb2164c1348199004261840c080090f6600040d080cf0cbe046c19a40658302002400080210f66019409495bf016e1e1cc0a8386816f002401087b30302019400095bf091e073ca07868f016d019633b92bd2a7a019430d82610396166411841cb8d42613a0c0c181030b041c55041818012182c21c86368253002408f4107806a1072048c1d51fcd005616782d1002a5a9a01dc66b03ed00362299252801700bc0aa965302ae18343088129001623cc0e5807701c2060438192db2d66209c083931705aa5e0442f88db0121002e002935f005e0554b2981570c1a1844094803b04365acc10e800b030a073c23596df284d002e017965302aa055c3068129000a00ecb59821d001a002c23590ad08e108760ab8683043a3eac08c8b6d15ed04a6002804302aa594c0ab860d00771844017935f025215dc078821b01c2156410e803a854f0d1431183050eee24e20eacbab083907160f381d4832b3f9c0ca8fe280df01bc0e2413180de04c2067c44d019d033603780cc80fb01bc03e41a9889a06a2152c06f09590a8e037858e80e701bc03941dd80de07720ebc44d03ad0a6603795aa852f01bc315429580de251a149c44d129d018e0378062852301bc4ab428b80de1ed2142c06f05610a0603784b484ef01bc258427380de1332136c06f0d3d0876037821c84d701bc6934269889a367a133c44d141d09862268d7c84bf01bc694425d80de2c1a12dc06f08fd0956037880e84a301bc5c5424980de5b72123c06f14f508f6226891c847301bc4bb423580de16aa118c44d13d508be22689e6845b01bcc45422580de5dd210cc06f1661085e037959a842b01bcaa3421380de2cda108c44d133d00962268024841701bc57c420780de2c52102c06f1671080e0378b5483f301bc59041f780de2ca20fac06f160107be0378b5c83d701bc57241df80de2bc20ecc06f15e507560378aee83a701bc5ac41cd80de2d6a0e4c06f1645071e0378b26838301bc59541bd80de2baa0d2c06f15e9) (q (ReplayFast.packedGroup 6 0x1c7426d98eb0fd64542008c0111e2a00b459a402f844218da016cf152ca605b48da4011a9b61024c7b400d80120a1c006801125a2536c615401180120a1c0ab82f51f050036004828708124b4417a81ed005a5772004c00d1e2600240aa906d001200347898011236e054c17a9158802346a4008802f22f100460249159006246dc00885f720da0b6cad49144809300347898153001100c60068f13001200c40a9915880630bd4836402fa9b60022016c007003e236c7d5827517fa0ebc3aa96f906920eea00fc005008609d4136815f22350036004801322f2594c0064013884a1072004cfe9001246cc20491b705fe41b2004c013001209fa009cfe920da0bfc49785e1236d002e0058fe8801b05b48d94009a0da00348bc8fe9001246a40058011884e46ca005c409001500367f4906d2c6a002e17f91b6801341b47f482f302b24562003c0070092066c016800d000e002c088817b0812164c026828d005e0024a75947900a2004c02e8355087e160a003c19b000e002c026801129d604440bd98ec802300b4003800d002206b40ae4007801600b4017804d0012001c3b3805903360edc1d8800d0266420c56f400d805e00240a4400b822201540188061009a1834006801f0d2617e4005841d01ea2104148400d8c1a02f41f88275001600bc02680090d4a066411484092ca610740158255083200348fd908723fa234c8fc406180aa01a403080a30332019c03b40a3806201340cd876700aa00bc00480a280c301340cd805500c202ec5eb406180c20154005804d09a601540aa871080c30c4c0308031009a066c3b38055005e002403b80a397ae04e447a93c50dca1df423d4077ac660134413800b03361d9c02a802f0012454c204815508d611c42a0950905a63fe409f406180d20154030819900cf108420e406183360154005804d06820d145eb8d0b2a1214c449e403180aa002c033807700c200c405189410c65028e026800b016900c6026800b005a0154033807700c2001c051806902aa00c405ac125083900c601780090d4a0c2427a822300620484380822b033a0bdc17f819903162984b57904a80ef0154306870100ee027e0d8804e80ef01545ee4067809a0154413800b27f2019c203860d003e02f4b298693091e107412a8115018a0d7a033c02d000e1cda02ac055005a066c01983b680ab066c088804d0b2600bc00480552ad6019c235844b01b6271c1ab4067809a0a340168139022200cc0178009003e027cafd4055883a0134016800b022200cc037861f06660dec017800904ee0a6408a87a5079e20fc468872f0e12027c1ab402d8222013441393f9005a30da008c0070021002e3d680e50015003605e800c801710743d6804d001204444138027099e584c29f812f02d6002c6b984c3151e007c3498164805f00bc02a816b2c250156017804d00aa056423b8c150221015602a841d05320a94026819b00ce01dc378915a80ef10240884055805e013401e807900aa02fa017c11121ca01dc08d802e80ef0134088802f034a209c07d8529083a102430f833301a6066c01980b500de038c1db828f01820ec43b48a1b00ee09dc15282990de2637203bc0e504ce01dc2ae868c81c70134146802e816b036c069841d0f5a009c05a84c101c6133c0b2828b22e1069608890e513e9019e14c8255068e09da017c7010e22010c0794007805e001a008c049002220ac0334011809200420d0c1ab26760dfc48f418b80121a940c590952d7642220c5c0090d4a23b427a96bb031506668a581919e02064420e81991e01067e110963308e906668a99633085a455a0c8d63522b6064420e894d0332055417f8fd4833358cc2cf419182aa3f54b198041150e053c20e82ff06b2423426f80270032068496c8527009a1fda0c5d0ef2112089c8ff40f984962e3407c418589c6161a0a2d317028a1c7c0c283650dba27cc13e86e6830b4c5c0a2871f086a0acc88183631d7105f646c91aa82f3095c31b92a682d705640be4169819605ac0b4811682ef1f8c2d7415d841e428a03ac66700e9021601e8084827b0e3c09e4137829e06a2098c00914e10426002823c81f7002400540b1800a02c207ac0091141038e00482f081b7002448640d3801264d2054c221021102766fa86c8811327c424c40738e3e075a019c073009218dc002803300e608fc1a680492016157c20481f280e700cc002807301120574b0680f5026e37d2044c049041e047c044807300660084002814d09f6036c070809d0152237c20e808b094e170c2ff82bd2fb62acc17f80d28153047c070802107ee11842e1841d2fb63eac045409d841e008406198670b860fda044c033154101ce019800500e61e8c1898493154100ce02481590066022404e820f0152115c20e80df83b61cac18980d1848a07c2054c04902b200cc0448701013a083c3d98005037206cc0bc83af083a02a40ed40ad91664472054c005036605dc0bc820f004211b4029886b1b960c7c24181be813b17e402490e50b26083c0108005036621ac029846d115e55a2044c03302b2012404498710092083c010847108ce030c20e808b0262285c447408982b263da019c70102b20544024820f0042001404e80a91fd636ac573860f0c6e144c1a6808910ba0be41739147006639d428f916a815314a40248333041e) (ReplayFast.packedGroup 6 0x3540d7800d0b3a085a00cc01d0036002400386650a52006406f4037803a00dcc7280130012026c0128ac90ba213cc00380398d52107201bc01d0ba2004c00e800901360094564803700360bac987884910de4bdc018854108e613f417f811d2092415c83280811906111c8304037804a09d400e801b041e14fc1248085009a02742094025808a206c9fd801e8037020c13a80a7003a003401e85170072006c0128087131a00dcb19806131c900de13a80a7003a0024006803d0106145c01c801b004a021c56485eb002600dc4c6809b09d20fcc42492f7207608bc179904920c2109c207808131ca23f423993988037006c084825e8073029c13a8083001a00f41128517002605342ce85c9004a06bc05280fd0026020c053800d04ea00f41128517029a167401285c9014a00e41f6820f018e004c04182750d5602fc19087d2814b053405280e4818f020c13a800d029a00e4053803d0a2e167401281010b92083c0d78189044a20a40638069003a002400983f10bd600dc1f98851109a1f8444881231f6e1c047f18fe5066602541bd8feb000e1d4c1748c2d08b606147e980eb14720d2c67a4039814e0034009803901ca002a01cc275014e00744c68083001a00f40a6859d0b9206bc47d80130012026c2728517004a04040c48225081200e456480a58bfe0292041c41d01de007404189df081210b406c40ef8026155a072d633003d020e3808082816305640064083802600340ac82ee80870a540064013800a004c00e827511b6058488d401384ea039405885e3000a18a40218239042a020c29981e50262162c0bd801281cb0074053814b04ea3eac077804d0b26039454040ef814e05540ab88f90012577c1b983e301c503964f480dd0d05029e00e80e50e0209d40048fab25a2029c07780f511f20b7c01a96af17fa11bc13a875503422f7207ac0ef0676029c4dd95d30012109caef40a78e024b447d595d30012039413a80ef014e577c05a8725069e0d2c1ea81c3062601545ce836b000a011c4d940a781de58cc99d87011f56039419d940f014e013a077c7011f56039413a83b72db600140f940e5820e236a06ec2ad020502f64c384f3137500d682b82871f0100b6832827b22250066a128030802300040588fab00920edc1ce833c801b107400898f7006a006407280bd005a003438080711da1009e06e8026817b0044c7b801901ca10742188035005a00343808ad680331074008806d0dc20062008c409083a03bc008800b017a4fec3a784192d5103be20e89f5017a105415d918081cf088402640e59036007a04fd4db013d038e0c180aa8033107403691a6800f001c00c40ab800e02aa06bc00701ad00ee003803a8117001c04540df800e09ca06dc0072015034e003810e81a3001c32340c5800e151a060c007125502fe0038b648177001c5a340b7800e4ef2057c0070f6502b60038ce68153001c0fb40a3800e2e5203fc0071a1d01f60038d0880e7001c6814063800e074a02dc00719f501460038d108093536c2048050804f3c4400f8f95236a008c000800900fe41acaef8027234e2b5c02382fb05d2016c8b391432342042c0b386c709a246b4031961904420c4c024831d06c605d421f40639c82000400487fb0ff222e498a86fb0cde16ec39187210c7e18f421787d4804f41ac00f80230002003456b401f800e008c00f841d08ae11840ac815700c63f9c8da91ad09e2009c06f4063803e008c0b68157155d007e00380230002118420e8063003e028c03985b500fa022a051c00901ba10b4456407d815e018c22b804500fa0434b1b848b004a17141ff939e80fb001c011845708c216d40578063000a1074022807d01462a5c0ee82c12349028e0038153169602a4068407d800e4c04108807d0a46054c18982450efa16cc0f84073800e072a038c2ff0005018e003846109d6107400c80a315ad008e0038063015a1ca40cf81c300e2090c05d80b50082115c2308127083a084c32a9301043e02dc0118b4b262e01cc0fd8445057902de003841d0b6a02dc1099913152e05ba05dc06300d224940c840b580c601a40c88925000e02b4394806300822a1c0cf81c300e202d40a380bb0dee3eac14d80d70dfe081a05dc933009d02d60568fe300c23f9a056c78300c5024e00d826f04e20ab4049406380c602b48ab82f5236902b60038b8d049602ac20e80a3806a1aa4004406d886210b47864063800e1074835803500121aa483780f900c605547db97ad129a419426f801880c72acc20e401380c664142148ac88017002c00a87f100262aba00ac0072ee62f72005c0030fe22b5c5ee842b084e2abc0ac8c1280072f7400591b5000645ec573842702b246aa005c00322f62f74026823f00263c52001c0a32c662f7483780010016107400190e51f31000e837855703e63c540738003044203bc2c1801506a60d840564003ac3209e43fe80030f8e01b2051d1b5014601848d540a3883a2f748da843102b23c5203bc89500910186216841c80ab160c0f9855706a20f54201405182a6369a026c0070c6d012618e80148063001c08f402f8bd64c6c465402da0d610c477240118812004402180f1005900460c096531296003600886e3001a06c4016c157009d0036006801105ea055cc8d400d800e004400682f502ae00bc00396532296))) (q (ReplayFast.packedGroup 6 0xc03280b2806f0d34019801b00064b2a00cc1052369000e00c8003006e0fc403494db02a605fc0cc4037808203c2001c0192c6a000a018c2ff10ad000e00c8035003e00640188002800f2a1c44a834d05a217141fb4003950e00d4003800900062b5c0388c130e4a3d7c048805e8063056401840198032054c019c7010015006600c824e8063005400cc711007e03c200acbf705b60bcc7e94007844200640188059002a010c003876700f200fc1a08fd505f245245ee969f17ed00c60188731020d00c600a82210086001c00980310536039c01e834122ad00660738312802b005401880370032010c0a6822102a6012c01980448097000403b404580020a7c0f983b112120da472780a0806f016411080190376054c02196a5006e0ab441483ad011e0b8200cc3330442010c0038013033e00c4034807b01ae00641c896cb107e201c00a8201046e187c1db812c802b054c18984090029010e0fe822100860c5c01dc059018a01e408c803b0e21010e1108767009a0c4c02c8079007e1c446db88c2807b0884062403782a600dc00c403b82a600de1a58e271c9e0152018c22101ce1f62017d15300363f52016c0f317b9008609581fe803705540064019800e004c10780cd01ae003c045894101ed003e074800781a20134010801b0026006400796ab068a001c03e8a5914ba128c035802d040237bc404880711aa22fc01786ac800f00640108007094a00ea003c00f0032006c06881e9068a14f41319207113660cc003402f868a1ac415387770d0a1a1c188872e801f004c06880190042342c00d81e900fe1e9c374806b2386323467486a101c200bc0198005001e34142508c4b009a030cb8880af1a2602346658cd92bf215c48b3820d02e639ccab5824d087618040a28568805f33a40078d0500fe1e9c25081e914ca2e5c6ed924313f2379c6568e491136226406480990ee21a14429934f1d6e27ec21d81d1092252ac25783f9074200bc21b4019838200840e380a9009a006c1a2803103820d140548033031e1c0400c403180de098a010c01b006200f4107862500d6063c0fc81eb0b0201340e0853b0dde010c0e4899911ae220c41c8021022600dc3808345024200640ab8608806f162401b40438a7e65c201ec03d008a010c1f8804d003614fc95c953d0625011601e8043008a03440268067218e40cc17f996e808b00f4026801b007e063403c40438036067c068804d22ed00f6068804d1e2100c601880732e2602b42c480a9003601ac028820f01460134068803d0a7e016c00383fb0b0249fcb618f56807b00c4039858901a201fc10780a300a2001c01bc5810a7605e2018c00700a215d42a180a9003601ac03f80d10f321bbc29d803100b602dcb0b870d063100c6026853f1ea64abc3b393c301d900b6189801b97f200740e18031005a00f45f780ab006e19945e081c301a21e84105820f16c22fb437785812c2e235c46788d5110620e446488c1004204f43ee8bf117c62f4c2c4801a807b02ac016820b09460344026853f252500de10580ab09460344026929a806314ec5f6402d97e602ac0e180d10a7a082c3789678805325d430e89f680431c34297843c803709644b740178c4e038a007c1c100fe150c00d8d0b094a344c0108b97002e15fc00782a10052332c9b3824d0f860504ac84029801e33cc68981c100fe006c68584a500422e5c00b8c4b026a0484304935f0702050a007cd13038201fc00d8d0b094a00845cb937f113a230444c934f112e4d5400b857f0f4e0a8c5348a65191a1a2c065800f2b3e0aa4b168029012e190c016835302ee045c1bd94aa805b01fc646868b1a26070400d8d0b094a00845cb937f112e4d542bf800f14ca29a400b959f0052025c44e88c10f4e58b406582a90c8605a433182ab009633cca83882d1996058c12988ee8043344c0e0807f0036342c252858d19e615ec9b1889d118200b4344970f004100b600d8d0b038201fc6898cf30af64d8c44c88c90b1a33a4a2e8ccb0fda008662580c300a5006e03f81c12e2633a424e841c8033188c43940138032006c009802d00421c0496880bd006200d6b19800c806302c40114021800200841ee820f04ea0edc041402d805a033c00987110012004c00c89871f5600b400d808304ea05441ea86ab10760c8401a82eb0e024b42016c0190106004c13a83af005a102409884bc805b00640098275005a3eac0948196805b00b40418275075e0d840098031007a00dc727861b0c32008c1928208807b006400d801304ea092c09b814f012601d4a9788f9130e0bdc96840378026020c13a83af06c200c41b4836720ee0282018c243278a24c2016c08304ea0ebc1b383610032006c009800102a205642df8009130e5ce401a82eb25a254bc06e824501a500660168031007a00b400c8087012a006c041837b002609d402180e12ad61a842e7848f02761c4c361825f052a018402280370e91018609d86c3052a27a42df90a2808b09342e182650b26061c2df824b01822f945b18c052a16300a021c01d001200f40038665005a006c29480de807b00940098701325600de00c80830c8200f4006402d803209d410780428033009413a801d00362b2401b840931ca006410780850a99006600d803704ea00740128ac90026002404d808300321374277802d11f6) (q (ReplayFast.packedGroup 5 0x1c380800b2369000600494990012083c00080050005002600980090839000600083b6801700041b740098002022a003c001018900161ce8001800e0004026801d01c6060c00b806300d6001400840078002013400e800901c60004007804d003a09d4189803b07c500160ac8001009a007400a80e3084e067c00c40018016001c00d8015000a000401a80bb320100160058005000e006c00a800d006a103c00c400d82b6001a005c701000e006c005800d02a608ec00e806d0839003608c802c8017001c006800b00310036003801b002a109c214801d0022036c0a981472d9a03fa005c035003e09140a980b4800f001c2048007006a002a003c00d000e58d46d68710800f07cc2ab8711003a002c00f800700220914219803f0029001e005801f03e6001c38840018002015a00ec00120d50066000905c802b0004833401180023b92004c00120b10016000905e8007416c000c01d00220014004801b002a0004001804f0892494200ac003002200f40044011800a027c004c00500020052002c0050042012400480010006064c119804d003100160048005081200040018023057208cc14e4009802200240248021006a038c00c4009804202ac0048039004500860018021049600d412085d50002000c0bf8031011200a4214802e80430084008c0110092006c00080030ad500460088023800207cc20488c28043004401a8021009200660008018804300d4008800111850046008804902da0004001817080231c04002c1f30003001401a80010bc2008a000c0050bc200040088013000a00d40018021004a059c03280c5004d00960088005006a000c5578ad70466038a008c011000a00d400189aa802300440128004804300cc0024011800a17840028035016a00140d880210022001401a8003155e2b5c0388233032a070a010c0010022004c00280350006006c1a8802b0e2e00843fa88010616001401a8003155e2b5c3018282802300142f08005002200ce0d885568023001401a80110bc2007c0194011800a00d4001824b048a0c74c2c80470216004401b4033800a00d4001824b048a0c740008221002600ac01087f525ea00cc00280350006092c122831d000222540db4033875e00cc1a9800900e23f44b4e8f5e807f0c74c2c800103461c2c14d403386c21d52002c005006610242ab801b00062b4417d817c8067000c019803d8036413a019c00500063cb417c80b880230b1421f40058066001401980110e0e1b6499a801b00064e049af8e02806f1c1c2e69859043e017421f40118066001401b80330036000c99d803d2dae004201ec065006500de01b80330036) (ReplayFast.packedGroup 0 0x8013009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38643 : (runProg 6 (evenMask 217) (s38643,get4 s38643 0) p38643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h80 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7113,(R u1 Z4 1)⟩,⟨Z917,Z4426,(R Z7667 u104 104),Z917⟩,⟨Z1810,(R Z5290 u124 124),Z1810,Z1810⟩,⟨(R u49 Z2597 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3721,(R Z7226 u82 82),(R u1 Z213 1)⟩,⟨Z1086,Z4638,Z7793,Z1086⟩,⟨Z2002,(R Z5436 u106 106),Z2002,Z2002⟩,⟨(R Z2801 u126 126),Z6572,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z406,Z3943,(R Z7380 u104 104),Z406⟩,⟨(R u26 Z1310 26),Z4780,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2193,Z5743,Z2193,Z2193⟩,⟨(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R Z6794 u24 24) u88 88),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4192,(R (R Z7534 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1503,(R Z5086 u124 124),Z1503,Z1503⟩,⟨Z2367,Z5959,Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7144,(R u65 Z31 65)⟩,⟨Z970,(R Z4466 u126 126),(R Z7690 u104 104),Z970⟩,⟨(R u36 Z1829 36),(R Z5309 u126 126),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2664 36),(R (R Z6363 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z7245 u82 82),(R Z272 u38 38)⟩,⟨Z1129,(R (R Z4666 u106 106) u124 124),Z7836,Z1129⟩,⟨(R u36 Z2048 36),(R Z5498 u126 126),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2852 127),(R Z6632 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4002,Z7423,(R u26 Z478 26)⟩,⟨Z1371,(R Z4852 u106 106),Z1371,Z1371⟩,⟨Z2237,Z5824,Z2237,Z2237⟩,⟨Z3074,Z6817,Z3074,Z3074⟩⟩,⟨⟨Z704,(R Z4246 u124 124),(R (R Z7554 u24 24) u88 88),Z704⟩,⟨(R u26 Z1519 26),(R Z5171 u126 126),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6024,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z6981,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R Z7177 u82 82),(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4506 u124 124),Z7735,(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1892 u38 38),(R Z5362 u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3829,(R Z7279 u82 82),(R u102 Z292 102)⟩,⟨(R u26 Z1236 26),Z4700,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2128,(R (R Z5652 u124 124) u126 126),Z2128,Z2128⟩,⟨(R (R Z2910 u88 88) u104 104),Z6691,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4042 u124 124),(R (R Z7497 u24 24) u88 88),(R u79 Z555 79)⟩,⟨(R u26 Z1405 26),(R Z4886 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z5841 u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3128 63),Z6851,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4292,Z7577,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5197,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7046 u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z1059,Z4542,Z7760,Z1059⟩,⟨(R u102 Z1968 102),(R (R Z5401 u106 106) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2762,Z6471,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R (R Z7315 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),Z4751,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2147,(R (R Z5707 u124 124) u126 126),Z2147,Z2147⟩,⟨Z2961,Z6747,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z615 76),Z4160,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u76 Z615 76)⟩,⟨Z1478,Z5062,Z1478,Z1478⟩,⟨Z2340,Z5857,Z2340,Z2340⟩,⟨Z3201,(R Z6901 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z760 15),Z4340,Z7631,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2541,Z2541⟩,⟨Z3420,(R (R Z7089 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,Z7123,(R u65 Z19 65)⟩,⟨Z941,(R Z4442 u106 106),Z7674,Z941⟩,⟨(R Z1815 u100 100),(R (R Z5296 u106 106) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R Z7230 u82 82),(R u65 Z227 65)⟩,⟨Z1096,(R Z4646 u126 126),Z7816,Z1096⟩,⟨(R Z2024 u104 104),(R Z5457 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),Z6584,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3959,(R (R Z7399 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),Z4787,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2209,Z5747,Z2209,Z2209⟩,⟨Z3018,(R (R Z6798 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4208,(R (R Z7538 u24 24) u88 88),Z671⟩,⟨(R u26 Z1507 26),Z5135,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2376 102),(R (R Z5976 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3255 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R Z7154 u104 104),(R u1 Z36 1)⟩,⟨Z978,Z4482,Z7702,Z978⟩,⟨(R u36 Z1833 36),(R Z5320 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2669,(R (R Z6370 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u102 Z277 102),Z3771,(R (R Z7250 u82 82) u104 104),(R u102 Z277 102)⟩,⟨(R Z1153 u24 24),Z4674,Z7844,(R Z1153 u24 24)⟩,⟨Z2083,Z5604,Z2083,Z2083⟩,⟨Z2871,(R Z6649 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4018,Z7440,(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,Z4856,Z1388,Z1388⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨Z3087,Z6830,Z3087,Z3087⟩⟩,⟨⟨Z714,Z4256,(R (R Z7559 u24 24) u88 88),Z714⟩,⟨Z1534,(R (R Z5176 u106 106) u124 124),Z1534,Z1534⟩,⟨Z2475,Z6067,Z2475,Z2475⟩,⟨(R u63 Z3273 63),Z7007,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3632,(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z87 u82 82)⟩,⟨(R Z1021 u88 88),Z4522,Z7739,(R Z1021 u88 88)⟩,⟨(R u102 Z1900 102),Z5370,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3847,(R Z7286 u82 82),(R u15 Z305 15)⟩,⟨Z1274,Z4710,Z1274,Z1274⟩,⟨(R Z2134 u106 106),Z5660,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2926 49),(R Z6714 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z594 76),Z4122,(R (R Z7501 u24 24) u88 88),(R u76 Z594 76)⟩,⟨Z1425,(R Z4893 u126 126),Z1425,Z1425⟩,⟨Z2303,(R (R Z5845 u106 106) u124 124),Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z6865 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4300,(R Z7590 u104 104),(R u15 Z737 15)⟩,⟨Z1606,Z5203,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6139,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7050 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R (R (R Z7211 u24 24) u82 82) u88 88),Z141⟩,⟨Z1069,(R Z4547 u124 124),Z7771,Z1069⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5406 u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2774 u38 38),Z6504,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3880,Z7321,(R Z374 u24 24)⟩,⟨(R u26 Z1297 26),(R Z4761 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2151,(R Z5730 u124 124),Z2151,Z2151⟩,⟨Z2971,(R Z6752 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z619 15),Z4168,(R (R Z7520 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1482,Z5070,Z1482,Z1482⟩,⟨Z2345,(R Z5861 u126 126),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z6907 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4350,Z7639,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5255,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6203 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R (R Z7093 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R Z7130 u104 104),(R u65 Z23 65)⟩,⟨Z951,Z4450,Z7681,Z951⟩,⟨(R u36 Z1821 36),(R Z5301 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2624 113),Z6344,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R Z7234 u82 82),(R u65 Z238 65)⟩,⟨Z1111,(R Z4652 u106 106),(R Z7823 u104 104),Z1111⟩,⟨Z2029,(R Z5481 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6596,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3980,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1356,Z4795,Z1356,Z1356⟩,⟨Z2214,(R Z5751 u126 126),Z2214,Z2214⟩,⟨(R u63 Z3031 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z691,(R Z4228 u106 106),(R (R Z7545 u24 24) u88 88),Z691⟩,⟨(R u26 Z1511 26),(R Z5141 u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R (R Z2397 u106 106) u126 126),Z5999,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z7163,(R u1 Z40 1)⟩,⟨Z985,Z4490,(R Z7715 u104 104),Z985⟩,⟨(R u36 Z1837 36),(R Z5345 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2695 u124 124),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z284,Z3810,(R Z7260 u82 82),Z284⟩,⟨Z1171,Z4682,Z7848,Z1171⟩,⟨Z2095,(R Z5630 u124 124),Z2095,Z2095⟩,⟨(R Z2884 u24 24),Z6663,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z530 15),Z4026,Z7459,(R u15 Z530 15)⟩,⟨Z1393,Z4878,Z1393,Z1393⟩,⟨(R u36 Z2247 36),(R Z5833 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3094,(R Z6841 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z718 u80 80),Z4268,(R (R Z7563 u24 24) u88 88),(R Z718 u80 80)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5186 u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2479,Z6087,Z2479,Z2479⟩,⟨(R u127 Z3300 127),Z7030,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R Z7193 u82 82),(R u1 Z103 1)⟩,⟨Z1037,Z4530,(R Z7749 u104 104),Z1037⟩,⟨Z1923,Z5393,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R Z7290 u82 82),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z4718 u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2139,(R Z5690 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z601 76),Z4130,(R (R Z7506 u24 24) u88 88),(R u76 Z601 76)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z4897 u126 126),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2318,(R (R Z5849 u106 106) u126 126),Z2318,Z2318⟩,⟨Z3185,Z6873,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z749 79),(R Z4308 u124 124),Z7602,(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5207 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z6147,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R (R Z7068 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3701,(R Z7215 u82 82),(R u76 Z175 76)⟩,⟨Z1074,(R Z4622 u106 106),(R Z7779 u104 104),Z1074⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5411 u126 126),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2779 u38 38),Z6523,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z378 u24 24),Z3884,Z7338,(R Z378 u24 24)⟩,⟨(R u26 Z1301 26),Z4765,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2155,(R Z5735 u106 106),Z2155,Z2155⟩,⟨(R u26 Z2978 26),(R (R Z6757 u82 82) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R (R Z7525 u24 24) u88 88),(R u15 Z632 15)⟩,⟨Z1494,Z5075,Z1494,Z1494⟩,⟨Z2351,(R Z5866 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6914 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4358,Z7646,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7098,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7136,(R u65 Z27 65)⟩,⟨Z965,Z4458,Z7685,Z965⟩,⟨(R u36 Z1825 36),(R Z5305 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2635 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z258,Z3759,(R Z7238 u82 82),Z258⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4660 u106 106),(R Z7827 u104 104),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2038,(R Z5490 u106 106),Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6612,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,Z3988,(R (R Z7408 u24 24) u88 88),Z455⟩,⟨Z1363,(R Z4806 u106 106),Z1363,Z1363⟩,⟨Z2223,(R Z5819 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z6809,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z696,Z4238,(R (R (R Z7549 u24 24) u88 88) u104 104),Z696⟩,⟨Z1515,(R Z5147 u126 126),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6011,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7171,(R u1 Z44 1)⟩,⟨Z1004,Z4498,Z7726,Z1004⟩,⟨(R u36 Z1843 36),(R Z5351 u126 126),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6383 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z3823,(R (R Z7273 u82 82) u104 104),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),(R Z4692 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2109,(R (R Z5637 u106 106) u126 126),Z2109,Z2109⟩,⟨(R Z2906 u104 104),Z6679,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4034,(R (R Z7490 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1398 26),(R Z4882 u126 126),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2254,(R (R Z5837 u124 124) u126 126),Z2254,Z2254⟩,⟨Z3124,Z6845,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u80 80),Z4284,Z7567,(R Z723 u80 80)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5191 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z6114 u24 24) u88 88),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3321,(R Z7040 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z1051,Z4537,Z7754,Z1051⟩,⟨(R u102 Z1958 102),(R Z5397 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2745 113),Z6432,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R (R Z7308 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),(R Z4726 u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2143,(R Z5700 u124 124),Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z6739,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z611 76),Z4144,(R (R Z7510 u24 24) u88 88),(R u76 Z611 76)⟩,⟨Z1465,(R Z4901 u124 124),Z1465,Z1465⟩,⟨Z2328,Z5853,Z2328,Z2328⟩,⟨Z3197,Z6880,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z753 79),Z4322,(R Z7617 u104 104),(R u79 Z753 79)⟩,⟨(R Z1655 u80 80),Z5239,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2537 113),Z6164,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R Z7085 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3710,(R (R Z7220 u82 82) u104 104),(R Z190 u100 100)⟩,⟨Z1082,Z4630,Z7787,Z1082⟩,⟨Z1983,(R Z5415 u124 124),Z1983,Z1983⟩,⟨(R u102 Z2791 102),Z6551,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3907,Z7350,(R (R Z401 u80 80) u104 104)⟩,⟨(R u26 Z1305 26),Z4773,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2159,Z5739,Z2159,Z2159⟩,⟨(R u26 Z2984 26),(R Z6763 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4184 u124 124),(R (R Z7529 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1499,Z5082,Z1499,Z1499⟩,⟨Z2358,(R (R Z5871 u124 124) u126 126),Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6935,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4366 u126 126),Z7656,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z5267 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R Z6223 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7114,(R u1 Z8 1)⟩,⟨Z922,Z4428,(R Z7668 u104 104),Z922⟩,⟨(R Z1812 u100 100),(R Z5293 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2598 49),Z6248,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7227 u82 82),(R u65 Z221 65)⟩,⟨Z1093,Z4640,Z7795,Z1093⟩,⟨Z2015,(R Z5441 u124 124),Z2015,Z2015⟩,⟨Z2806,(R Z6576 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),(R Z3946 u106 106),Z7389,(R u1 Z415 1)⟩,⟨(R u26 Z1311 26),Z4781,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2197,Z5744,Z2197,Z2197⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z6795 u24 24) u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4202,(R (R Z7535 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1504,(R Z5087 u126 126),Z1504,Z1504⟩,⟨(R Z2369 u38 38),Z5960,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7146,(R u65 Z32 65)⟩,⟨Z972,(R Z4468 u126 126),Z7694,Z972⟩,⟨(R u36 Z1830 36),(R Z5310 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2665,(R (R Z6364 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R Z273 u38 38),Z3764,(R Z7246 u82 82),(R Z273 u38 38)⟩,⟨Z1141,(R (R Z4668 u106 106) u124 124),Z7839,Z1141⟩,⟨(R u36 Z2049 36),Z5499,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2855,(R Z6636 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z481 u12 12),Z4004,Z7430,(R Z481 u12 12)⟩,⟨Z1375,Z4853,Z1375,Z1375⟩,⟨Z2238,Z5825,Z2238,Z2238⟩,⟨Z3083,Z6825,Z3083,Z3083⟩⟩,⟨⟨Z705,(R Z4250 u126 126),(R (R Z7556 u24 24) u88 88),Z705⟩,⟨Z1520,(R Z5173 u106 106),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6985 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7183 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4508 u124 124),Z7736,(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1894 u38 38),Z5365,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R Z7282 u82 82),(R u102 Z293 102)⟩,⟨(R u26 Z1241 26),(R Z4704 u124 124),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2130 u106 106),(R Z5656 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6705,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4044 u124 124),(R (R Z7498 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),(R (R Z4887 u106 106) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2295,(R (R Z5842 u106 106) u126 126),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6853,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4294,(R Z7581 u104 104),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5200,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6132,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7047 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1063,Z4544,Z7762,Z1063⟩,⟨(R u102 Z1969 102),(R (R Z5402 u106 106) u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2764,Z6472,Z2764,Z2764⟩⟩,⟨⟨Z349,Z3876,(R (R Z7316 u24 24) u88 88),Z349⟩,⟨(R u26 Z1294 26),Z4752,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2148,(R Z5725 u106 106),Z2148,Z2148⟩,⟨Z2965,(R Z6749 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4162 u106 106),(R (R Z7517 u24 24) u88 88),(R (R u76 Z616 76) u80 80)⟩,⟨Z1479,(R Z5066 u106 106),Z1479,Z1479⟩,⟨Z2342,(R Z5858 u124 124),Z2342,Z2342⟩,⟨Z3202,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z761 15),(R Z4341 u106 106),Z7634,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5247,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6184 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,(R (R Z7090 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7127,(R u65 Z20 65)⟩,⟨Z948,(R Z4444 u106 106),Z7677,Z948⟩,⟨Z1817,(R (R Z5297 u106 106) u126 126),Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6320,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R (R Z7231 u82 82) u104 104),(R u65 Z232 65)⟩,⟨(R Z1097 u24 24),(R Z4648 u126 126),(R Z7819 u104 104),(R Z1097 u24 24)⟩,⟨(R Z2025 u104 104),Z5460,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z6587,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3970 u126 126),(R (R Z7400 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1341,Z4788,Z1341,Z1341⟩,⟨Z2210,(R Z5748 u124 124),Z2210,Z2210⟩,⟨(R u63 Z3023 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z688,Z4210,(R (R (R Z7539 u24 24) u88 88) u104 104),Z688⟩,⟨Z1508,(R Z5136 u124 124),Z1508,Z1508⟩,⟨Z2378,Z5991,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R Z7155 u104 104),(R u1 Z37 1)⟩,⟨Z979,Z4484,Z7703,Z979⟩,⟨(R u36 Z1834 36),Z5323,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2680,(R (R Z6372 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z281,Z3773,(R Z7252 u82 82),Z281⟩,⟨(R Z1154 u24 24),Z4676,Z7845,(R Z1154 u24 24)⟩,⟨Z2084,Z5605,Z2084,Z2084⟩,⟨(R Z2881 u24 24),Z6655,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z512,Z4020,Z7442,Z512⟩,⟨Z1389,(R Z4857 u124 124),Z1389,Z1389⟩,⟨Z2243,(R Z5830 u124 124),Z2243,Z2243⟩,⟨Z3091,(R Z6832 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z715,Z4262,(R (R Z7560 u24 24) u88 88),Z715⟩,⟨Z1540,(R (R Z5177 u106 106) u126 126),Z1540,Z1540⟩,⟨Z2476,Z6079,Z2476,Z2476⟩,⟨(R u63 Z3274 63),(R Z7020 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z7190 u82 82),(R u1 Z91 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4524,Z7740,(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1901 102),(R Z5371 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7287 u82 82),(R u15 Z308 15)⟩,⟨Z1277,Z4712,Z1277,Z1277⟩,⟨Z2135,(R Z5661 u124 124),Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z595 76),Z4124,(R (R Z7502 u24 24) u88 88),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),Z4894,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2304,(R (R Z5846 u106 106) u126 126),Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R Z6866 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4302,Z7596,(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),Z5204,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7052 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3688,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u36 Z160 36)⟩,⟨Z1070,(R Z4548 u124 124),(R Z7776 u104 104),Z1070⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5407 u126 126),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2776 u38 38),(R Z6506 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z375,Z3881,Z7331,Z375⟩,⟨(R u26 Z1298 26),Z4762,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2152,(R Z5731 u126 126),Z2152,Z2152⟩,⟨(R u26 Z2972 26),(R Z6754 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R (R Z7521 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1483,(R Z5071 u124 124),Z1483,Z1483⟩,⟨Z2347,Z5863,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6908 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4352,Z7640,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5260,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6204 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R (R Z7094 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7131,(R u65 Z24 65)⟩,⟨Z952,Z4452,Z7682,Z952⟩,⟨(R u36 Z1822 36),(R Z5302 u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2632 113),Z6348,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3747,(R Z7235 u82 82),(R u65 Z239 65)⟩,⟨Z1112,(R Z4654 u106 106),(R Z7824 u104 104),Z1112⟩,⟨(R u36 Z2035 36),(R Z5486 u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3982,(R (R Z7405 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1357,Z4796,Z1357,Z1357⟩,⟨Z2217,(R (R Z5752 u124 124) u126 126),Z2217,Z2217⟩,⟨(R u63 Z3036 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z692,Z4230,(R (R (R Z7546 u24 24) u88 88) u104 104),Z692⟩,⟨(R u26 Z1512 26),Z5144,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z7164,(R u1 Z41 1)⟩,⟨Z986,Z4492,(R Z7716 u104 104),Z986⟩,⟨(R u36 Z1838 36),Z5348,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2696 u100 100),(R (R Z6378 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z285,Z3813,(R Z7262 u82 82),Z285⟩,⟨Z1174,Z4684,Z7850,Z1174⟩,⟨Z2104,(R Z5634 u106 106),Z2104,Z2104⟩,⟨(R Z2885 u24 24),Z6667,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R Z7472 u104 104),(R u15 Z531 15)⟩,⟨Z1394,Z4879,Z1394,Z1394⟩,⟨Z2248,(R Z5834 u126 126),Z2248,Z2248⟩,⟨Z3095,Z6842,Z3095,Z3095⟩⟩,⟨⟨(R Z719 u80 80),Z4270,(R (R Z7564 u24 24) u88 88),(R Z719 u80 80)⟩,⟨(R Z1550 u126 126),Z5187,(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R Z2501 u104 104),Z6100,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7033,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R (R Z7195 u82 82) u104 104),(R u1 Z104 1)⟩,⟨Z1038,Z4532,(R Z7750 u104 104),Z1038⟩,⟨(R u102 Z1955 102),Z5394,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2739 113),Z6416,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,(R Z7291 u82 82),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z4720 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2140,(R (R Z5692 u106 106) u126 126),Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z6735,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4138,(R (R Z7507 u24 24) u88 88),(R u76 Z605 76)⟩,⟨Z1447,Z4898,Z1447,Z1447⟩,⟨Z2319,(R (R Z5850 u106 106) u124 124),Z2319,Z2319⟩,⟨Z3194,Z6875,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),(R Z4310 u126 126),Z7604,(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),Z5211,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R (R Z7082 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3703,(R Z7216 u82 82),(R u76 Z178 76)⟩,⟨Z1075,(R Z4624 u106 106),(R Z7781 u104 104),Z1075⟩,⟨Z1977,Z5412,Z1977,Z1977⟩,⟨(R u102 Z2782 102),Z6535,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z379 u24 24),Z3885,Z7341,(R Z379 u24 24)⟩,⟨(R u26 Z1302 26),(R Z4766 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2156,(R (R Z5736 u106 106) u124 124),Z2156,Z2156⟩,⟨Z2979,(R Z6759 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R (R Z7526 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1495,Z5077,Z1495,Z1495⟩,⟨Z2352,(R Z5867 u126 126),Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z6920,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4360,Z7647,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),Z5264,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2551 49),(R Z6215 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z7100 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R Z7138 u104 104),(R u65 Z28 65)⟩,⟨Z966,Z4460,Z7686,Z966⟩,⟨(R u36 Z1826 36),(R Z5306 u126 126),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2636 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z261,Z3760,(R (R Z7241 u82 82) u104 104),Z261⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4661 u106 106),(R Z7830 u104 104),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2039,(R Z5491 u106 106),Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,Z3990,(R (R Z7409 u24 24) u88 88),Z459⟩,⟨Z1364,Z4827,Z1364,Z1364⟩,⟨Z2224,(R Z5820 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R Z6811 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z697,Z4240,(R (R (R Z7550 u24 24) u88 88) u104 104),Z697⟩,⟨Z1516,(R Z5165 u106 106),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6015,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z6973,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7172,(R u1 Z45 1)⟩,⟨Z1005,Z4500,Z7729,Z1005⟩,⟨Z1871,Z5352,Z1871,Z1871⟩,⟨Z2700,(R (R Z6384 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z289 102),Z3826,(R (R Z7275 u82 82) u104 104),(R u102 Z289 102)⟩,⟨(R Z1180 u88 88),Z4694,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z5643,Z2121,Z2121⟩,⟨(R Z2907 u88 88),Z6683,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4036,(R (R Z7491 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R Z4883 u106 106),Z1399,Z1399⟩,⟨(R u36 Z2256 36),(R Z5838 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3125 63),Z6847,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4286 u106 106),Z7568,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5192 u124 124) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,(R Z7042 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z1052,Z4538,Z7755,Z1052⟩,⟨(R u102 Z1959 102),(R Z5398 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2750,Z6442,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R (R Z7309 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),(R Z4728 u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2144,(R Z5701 u126 126),Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6742,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4146,(R (R Z7511 u24 24) u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨Z1469,(R Z4902 u126 126),Z1469,Z1469⟩,⟨Z2330,Z5854,Z2330,Z2330⟩,⟨Z3198,Z6882,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),Z4324,Z7624,(R u79 Z754 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5240 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2538 113),Z6168,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R (R Z7086 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3713,(R Z7222 u82 82),(R u1 Z200 1)⟩,⟨Z1083,Z4632,Z7788,Z1083⟩,⟨Z1989,(R Z5416 u126 126),Z1989,Z1989⟩,⟨Z2792,Z6559,Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3911,Z7352,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u26 Z1306 26),Z4776,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2162,Z5740,Z2162,Z2162⟩,⟨Z2986,(R (R Z6765 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z648 79),(R Z4186 u126 126),(R (R Z7530 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1500,Z5083,Z1500,Z1500⟩,⟨Z2360,(R (R Z5872 u124 124) u126 126),Z2360,Z2360⟩,⟨(R u127 Z3248 127),Z6936,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4368 u126 126),Z7658,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5285 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2572 113),(R Z6227 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z7108,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7117,(R u1 Z12 1)⟩,⟨Z924,Z4438,(R Z7672 u104 104),Z924⟩,⟨(R Z1813 u100 100),(R Z5294 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2608 49),Z6292,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7228 u82 82),(R u65 Z225 65)⟩,⟨Z1094,(R Z4642 u124 124),(R Z7799 u104 104),Z1094⟩,⟨Z2016,(R Z5447 u106 106),Z2016,Z2016⟩,⟨(R u63 Z2808 63),Z6579,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3951,Z7395,(R u1 Z426 1)⟩,⟨(R u26 Z1312 26),(R Z4782 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2203,(R Z5745 u124 124),Z2203,Z2203⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R Z6796 u24 24) u88 88),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4204,(R (R Z7536 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u26 Z1505 26),(R Z5095 u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2373 u38 38),(R Z5963 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3253 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7151,(R u65 Z34 65)⟩,⟨Z973,Z4470,Z7696,Z973⟩,⟨(R u36 Z1831 36),(R Z5311 u126 126),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2666 36),(R (R Z6366 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z275,Z3765,(R Z7247 u82 82),Z275⟩,⟨Z1142,(R (R Z4670 u106 106) u126 126),Z7841,Z1142⟩,⟨Z2050,(R Z5502 u126 126),Z2050,Z2050⟩,⟨Z2859,(R Z6637 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z486 76),Z4006,Z7433,(R u76 Z486 76)⟩,⟨Z1376,Z4854,Z1376,Z1376⟩,⟨Z2240,(R Z5826 u124 124),Z2240,Z2240⟩,⟨Z3085,Z6828,Z3085,Z3085⟩⟩,⟨⟨Z706,(R Z4252 u126 126),(R (R Z7557 u24 24) u88 88),Z706⟩,⟨Z1528,(R Z5174 u106 106),Z1528,Z1528⟩,⟨Z2454,(R (R Z6046 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z6990,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7186 u82 82),(R u65 Z68 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4510 u126 126),Z7737,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1896 u38 38),(R Z5366 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2712 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z294,Z3831,(R Z7283 u82 82),Z294⟩,⟨(R u26 Z1242 26),(R Z4706 u126 126),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2131 u106 106),Z5658,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2912,Z6712,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),(R Z4046 u126 126),(R (R Z7499 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1409 26),(R (R Z4888 u106 106) u126 126),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2300,(R Z5843 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6855,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4296,Z7584,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5201 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6135,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z7048 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z1064,(R Z4545 u124 124),Z7765,Z1064⟩,⟨(R u102 Z1970 102),Z5404,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2768,Z6483,Z2768,Z2768⟩⟩,⟨⟨Z353,Z3878,(R (R Z7317 u24 24) u88 88),Z353⟩,⟨(R u26 Z1295 26),Z4757,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2149,Z5728,Z2149,Z2149⟩,⟨Z2966,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4164 u106 106),(R (R Z7518 u24 24) u88 88),(R (R u76 Z617 76) u80 80)⟩,⟨Z1480,Z5068,Z1480,Z1480⟩,⟨Z2343,(R Z5859 u126 126),Z2343,Z2343⟩,⟨Z3203,(R Z6905 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z762 15),(R Z4342 u106 106),(R Z7636 u104 104),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5251 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6199 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7091 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7128,(R u65 Z21 65)⟩,⟨Z949,Z4446,Z7679,Z949⟩,⟨(R u36 Z1819 36),Z5299,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2622 113),Z6335,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R Z7232 u82 82),(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),(R Z4649 u106 106),(R Z7820 u104 104),(R Z1100 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5462 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2823 63),Z6591,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3971 u126 126),(R (R Z7401 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1343,Z4791,Z1343,Z1343⟩,⟨Z2211,(R Z5749 u126 126),Z2211,Z2211⟩,⟨(R u63 Z3024 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,Z4224,(R (R Z7541 u24 24) u88 88),Z689⟩,⟨Z1509,(R Z5137 u126 126),Z1509,Z1509⟩,⟨(R u102 Z2383 102),Z5995,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7157 u104 104),(R u1 Z38 1)⟩,⟨Z980,(R Z4486 u106 106),Z7704,Z980⟩,⟨(R u36 Z1835 36),Z5341,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2686,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z282 102),Z3774,(R Z7255 u82 82),(R u102 Z282 102)⟩,⟨Z1167,Z4678,Z7846,Z1167⟩,⟨Z2089,(R Z5606 u124 124),Z2089,Z2089⟩,⟨(R Z2882 u24 24),Z6656,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4022 u106 106),Z7443,(R u15 Z524 15)⟩,⟨Z1390,(R Z4858 u126 126),Z1390,Z1390⟩,⟨(R u36 Z2244 36),(R Z5831 u126 126),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3092,Z6836,Z3092,Z3092⟩⟩,⟨⟨Z716,Z4264,(R (R Z7561 u24 24) u88 88),Z716⟩,⟨(R Z1547 u90 90),Z5183,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2477,Z6080,Z2477,Z2477⟩,⟨(R u127 Z3298 127),Z7027,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R Z7191 u82 82),(R u1 Z92 1)⟩,⟨Z1023,(R Z4526 u106 106),Z7747,Z1023⟩,⟨(R u102 Z1905 102),(R Z5372 u126 126),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7288 u82 82),(R u15 Z309 15)⟩,⟨Z1280,(R Z4714 u124 124),Z1280,Z1280⟩,⟨Z2137,(R Z5662 u126 126),Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z6722,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4126,(R (R Z7503 u24 24) u88 88),(R u76 Z599 76)⟩,⟨(R u76 Z1428 76),Z4895,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2312,(R Z5847 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R Z6868 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4304,(R Z7598 u104 104),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),Z5205,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6142 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R Z7054 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3692,(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z162 u12 12)⟩,⟨Z1071,(R Z4550 u126 126),(R Z7777 u104 104),Z1071⟩,⟨(R (R u102 Z1974 102) u104 104),Z5408,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2777 u38 38),(R Z6508 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z376 u24 24),Z3882,Z7332,(R Z376 u24 24)⟩,⟨(R u26 Z1299 26),Z4763,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2153,(R Z5733 u106 106),Z2153,Z2153⟩,⟨Z2976,(R Z6755 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R (R Z7522 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1490,(R Z5072 u126 126),Z1490,Z1490⟩,⟨Z2348,(R Z5864 u124 124),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z811,Z4354,Z7642,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z7096,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z7132,(R u65 Z25 65)⟩,⟨Z960,Z4454,Z7683,Z960⟩,⟨(R u36 Z1823 36),Z5303,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2633 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3756,(R Z7236 u82 82),Z247⟩,⟨Z1122,(R Z4656 u106 106),(R Z7825 u104 104),Z1122⟩,⟨(R u36 Z2036 36),(R Z5488 u106 106),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2840 127),Z6607,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3984,(R (R Z7406 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1361,(R Z4797 u124 124),Z1361,Z1361⟩,⟨Z2218,(R Z5817 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3037 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,Z4234,(R (R (R Z7547 u24 24) u88 88) u104 104),Z694⟩,⟨(R u26 Z1513 26),Z5145,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z7166,(R u1 Z42 1)⟩,⟨Z990,Z4494,(R Z7717 u104 104),Z990⟩,⟨(R u36 Z1839 36),Z5349,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6380 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3816,(R Z7263 u82 82),(R u102 Z286 102)⟩,⟨(R Z1176 u88 88),(R Z4688 u124 124),Z7852,(R Z1176 u88 88)⟩,⟨Z2107,(R Z5635 u106 106),Z2107,Z2107⟩,⟨Z2886,Z6672,Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4030,Z7485,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1395 26),Z4880,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u36 Z2250 36),(R Z5835 u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3096,Z6843,Z3096,Z3096⟩⟩,⟨⟨(R Z720 u80 80),Z4272,(R (R Z7565 u24 24) u88 88),(R Z720 u80 80)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5189 u126 126),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6103 u82 82),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3317,(R Z7037 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7198 u82 82),(R u65 Z115 65)⟩,⟨Z1046,Z4534,(R Z7751 u104 104),Z1046⟩,⟨(R u102 Z1956 102),(R Z5395 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2743 113),Z6420,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3862,Z7296,(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z4722 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2141,Z5695,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6736,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z606 76),Z4140,(R (R Z7508 u24 24) u88 88),(R u76 Z606 76)⟩,⟨Z1452,(R Z4899 u124 124),Z1452,Z1452⟩,⟨Z2321,(R (R Z5851 u106 106) u126 126),Z2321,Z2321⟩,⟨Z3195,Z6877,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),(R Z4312 u126 126),(R Z7613 u104 104),(R u79 Z751 79)⟩,⟨Z1645,(R Z5215 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2535 113),Z6151,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7083 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3704,(R Z7217 u82 82),(R u76 Z181 76)⟩,⟨Z1076,Z4626,Z7782,Z1076⟩,⟨Z1978,(R Z5413 u124 124),Z1978,Z1978⟩,⟨Z2783,Z6547,Z2783,Z2783⟩⟩,⟨⟨Z380,Z3886,Z7342,Z380⟩,⟨(R u26 Z1303 26),(R Z4767 u126 126),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2157,(R (R Z5737 u106 106) u126 126),Z2157,Z2157⟩,⟨(R u26 Z2981 26),(R Z6760 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R (R Z7527 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1496,Z5080,Z1496,Z1496⟩,⟨Z2354,(R Z5869 u124 124),Z2354,Z2354⟩,⟨(R u63 Z3240 63),Z6929,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4362 u124 124),Z7651,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1757 102),Z5265,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2568 113),(R Z6216 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,Z7102,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,Z7139,(R u65 Z29 65)⟩,⟨Z967,(R Z4462 u124 124),Z7687,Z967⟩,⟨(R u36 Z1827 36),Z5307,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2645,(R (R Z6359 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z270 u38 38),Z3761,(R Z7243 u82 82),(R Z270 u38 38)⟩,⟨(R Z1127 u82 82),(R Z4662 u106 106),(R Z7831 u104 104),(R Z1127 u82 82)⟩,⟨Z2040,(R (R Z5492 u106 106) u124 124),Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6624,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u26 Z465 26),Z3998,(R (R Z7410 u24 24) u88 88),(R u26 Z465 26)⟩,⟨Z1369,(R Z4836 u124 124),Z1369,Z1369⟩,⟨Z2230,(R (R Z5821 u106 106) u124 124),Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6813,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z702,Z4242,(R (R (R Z7551 u24 24) u88 88) u104 104),Z702⟩,⟨(R u26 Z1517 26),Z5168,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6977,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z1006,Z4502,Z7731,Z1006⟩,⟨Z1885,(R Z5356 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2701 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z290,Z3827,(R (R Z7276 u82 82) u104 104),Z290⟩,⟨Z1181,Z4696,Z1181,Z1181⟩,⟨Z2122,(R Z5646 u126 126),Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u104 104),Z6684,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z550 79),Z4038,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1401,(R Z4884 u106 106),Z1401,Z1401⟩,⟨(R u36 Z2259 36),(R Z5839 u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3126 63),(R Z6849 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4288 u106 106),(R Z7571 u104 104),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5195,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6118,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z7043 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z1053,Z4539,Z7758,Z1053⟩,⟨(R u102 Z1960 102),(R Z5399 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,Z6455,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R (R Z7310 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),(R (R Z4730 u124 124) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2145,(R Z5704 u126 126),Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6743,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4148,(R (R Z7512 u24 24) u88 88),(R (R u76 Z613 76) u80 80)⟩,⟨Z1470,(R (R Z4903 u124 124) u126 126),Z1470,Z1470⟩,⟨Z2338,(R Z5855 u124 124),Z2338,Z2338⟩,⟨Z3199,(R Z6884 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z755 79),Z4326,Z7626,(R u79 Z755 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5243,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2539 113),(R Z6172 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3415,(R (R Z7087 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3718,(R Z7223 u82 82),(R u1 Z201 1)⟩,⟨Z1084,Z4634,Z7790,Z1084⟩,⟨Z1993,(R (R Z5417 u124 124) u126 126),Z1993,Z1993⟩,⟨(R u102 Z2795 102),Z6568,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3927,Z7365,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u26 Z1307 26),(R Z4777 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2189,(R Z5741 u124 124),Z2189,Z2189⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z6779 u24 24) u88 88),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4188 u126 126),(R (R Z7531 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u26 Z1501 26),Z5084,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2361,Z5935,Z2361,Z2361⟩,⟨(R u127 Z3249 127),Z6937,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z875 26),Z4422,Z7659,(R u26 Z875 26)⟩,⟨Z1808,Z5288,Z1808,Z1808⟩,⟨(R u113 Z2573 113),(R Z6228 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R Z7111 u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R Z7121 u104 104),(R u1 Z18 1)⟩,⟨Z940,Z4440,Z7673,Z940⟩,⟨(R Z1814 u100 100),(R Z5295 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2609 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7229 u82 82),(R u65 Z226 65)⟩,⟨Z1095,(R Z4644 u124 124),(R Z7802 u104 104),Z1095⟩,⟨Z2022,(R Z5453 u126 126),Z2022,Z2022⟩,⟨(R u63 Z2811 63),Z6583,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3955,Z7396,(R u65 Z434 65)⟩,⟨(R u26 Z1313 26),(R Z4783 u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2205,(R Z5746 u126 126),Z2205,Z2205⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R Z6797 u24 24) u88 88),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z669,Z4206,(R (R Z7537 u24 24) u88 88),Z669⟩,⟨(R u26 Z1506 26),Z5127,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2374 u38 38),(R (R Z5974 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3254 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7152 u104 104),Z35⟩,⟨Z974,Z4472,(R Z7698 u104 104),Z974⟩,⟨(R u36 Z1832 36),(R (R Z5312 u124 124) u126 126),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2667 36),(R (R Z6368 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z276,Z3769,(R Z7248 u82 82),Z276⟩,⟨(R Z1150 u24 24),(R (R Z4672 u106 106) u126 126),Z7843,(R Z1150 u24 24)⟩,⟨(R Z2054 u38 38),(R Z5601 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2860,(R Z6642 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z496 76),Z4008,(R Z7437 u104 104),(R u76 Z496 76)⟩,⟨Z1382,Z4855,Z1382,Z1382⟩,⟨Z2241,(R Z5827 u126 126),Z2241,Z2241⟩,⟨Z3086,Z6829,Z3086,Z3086⟩⟩,⟨⟨Z707,Z4254,(R (R Z7558 u24 24) u88 88),Z707⟩,⟨Z1529,(R Z5175 u106 106),Z1529,Z1529⟩,⟨Z2465,Z6052,Z2465,Z2465⟩,⟨(R u63 Z3272 63),Z6999,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7187 u82 82),(R u65 Z70 65)⟩,⟨(R Z1020 u82 82),(R Z4512 u126 126),Z7738,(R Z1020 u82 82)⟩,⟨(R u102 Z1899 102),Z5369,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3832,(R Z7284 u82 82),Z300⟩,⟨Z1273,(R Z4708 u126 126),Z1273,Z1273⟩,⟨(R Z2133 u106 106),Z5659,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2920 49),Z6713,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4048 u126 126),(R (R Z7500 u24 24) u88 88),(R u76 Z593 76)⟩,⟨Z1412,Z4890,Z1412,Z1412⟩,⟨Z2302,(R Z5844 u106 106),Z2302,Z2302⟩,⟨(R u127 Z3163 127),(R Z6864 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4298,Z7587,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5202,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6136,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z7049 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R (R (R Z7210 u24 24) u82 82) u88 88),Z139⟩,⟨Z1065,(R Z4546 u124 124),Z7767,Z1065⟩,⟨(R (R u102 Z1971 102) u104 104),Z5405,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2771,Z6492,Z2771,Z2771⟩⟩,⟨⟨Z366,Z3879,(R (R Z7319 u24 24) u88 88),Z366⟩,⟨(R u26 Z1296 26),Z4760,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2150,Z5729,Z2150,Z2150⟩,⟨(R u26 Z2969 26),(R Z6751 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z618,Z4166,(R (R Z7519 u24 24) u88 88),Z618⟩,⟨Z1481,Z5069,Z1481,Z1481⟩,⟨Z2344,(R Z5860 u124 124),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z6906 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4344 u106 106),Z7638,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6200 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R (R Z7092 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z7129,(R u65 Z22 65)⟩,⟨Z950,Z4448,Z7680,Z950⟩,⟨(R u36 Z1820 36),Z5300,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2623 113),Z6339,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R Z7233 u82 82),(R u65 Z237 65)⟩,⟨Z1110,(R Z4650 u106 106),(R Z7822 u104 104),Z1110⟩,⟨(R Z2028 u104 104),(R Z5463 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),Z6595,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3978,(R (R Z7402 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1355,(R Z4792 u106 106),Z1355,Z1355⟩,⟨Z2212,(R Z5750 u124 124),Z2212,Z2212⟩,⟨(R u63 Z3025 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,(R Z4226 u106 106),(R (R Z7542 u24 24) u88 88),Z690⟩,⟨Z1510,Z5140,Z1510,Z1510⟩,⟨(R u102 Z2389 102),Z5996,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3259 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7158,(R u1 Z39 1)⟩,⟨Z984,(R Z4488 u106 106),Z7710,Z984⟩,⟨(R u36 Z1836 36),Z5344,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,(R Z7256 u82 82),(R u102 Z283 102)⟩,⟨Z1168,Z4680,Z7847,Z1168⟩,⟨Z2090,(R Z5607 u126 126),Z2090,Z2090⟩,⟨(R Z2883 u24 24),Z6659,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4024 u106 106),Z7451,(R u15 Z525 15)⟩,⟨Z1392,(R Z4876 u106 106),Z1392,Z1392⟩,⟨Z2245,Z5832,Z2245,Z2245⟩,⟨Z3093,Z6839,Z3093,Z3093⟩⟩,⟨⟨Z717,Z4266,(R (R Z7562 u24 24) u88 88),Z717⟩,⟨(R (R Z1548 u90 90) u126 126),Z5184,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2478,Z6083,Z2478,Z2478⟩,⟨(R u127 Z3299 127),Z7028,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R Z7192 u82 82),(R u1 Z102 1)⟩,⟨Z1025,(R Z4528 u106 106),(R Z7748 u104 104),Z1025⟩,⟨(R u102 Z1906 102),(R Z5390 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,(R Z7289 u82 82),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z4716 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2138,(R Z5689 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R Z6731 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z600 76),Z4128,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u76 Z600 76)⟩,⟨(R u76 Z1437 76),(R Z4896 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2316,(R (R Z5848 u106 106) u124 124),Z2316,Z2316⟩,⟨(R Z3175 u126 126),Z6870,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4306 u124 124),Z7600,(R u79 Z748 79)⟩,⟨Z1629,(R Z5206 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z6144 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7065,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3697,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u76 Z172 76)⟩,⟨Z1072,(R Z4552 u126 126),(R Z7778 u104 104),Z1072⟩,⟨(R u102 Z1975 102),Z5409,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2778 u38 38),Z6512,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z377 u24 24),Z3883,Z7335,(R Z377 u24 24)⟩,⟨(R u26 Z1300 26),Z4764,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2154,(R Z5734 u106 106),Z2154,Z2154⟩,⟨Z2977,(R Z6756 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z630 15),Z4174,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u15 Z630 15)⟩,⟨Z1492,Z5073,Z1492,Z1492⟩,⟨Z2349,(R Z5865 u126 126),Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R Z6913 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4356,(R Z7645 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6211 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,Z7097,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z7133,(R u65 Z26 65)⟩,⟨Z964,Z4456,Z7684,Z964⟩,⟨(R u36 Z1824 36),Z5304,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2634 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z249,Z3758,(R Z7237 u82 82),Z249⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4658 u106 106),(R Z7826 u104 104),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u36 Z2037 36),(R Z5489 u106 106),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2841 127),Z6611,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,(R (R Z7407 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1362,(R Z4798 u126 126),Z1362,Z1362⟩,⟨Z2219,(R Z5818 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3056 127),Z6806,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4236,(R (R (R Z7548 u24 24) u88 88) u104 104),Z695⟩,⟨Z1514,(R Z5146 u124 124),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R (R Z6957 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z7169,(R u1 Z43 1)⟩,⟨(R Z995 u24 24),Z4496,Z7722,(R Z995 u24 24)⟩,⟨(R u36 Z1841 36),(R Z5350 u124 124),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6382 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z287,Z3817,(R Z7264 u82 82),Z287⟩,⟨(R Z1177 u88 88),(R Z4690 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2108,(R (R Z5636 u106 106) u124 124),Z2108,Z2108⟩,⟨Z2896,Z6675,Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4032,(R (R Z7489 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1396 26),(R Z4881 u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u36 Z2253 36),(R Z5836 u126 126),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3097,Z6844,Z3097,Z3097⟩⟩,⟨⟨(R Z721 u80 80),Z4282,(R (R Z7566 u24 24) u88 88),(R Z721 u80 80)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5190 u124 124),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6104 u82 82),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3320,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z1048,Z4536,(R Z7753 u104 104),Z1048⟩,⟨(R u102 Z1957 102),(R Z5396 u126 126),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2744 113),Z6428,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R (R Z7307 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1287,(R Z4724 u124 124),Z1287,Z1287⟩,⟨Z2142,Z5698,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6738,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z607 76),Z4142,(R (R Z7509 u24 24) u88 88),(R u76 Z607 76)⟩,⟨Z1464,(R Z4900 u126 126),Z1464,Z1464⟩,⟨Z2326,(R (R (R Z5852 u106 106) u124 124) u126 126),Z2326,Z2326⟩,⟨Z3196,Z6878,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R Z7615 u104 104),(R u79 Z752 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5236,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2536 113),Z6159,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7084 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3708,(R Z7218 u82 82),(R u76 Z184 76)⟩,⟨Z1081,Z4628,Z7786,Z1081⟩,⟨Z1980,(R Z5414 u126 126),Z1980,Z1980⟩,⟨(R u102 Z2789 102),Z6548,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3895,Z7349,(R (R Z400 u80 80) u88 88)⟩,⟨(R u26 Z1304 26),Z4768,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨(R u26 Z2983 26),(R Z6761 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4182 u124 124),(R (R Z7528 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1497,(R Z5081 u106 106),Z1497,Z1497⟩,⟨Z2355,(R Z5870 u126 126),Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4364 u124 124),Z7655,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5266 u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2569 113),(R Z6219 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7104,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,Z7140,(R u65 Z30 65)⟩,⟨Z969,(R Z4464 u124 124),Z7688,Z969⟩,⟨(R u36 Z1828 36),(R Z5308 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2647,(R (R Z6362 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z271 u38 38),Z3762,(R Z7244 u82 82),(R Z271 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4664 u106 106),Z7833,(R (R Z1128 u82 82) u88 88)⟩,⟨(R u36 Z2047 36),(R (R Z5493 u106 106) u126 126),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2850 127),Z6628,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4000,Z7412,(R u26 Z476 26)⟩,⟨Z1370,Z4851,Z1370,Z1370⟩,⟨Z2236,(R (R Z5822 u106 106) u126 126),Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6815,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z703,Z4244,(R (R Z7553 u24 24) u88 88),Z703⟩,⟨(R u26 Z1518 26),Z5169,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6023,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z6979,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7175 u82 82),(R u65 Z63 65)⟩,⟨Z1016,Z4504,(R Z7734 u104 104),Z1016⟩,⟨Z1886,Z5360,Z1886,Z1886⟩,⟨(R u49 Z2705 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3828,(R (R Z7277 u82 82) u104 104),(R u102 Z291 102)⟩,⟨Z1235,Z4698,Z1235,Z1235⟩,⟨Z2125,(R Z5648 u124 124),Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u104 104),Z6688,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,(R (R Z7496 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1403,(R Z4885 u106 106),Z1403,Z1403⟩,⟨(R u76 Z2275 76),(R Z5840 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3127 63),Z6850,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4290,Z7574,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5196,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7044 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z1057,Z4540,Z7759,Z1057⟩,⟨(R u102 Z1967 102),(R Z5400 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2755,Z6460,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),(R (R Z4732 u124 124) u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2146,(R Z5706 u126 126),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4158,(R (R Z7513 u24 24) u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨Z1471,Z5057,Z1471,Z1471⟩,⟨Z2339,(R Z5856 u126 126),Z2339,Z2339⟩,⟨Z3200,(R (R Z6887 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4328,Z7629,(R (R u79 Z757 79) u80 80)⟩,⟨Z1659,Z5244,Z1659,Z1659⟩,⟨(R u113 Z2540 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3719,(R Z7224 u82 82),(R u1 Z211 1)⟩,⟨Z1085,Z4636,Z7791,Z1085⟩,⟨Z2001,Z5432,Z2001,Z2001⟩,⟨(R u102 Z2798 102),Z6571,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3931,(R Z7378 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u26 Z1308 26),Z4778,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2191,(R Z5742 u126 126),Z2191,Z2191⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z6793 u24 24) u88 88),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4190,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z657 79)⟩,⟨Z1502,Z5085,Z1502,Z1502⟩,⟨Z2364,Z5955,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z6939 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z887,Z4424,Z7664,Z887⟩,⟨Z1809,Z5289,Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,Z7112,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38643 ok38643)
