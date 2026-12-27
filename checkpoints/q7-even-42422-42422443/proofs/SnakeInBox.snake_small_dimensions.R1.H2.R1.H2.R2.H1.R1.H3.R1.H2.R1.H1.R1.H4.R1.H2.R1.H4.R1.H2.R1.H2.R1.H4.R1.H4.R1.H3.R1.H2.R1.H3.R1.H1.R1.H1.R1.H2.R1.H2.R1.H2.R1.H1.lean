import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 101160975990840) (lf 57349)) (node (lf 1368227) (lf 13825114190) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 990882084351082532) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 765688907835981836) (lf 7718199347) (lf 7718199347))) (node (node (lf 79174032212100) (lf 1335340) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660560) (lf 1008911881727377460) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 122607895183416) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 9002776801278559600660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 123155771523096) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 1008926177123582030) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 120959097602136) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 8707691955289546227748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 927827290783072284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1004392886252634124) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 6789203534629336137736) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 7305739408983605051434) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3195235) (lf 990900775847329862) (lf 1204363)) (node (lf 10847144907794593103878) (lf 16107962480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028331806795) (lf 909832139229970470) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528305913909) (lf 8707691942095406694412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 123157516812342) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603545) (lf 108858027212870) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315707) (lf 81369766690836) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 16912449560) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 136354475212884) (lf 66524279136281) (lf 66524279136281)) (node (lf 942147) (lf 1099000919389798492) (lf 942147) (lf 942147)) (node (lf 17248821441) (lf 990882084149657636) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312397) (lf 13422362668) (lf 10537312397) (lf 10537312397)) (node (lf 1876169) (lf 122604942458892) (lf 1876169) (lf 1876169)) (node (lf 62129722712109) (lf 74772696924168) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227955) (lf 93464394596394) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074117765) (lf 3342701) (lf 1098989367538286666) (lf 11074117765)) (node (lf 129205167055019) (lf 123158187737132) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271052884099144) (lf 860288695306485802) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 9298276040563618513076) (lf 1098955282677628940) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731940485) (lf 9664036880) (lf 9731940485) (lf 9731940485)) (node (lf 31339638464533) (lf 9298086860234290741312) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 990902975072010314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599021) (lf 6789149506826970382372) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691192343) (lf 1080969471201902616) (lf 3691192343) (lf 3691192343)) (node (lf 11584834533905444192282) (lf 1117024664016584816) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852597349) (lf 630578720528236552) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 9003074047650059616292) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 12080283700) (lf 1319055) (lf 1319055)) (node (lf 127007083520135) (lf 1004411578487455764) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135039063399416036) (lf 6789068428839538032652) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 828760193340211250) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 1062964968028831826) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 1117010363385823276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 122607492530226) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 7453223277486374420500) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 1008919575892967440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 1008926176720928840) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567303803656110108) (lf 6980100176) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 909407) (lf 6789203550022498926628) (lf 909407) (lf 909407))) (node (node (lf 84628054252196339615170568) (lf 105563585773596) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980074653) (lf 74773166686216) (lf 16980074653) (lf 16980074653)) (node (lf 6912794663) (lf 7453223270889304653832) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 8707691956389057855526) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 109964048269376) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 1099000914557960212) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855513644349823500462) (lf 7748371178268217606156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359055) (lf 1098976173398622258) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548869) (lf 3342681) (lf 1098979471933440056) (lf 548869)) (node (lf 10773132750418740527108) (lf 14630469716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1810635) (lf 1062939679261450276) (lf 1810635) (lf 1810635)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576454) (lf 12215148598) (lf 109960827576454) (lf 109960827576454)) (node (lf 32439284441139) (lf 963869282075836468) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 105015709335608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437688) (lf 7305739396888977145876) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134659219) (lf 12080021528) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1080987069696573518) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668572) (lf 14966128728) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067521) (lf 891802892078989348) (lf 8658067521) (lf 8658067521))) (node (node (lf 10477894764999764770828) (lf 123155771981852) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047669792) (lf 801717705861644300) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 8117396148228301717546) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3342691) (lf 108858631192646) (lf 1089541)) (node (lf 819750800901554310) (lf 138554572243056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 1004418176765280294) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582258228) (lf 891789699013197836) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1155085) (lf 123159128072270) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1008911882130030650) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 108858631249990) (lf 66526426865737) (lf 66526426865737)) (node (lf 9298289549712696230074) (lf 945837291514511380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 5637505048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 1008926177660452950) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 134155384815720) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 945846087607533604) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 16107044908) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 122604942589964) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 1098953083654373384) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522869) (lf 1098971775352045610) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3482023) (lf 1098993765584617552) (lf 1351813)) (node (lf 1053937981793255562) (lf 109956800512044) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884049936) (lf 122606955659306) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1135043461982748852) (lf 76972793987084) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 11363716797751741530132) (lf 1008926176184057920) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139083) (lf 1062960569982378058) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050861) (lf 747687705076613156) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429642899) (lf 15033073688) (lf 14429642899) (lf 14429642899)) (node (lf 12550824091) (lf 630578720997998600) (lf 12550824091) (lf 12550824091)) (node (lf 7852564517) (lf 6051198663690790535176) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 765703203097755686) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 138550545711156) (lf 1269903) (lf 1269903)) (node (lf 1035941177416278150) (lf 1004418175557320724) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211023) (lf 7748299120674179547148) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 8707691962986127622194) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 1098993765584797778) (lf 13355901063)) (node (lf 16040452267) (lf 136354475212844) (lf 16040452267) (lf 16040452267)) (node (lf 133055269986450) (lf 122607492595762) (lf 133055269986450) (lf 133055269986450)) (node (lf 66528440393817) (lf 8117306064141126238228) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 44531361882121) (lf 1116971880478834704) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443154597) (lf 1080987069293920328) (lf 16443154597) (lf 16443154597)) (node (lf 139103322218715) (lf 134148203995216) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 801730899531415588) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 15033663516) (lf 3959660571) (lf 3959660571)) (node (lf 16980025501) (lf 122604674023432) (lf 16980025501) (lf 16980025501)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 91265371340838) (lf 3522841) (lf 3522841))) (node (node (lf 10805813393) (lf 119859653066816) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 1004400584444756004) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 8707601870102859120652) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244369) (lf 7453376419664914595896) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 101162049798200) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 16912449620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906463885) (lf 860280998456541222) (lf 15906463885) (lf 15906463885)) (node (lf 16846315699) (lf 801717704855011340) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 13423108168) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319406406334308386) (lf 1080987067951743028) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116066455) (lf 1098979471933562936) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 828743701202665492) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 13422362648) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 123159664312404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 134153237332056) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 909817290051633188) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875768844) (lf 1008926173768138780) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581241) (lf 1004411577950584844) (lf 1581241) (lf 1581241)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 7453376411968333201450) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1098987168515031110) (lf 1409392645)) (node (lf 1400875) (lf 98961684070444) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1004423674323501094) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 909804096448970764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652990688889487364) (lf 123159664943190) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 1008926175781404730) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900403601495457864) (lf 1098987168514957382) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727329366109) (lf 81370840498196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516339626117) (lf 98961684070424) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184567) (lf 1117015867252473942) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 6051162634893771505672) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 990882084149723172) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 105564793733166) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 1099000914021089292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314358828) (lf 990866690986934280) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522871) (lf 1062942977796276266) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 134148203937872) (lf 2617319431)) (node (lf 59926403964965) (lf 1117002666804314156) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 93465468461098) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896983) (lf 9003001976861882023948) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956871) (lf 1116971880478507024) (lf 9731956871) (lf 9731956871)) (node (lf 12148170917) (lf 9298239982621621616704) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956933029609626) (lf 115455096930384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484317) (lf 7305676355290286866468) (lf 16980484317) (lf 16980484317))) (node (node (lf 963870385950048390) (lf 123159932780568) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 860278797419986952) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007269) (lf 8117233999950018412552) (lf 2007269) (lf 2007269)) (node (lf 3326221) (lf 9002812839971183280166) (lf 3326221) (lf 3326221))) (node (node (lf 1564823) (lf 131953610063926) (lf 1564823) (lf 1564823)) (node (lf 48933703852103) (lf 990873288258060308) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194343) (lf 9002677717688710758412) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 9002920932959310135346) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 129749620686936) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 6715425586424339398702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 1062972119552196658) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077785) (lf 6789149498030877360148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 1008926172962832400) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 981897974504915022) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 122609640079442) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 9002812838871671652388) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 810733698323677212) (lf 10537361547) (lf 10537361547)) (node (lf 138551351525532) (lf 122604674154504) (lf 138551351525532) (lf 138551351525532)) (node (lf 66528037642313) (lf 8707610875103090622472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 1098969576328790054) (lf 3359007) (lf 3359007))) (node (node (lf 15100813457) (lf 138551351017536) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 909817291058266148) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323209296) (lf 7305658327697637818380) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3162451) (lf 891813888269008952) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 9003002001051137835064) (lf 1335429)) (node (lf 1026919682161262724) (lf 136353804124246) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906611341) (lf 860288695038050342) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867123) (lf 7453313345080875483148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 1835043) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 8855301946572114755638) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553853078) (lf 108858027147334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 9002839851673342902292) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 14630469656) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 1080983764853276756) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 122610311299164) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 8707773020082839044132) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345243) (lf 12080021548) (lf 14832345243) (lf 14832345243)) (node (lf 17248559289) (lf 122604942393356) (lf 17248559289) (lf 17248559289)) (node (lf 16846250155) (lf 909801896888844296) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 8707755008982864412714) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 990902974870650954) (lf 10000343173)) (node (lf 32438747488267) (lf 123157516566572) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434569) (lf 1062940778773078054) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028021) (lf 76971720179724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321394720907) (lf 981863889643962384) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 900825484228100160) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 1004418179181199434) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347548) (lf 1062930883168501780) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98966046916740) (lf 1080963973643681816) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 1117015867520909402) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8707854084876131860516) (lf 3326211) (lf 3326211))) (node (node (lf 516111) (lf 100067638165556) (lf 516111) (lf 516111)) (node (lf 127007486189767) (lf 1004396185324437524) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091621) (lf 1062924286098735112) (lf 139104396091621) (lf 139104396091621)) (node (lf 3350935) (lf 1062942977796407338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 129749620686928) (lf 4765048839)) (node (lf 1351139264859291660) (lf 15033073708) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102158438002440724053245970) (lf 1004403883919212594) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 6272631656766815633428) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 1008911879311458320) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 981894675970031688) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398294557) (lf 14965997648) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 8117333094534983532580) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846089) (lf 138553498501144) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953542813) (lf 891787499385962504) (lf 12953542813) (lf 12953542813)) (node (lf 7986815079) (lf 6272631650169745866760) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 7748461264554416341030) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 109963645616186) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 1062930883168428052) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 6789140486433576091660) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 1098976173398556722) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205143287027277830) (lf 3506559) (lf 1098999263142936668) (lf 9740205143287027277830)) (node (lf 16174817425) (lf 123156979941422) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158293) (lf 1004411580903374904) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 765693305882492948) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715085) (lf 1117015862554853392) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1008923978100293710) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1062964968028889170) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 7748461263454904713252) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 1008911880116764700) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1099000913752653832) (lf 516155) (lf 516155)) (node (lf 13282196222757368004680) (lf 765686708812726280) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178789) (lf 1098969576328986662) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 15034024008) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1004418176631062564) (lf 13893197963) (lf 13893197963)) (node (lf 1990771) (lf 8707610877302113878028) (lf 1990771) (lf 1990771)) (node (lf 3293523) (lf 8117477220718175928376) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 990893079265935416) (lf 90117)) (node (lf 1400995) (lf 15034073166) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 1004423674189283364) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 765688908372852748) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 548908) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660560) (lf 8855301945472603127860) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 1004418177973239864) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 6789203541226405904404) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 1116978477548142616) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 8855419053356566134862) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 120952655151192) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 9002839860469435924516) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 8043708243428550230044) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 860278797688422412) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 801715505831755784) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 7453313361573549899818) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3228003) (lf 1062958370958999622) (lf 1335435)) (node (lf 10847144912192639614982) (lf 16644833400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523106831) (lf 1004413778718703654) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329169461) (lf 9002839847275296391180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (node (lf 133602810945683) (lf 1008923976489680950) (lf 133602810945683) (lf 133602810945683)) (node (lf 66526426882121) (lf 122608834773062) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 81370840432660) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 98959536521240) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 138553498501204) (lf 35737953542169) (lf 35737953542169)) (node (lf 942115) (lf 129749620686943) (lf 942115) (lf 942115)) (node (lf 9482761497348356702400) (lf 90166933454884) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506572181645) (lf 688172) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646725) (lf 990868890211549196) (lf 1646725) (lf 1646725)) (node (lf 62129722662957) (lf 990866690986868744) (lf 62129722662957) (lf 62129722662957)) (node (lf 3277107) (lf 990885382684540970) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1155205) (lf 3285391) (lf 115454627168336) (lf 1155205)) (node (lf 129204361715851) (lf 1080969471201902636) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513254010252492816) (lf 1004411579963850794) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1135043461982863540) (lf 8117513225325939146764) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10537279629) (lf 105562780467216) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864357) (lf 123158187900992) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 1004423676739420234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 7305658340891777351716) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838675991) (lf 123158724673560) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 1135039062526099568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258149) (lf 630578721601978376) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 6789167522324991524902) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 15033860148) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1004413777510744084) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 828760193877082162) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 1098993765584666706) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 123159932780588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 1004418177570586674) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 738671708118220820) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 981863889644453904) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 8855419050058031251528) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567320846287716380) (lf 14966128720) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 115457138689183988937637950) (lf 7305712384087305895972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 109961632350236) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953493661) (lf 122604673957896) (lf 12953493661) (lf 12953493661)) (node (lf 16040911047) (lf 738665111048454152) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 9002839861568947552294) (lf 3408153) (lf 3408153))) (node (node (lf 2214797329) (lf 113262583201856) (lf 2214797329) (lf 2214797329)) (node (lf 13490512009) (lf 860278799299035172) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 738667310608580620) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 1062947375842918450) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 945857082723811384) (lf 90119)) (node (lf 10773348927599370608674) (lf 1835092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1941707) (lf 1062972118612672548) (lf 1941707) (lf 1941707)) (node (lf 16577880275) (lf 6789203536828359393292) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960827576452) (lf 12885426211) (lf 109960827576452) (lf 109960827576452)) (node (lf 30240126951443) (lf 123157382594612) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215052822) (lf 1062954527768805432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200477880) (lf 7453313349478921994260) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403094675) (lf 12214255640) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1117015866715603022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095008) (lf 129755190755416) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034801) (lf 891802893152731172) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875818004) (lf 1116978477548601372) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320504) (lf 860288693293219852) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040960235) (lf 828737103596027912) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 828755796904312874) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3178857) (lf 1062958370959065158) (lf 872488965)) (node (lf 1035927981531652258) (lf 138555109113976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 105014501244966) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434528969722038816768052) (lf 8707754992490189996044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 24740957921293) (lf 1080977167783411747) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 9150449853951027707962) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972287513) (lf 122608834904134) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 15032746008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308769138242387992) (lf 9150566962934502342742) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1990885) (lf 1099008059235991647) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 8117513238520078680100) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 16643981356) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 1062926485121916940) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 945830694444744712) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359031) (lf 945849386142416938) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3539313) (lf 120952453791824) (lf 1105927)) (node (lf 1053944578863022218) (lf 963880277192015916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 105014769680426) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 1062926485121859596) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 15033565200) (lf 5301739535) (lf 5301739535)) (node (lf 12416622771) (lf 1080987068757049408) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675210) (lf 1062972121162809418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 8707610890496253411364) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159239) (lf 136347495596056) (lf 12282159239) (lf 12282159239)) (node (lf 16845856947) (lf 1004379691844468744) (lf 16845856947) (lf 16845856947)) (node (lf 16443613413) (lf 6789068426640514777096) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 8707628905994274553894) (lf 3195149) (lf 3195149))) (node (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 1035945575462789254) (lf 105013293285396) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584210991) (lf 666609716570521612) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 9002839868166017318962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 120953259130968) (lf 13356032135)) (node (lf 11745419407) (lf 138553498501164) (lf 11745419407) (lf 11745419407)) (node (lf 133055538421906) (lf 1004423675128807474) (lf 133055538421906) (lf 133055538421906)) (node (lf 66528440295513) (lf 738671709728833556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10035172900632860393480) (lf 8043744265628499492880) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443154581) (lf 1117015866312949832) (lf 16443154581) (lf 16443154581)) (node (lf 16980353243) (lf 134155384815696) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 8117369123332002562084) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 131951865233436) (lf 6107144219) (lf 6107144219)) (node (lf 105565599989916) (lf 990866691188293640) (lf 105565599989916) (lf 105565599989916)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 990883183661285414) (lf 3391773) (lf 3391773))) (node (node (lf 12953329821) (lf 15033958464) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 860288694903832612) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084153425) (lf 9002749775282748817420) (lf 70926084153425) (lf 70926084153425)) (node (lf 3260753) (lf 891813886658396216) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1062950674377670712) (lf 1106053)) (node (lf 98967120789636) (lf 119861129461846) (lf 98967120789636) (lf 98967120789636)) (node (lf 1941725) (lf 1004396186532397094) (lf 1941725) (lf 1941725)) (node (lf 16309182643) (lf 8707664920497642422284) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 1335380) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 1135030263480287284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 1099000916973879352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 8117396136133673811988) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 13825064984) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1080981565829988436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 134148203995224) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 7748542328248197529636) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 1080987066341130268) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581217) (lf 909804096918732812) (lf 1581217) (lf 1581217)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 891806190077001770) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 9003074066341757288518) (lf 2483134469)) (node (lf 32438747504683) (lf 123157382332460) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 105014501376038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 909804097522712588) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9887652997286160605194) (lf 123159933378650) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1482805) (lf 8855419042361449857082) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 1099000917913403462) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020102025499227619436) (lf 1062930883168370708) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 810733704834072708) (lf 123157382332440) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 1135030265761988694) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892515) (lf 6124949611188743929864) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 90166933520420) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 109962840309806) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 1004392886789505044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 74773770731528) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211577) (lf 990885383489945642) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 120953259130960) (lf 4764803079)) (node (lf 59926403964941) (lf 123159127375916) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026183699) (lf 1062942977796333610) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 1062926485121990668) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 1134986279256424464) (lf 11745239183) (lf 11745239183)) (node (lf 12148170901) (lf 927851480038883400) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 122609640030288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 7453250307880231714852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759285257) (lf 1080983764853276696) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 1004393985495842824) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 7305739406784581795878) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 136351656640566) (lf 1826967) (lf 1826967)) (node (lf 57729796874311) (lf 1004423673115541524) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194319) (lf 6125057699778824273932) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 97862441107506) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 134148204068952) (lf 9739988966106397196292)) (node (lf 12953444497) (lf 1008911881324724270) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369429) (lf 1098983324385181746) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077753) (lf 747678907372978196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 8855419019271705673744) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 123159127425102) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 1004423677276291154) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 7305739405685070168100) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 85767544471580) (lf 12550643867) (lf 12550643867)) (node (lf 138550948823196) (lf 1062924286098661384) (lf 138550948823196) (lf 138550948823196)) (node (lf 108807751488355205487820872) (lf 6789167505832317108232) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 990883183661350950) (lf 3408159) (lf 3408159))) (node (node (lf 15101075617) (lf 113263120072776) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 1004413778584485924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 747674509326467084) (lf 16175194349) (lf 16175194349)) (node (lf 3195219) (lf 8707755016679445807160) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1062950674377801784) (lf 1138823)) (node (lf 1026919682161262724) (lf 15034171482) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129757137682572) (lf 1004403883113906214) (lf 129757137682572) (lf 129757137682572)) (node (lf 66528306159701) (lf 828739302619283468) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624254603) (lf 1835171) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 9298023804341949300790) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 122608834707526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707754996888236507156) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 1835032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1117012562409111636) (lf 66524279136309) (lf 66524279136309)) (node (lf 843843) (lf 1062970465587028060) (lf 843843) (lf 843843)) (node (lf 17249018049) (lf 9002920925262728740900) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 12214255660) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 1004418175020449804) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 909801897425715208) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 909820588586516522) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 111057654448202) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1116992771199516716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523123217) (lf 1062972118746890278) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205941) (lf 990868890010124300) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731940491) (lf 123154966183952) (lf 9731940491) (lf 9731940491)) (node (lf 29140480991253) (lf 1008916280579260480) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 111063492919370) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824900700) (lf 1098959680724336660) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 810733704834072708) (lf 123157785034776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261814) (lf 1135030266030424154) (lf 136352328261814) (lf 136352328261814)) (node (lf 1089999768121016482) (lf 7305541231908302716936) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3350935) (lf 9003001990056021557284) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 102266661453876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 1004400583371014164) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175177957) (lf 9003074032256896827400) (lf 16175177957) (lf 16175177957)) (node (lf 3375425) (lf 1098971775352242218) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 134148204068944) (lf 9597689991)) (node (lf 1433647) (lf 131948912214060) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1004411580500721714) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 6567779561946705330196) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 9298023783451228373008) (lf 11745222791) (lf 11745222791)) (node (lf 12416622757) (lf 123158724771912) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 120952655151184) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 765702103586127908) (lf 1007711) (lf 1007711))) (node (node (lf 84626873552489231146975240) (lf 10469343260) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980123835) (lf 1004411577682149384) (lf 16980123835) (lf 16980123835)) (node (lf 7047274567) (lf 6567779555349635563528) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 828753596807315494) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 15033909306) (lf 1318945) (lf 1318945)) (node (lf 57730333810761) (lf 1062972117538930708) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 7305649320498383061004) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 9002956961756329164850) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205143287027277828) (lf 1335320) (lf 1099008059235991656) (lf 9740205143287027277828)) (node (lf 12886327440) (lf 6863008549512073887796) (lf 12886327440) (lf 12886327440)) (node (lf 64327672078421) (lf 1004413779926663224) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 765693306419363860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805715081) (lf 1135030261064368144) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 8855401038958056620110) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 1062972121699680338) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 828752497295687716) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 7600959364060951412764) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 666609717040283660) (lf 516151) (lf 516151)) (node (lf 13282196226605860044872) (lf 765686709349597192) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195173) (lf 801734197529428010) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 131954818023496) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 105014367027236) (lf 15772377291) (lf 15772377291)) (node (lf 7986913395) (lf 9002758782482003574796) (lf 7986913395) (lf 7986913395)) (node (lf 3408215) (lf 909828286778523704) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 101162049732664) (lf 155653)) (node (lf 1466531) (lf 136353267253326) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 90166933577764) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 8117333081340843999244) (lf 16846332147) (lf 16846332147))) (node (node (lf 900799099506311300) (lf 11678277678) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107700368) (lf 1008916279773954100) (lf 16107700368) (lf 16107700368)) (node (lf 48934106587207) (lf 105015709204536) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 801722102901522452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 360472) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 9150566958536455831630) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 122610311200856) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 7453376408669798318116) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 1008919576698273820) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 1004393985764278284) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 801715506368626696) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 828755795293700138) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3260771) (lf 1098987168514834502) (lf 1335443)) (node (lf 100617059360903) (lf 16913268860) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 105014501179430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 891789697402585100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624500363) (lf 123158725419080) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 1080987068085960758) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106505241) (lf 990900776048754758) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 1062930883168305172) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801155093) (lf 100059182366744) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 1117024657037197396) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 129757338239080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1062939679261327396) (lf 3162371) (lf 3162371))) (node (node (lf 14832345237) (lf 14362001452) (lf 14832345237) (lf 14832345237)) (node (lf 1876101) (lf 1004423672578670604) (lf 1876101) (lf 1876101)) (node (lf 68727060930605) (lf 74773770665992) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309875) (lf 93465468338218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 990907372917112912) (lf 11074183301)) (node (lf 837765199679471754) (lf 1116998268757737516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396716465226540187664) (lf 1004413778987139114) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1117027414004498612) (lf 9002956940865608237068) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537246853) (lf 109960827043856) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 8043744292016778559552) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825607806998102042) (lf 111057654505546) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 7453232293481722200100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838921751) (lf 981897974504865816) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 1135043460572610680) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852630117) (lf 8707493781512778776584) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7305676356389798494246) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 131953475846196) (lf 1826977) (lf 1826977)) (node (lf 1035945575865450695) (lf 81370236452884) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584211051) (lf 7453151215494289850380) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 8117396152626348228658) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9003002015344788996178) (lf 13355835527)) (node (lf 11745452199) (lf 1117012562409111596) (lf 11745452199) (lf 11745452199)) (node (lf 133055538446547) (lf 105015306551346) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577650871) (lf 7748371182666264117268) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 123154966675472) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 9150566955237920948296) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846287667228) (lf 129749620613200) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2105595) (lf 7453286336677250744356) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107194376) (lf 10469670940) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980123829) (lf 1004418174752014344) (lf 16980123829) (lf 16980123829)) (node (lf 16040911015) (lf 738665111585325064) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 8707755006783841157158) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 12885590080) (lf 4362346521) (lf 4362346521)) (node (lf 13490503816) (lf 1004393987374891044) (lf 13490503816) (lf 13490503816)) (node (lf 62129856946281) (lf 8117306059743079727116) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178833) (lf 1098976173398753330) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 945857083797553208) (lf 155655)) (node (lf 10773348923200854310916) (lf 16107044948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663117) (lf 1098968476817285156) (lf 1663117) (lf 1663117)) (node (lf 16577880243) (lf 7305712370893166362636) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (node (lf 32439150206995) (lf 1008923976355463220) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164807) (lf 1062950674377728056) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200461496) (lf 828743700665794580) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013707411) (lf 12482723864) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1135030265225117774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 129749620613208) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 8707755005684329529380) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875817996) (lf 8043744272225569259548) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11806492703664705568800) (lf 1004403881369075724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 828737104132898824) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 8707691958588081111082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1098987168514900038) (lf 1409359877)) (node (lf 1035923583015338118) (lf 819754091852234796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 122606687289382) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676543674628493180980) (lf 9002902897670079692812) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 80999653353768227677749252) (lf 119857706909780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 1008919578711539770) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426865689) (lf 1062958370959122502) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732084845) (lf 9002956945263654748180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840616371454885892) (lf 136347495268376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115288719541) (lf 9298140915524447191126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 1099008066416705644) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 8707809048879858073636) (lf 3227907) (lf 3227907))) (node (node (lf 270359) (lf 16912449580) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 1062972117002059788) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 8117513223126915891208) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424567) (lf 990885382684606506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 6980042832) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 123158724673580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757764691) (lf 93464864423978) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 1098955282677694476) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 136349106503696) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 1117015865776078912) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 1098989367538212938) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549869) (lf 6567806592340562624548) (lf 16980549869) (lf 16980549869))) (node (node (lf 14429642887) (lf 981902372551442456) (lf 14429642887) (lf 14429642887)) (node (lf 12550758555) (lf 1004384089891045384) (lf 12550758555) (lf 12550758555)) (node (lf 1941733) (lf 666607517010395144) (lf 1941733) (lf 1941733)) (node (lf 3244301) (lf 6789203551122010554406) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 109963377180726) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442438) (lf 81370236518420) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449731119) (lf 8117234002149041668108) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 8707755013380910923826) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 1062970465587003480) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 1135039055815114796) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113170) (lf 97863514972210) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528440295481) (lf 8707601874500905631764) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10035389081661512728588) (lf 1008923973939544080) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134702322458773) (lf 1135030264822464584) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853149) (lf 115461539430482) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 801730900605157412) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 136349911810076) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525556) (lf 1004423672310235144) (lf 138551351525556) (lf 138551351525556)) (node (lf 1108016365720617126) (lf 6272640657369000624136) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490077) (lf 91266445082662) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 131954281152576) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 1004403882979688484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 6272640659568023879692) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293521) (lf 891813887195267128) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1098979471933505592) (lf 1138821)) (node (lf 125356406513826) (lf 15034138710) (lf 125356406513826) (lf 125356406513826)) (node (lf 1810573) (lf 860285396503117862) (lf 1810573) (lf 1810573)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 864791189650931766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 909835982755938374) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 828743702276407316) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 688152) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1117010363385823316) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 134155384815704) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 909817290588504100) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361557) (lf 1117015863360159772) (lf 10537361557) (lf 10537361557)) (node (lf 2105537) (lf 1004413776973873164) (lf 2105537) (lf 2105537)) (node (lf 16040943787) (lf 891787498916200456) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 8117459198623085019178) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 111056580640842) (lf 2483200005)) (node (lf 25841543503883) (lf 1080962874132037676) (lf 25841543503883) (lf 25841543503883)) (node (lf 1071978770998018190) (lf 91266445205542) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664576181) (lf 8707773006888699510796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887652997285959254020) (lf 9663873040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 1080987068354396218) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900403601495457816) (lf 111057050402890) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 14020102025499227619420) (lf 1098959680724205588) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85771907383428) (lf 1080962874132037656) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 9150666042126304673878) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990891) (lf 6272523563778688778248) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1062939679261392932) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 11677630510) (lf 778267) (lf 778267)) (node (lf 98531217821732469624815622) (lf 860278798225293332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177963) (lf 1062924286098604040) (lf 16175177963) (lf 16175177963)) (node (lf 3359035) (lf 8707854088174666743850) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3342709) (lf 1062970465587003472) (lf 4764852231)) (node (lf 59926403915789) (lf 1080977167783411756) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222141603906) (lf 1062972119015325738) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 1098955282677825548) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 1008905282241593360) (lf 13892722831) (lf 13892722831)) (node (lf 16443154611) (lf 1008919579651063880) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 12818514000) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 765702101975515172) (lf 1056891) (lf 1056891))) (node (node (lf 48929945329673) (lf 131956428636184) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1004400582565707784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876133) (lf 9002677715489687502856) (lf 1876133) (lf 1876133)) (node (lf 3457297) (lf 7453313359374526644262) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 138550679928886) (lf 1564815) (lf 1564815)) (node (lf 44535120453641) (lf 81370840555540) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 6272631652368769122316) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 97863514849330) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 1099008059235991640) (lf 9740205138888510980100)) (node (lf 16174817455) (lf 9150449847353957941294) (lf 16174817455) (lf 16174817455)) (node (lf 64327672045651) (lf 1099000916571226162) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305946681) (lf 9002758786880050085908) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88520417976457) (lf 9150566924451595370512) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 1080977167783460942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 115455701016658) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 7453313358275015016484) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 123155771654172) (lf 14698127515) (lf 14698127515)) (node (lf 138551351476380) (lf 1062972116733624328) (lf 138551351476380) (lf 138551351476380)) (node (lf 13282196226605860044900) (lf 7305676339897124077576) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 1062940778773020710) (lf 3473695) (lf 3473695))) (node (node (lf 1008911880453062800) (lf 13422461000) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698537163) (lf 90166329475108) (lf 14698537163) (lf 14698537163)) (node (lf 17248952557) (lf 747674509863337996) (lf 17248952557) (lf 17248952557)) (node (lf 3227987) (lf 909828285167910968) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 9003074058645175894072) (lf 1204359)) (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 891817740720455718) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 828739303156154380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 1835075) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 1008916279908171830) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106603593) (lf 945864779774967878) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980598971) (lf 9002902902068126203924) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 16107044888) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1135026961187029076) (lf 35737953558553) (lf 35737953558553)) (node (lf 843811) (lf 1062972122370768988) (lf 843811) (lf 843811)) (node (lf 17248952545) (lf 945846087204864036) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813397) (lf 12482723884) (lf 10805813397) (lf 10805813397)) (node (lf 614467) (lf 105012756414476) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 8707773004689676255240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 909820590197129258) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122437) (lf 3260781) (lf 1062960569982320714) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 123157785034796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 1098983323579875366) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664461493) (lf 76972793921548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537246859) (lf 8043483056850111528976) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 8043708263219759530048) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626206978123) (lf 111057050468426) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 9003074038853966594068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966516703364) (lf 927847081589604376) (lf 98966516703364) (lf 98966516703364)) (node (lf 136352328261812) (lf 9150666044325327929434) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1062939679261524004) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 105565196386356) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 1004403881905946644) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980517101) (lf 6051198665889813790732) (lf 16980517101) (lf 16980517101)) (node (lf 3408193) (lf 9003074050948594499626) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 1099008059235991632) (lf 10134560903)) (node (lf 61026049810471) (lf 136347495596076) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 1004413779524010034) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 6789140490831622602772) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1008916277358034960) (lf 13892706439) (lf 13892706439)) (node (lf 12416622741) (lf 8043744296414825070664) (lf 12416622741) (lf 12416622741)) (node (lf 68725718556701) (lf 122610311200848) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 8707628904894762926116) (lf 974959) (lf 974959))) (node (node (lf 84628054144109948558278664) (lf 95667980976156) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550840477) (lf 909801897895477256) (lf 12550840477) (lf 12550840477)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 8117396146029278461990) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 131953878499386) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852041) (lf 1098983322371915796) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 7453223273088327909388) (lf 16040911023) (lf 16040911023)) (node (lf 3293515) (lf 97863514914866) (lf 3293515) (lf 3293515)))) (node (node (node (lf 110510650499207) (lf 10940022812) (lf 110510650499207) (lf 110510650499207)) (node (lf 16107700398) (lf 1008906384169156660) (lf 16107700398) (lf 16107700398)) (node (lf 51133264076821) (lf 101160438980664) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445145505848) (lf 8117333085738890510356) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 720655664502898824) (lf 10469212184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 9150548944137946316878) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1098993765584724050) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8117396144929766834212) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 8043681221830785957916) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1004384090159480844) (lf 516143) (lf 516143)) (node (lf 13282196226605860028488) (lf 765686710423339016) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3227941) (lf 8707664936990316838954) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 136352864600136) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 90166329540644) (lf 14698504331) (lf 14698504331)) (node (lf 7852679251) (lf 6789167508031340363788) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 8707773031077955321912) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3293529) (lf 1062950674377605176) (lf 286725)) (node (lf 1351717) (lf 14362001492) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 1062954526426628132) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16443662547) (lf 765688909446594572) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960357789828) (lf 12080930868) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 1008919578308886580) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 122607895248952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 9002812830075578630164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 11677319192) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418967) (lf 9298140911126400680014) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 6980100184) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 891802891542118436) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 963856087936303132) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 1004396184787566604) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 8707664918298619166728) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 828755795830571050) (lf 3211559) (lf 3211559)))) (node (node (node (lf 729663413244969092) (lf 3309923) (lf 990900775847395398) (lf 729663413244969092)) (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 945860936248999974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389300) (lf 891789697939456012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7453250302387237781643) (lf 113260637093966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 1117015865104990262) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 1004423676470984774) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 1098959680724140052) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 109955994976280) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 1135043453861691476) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892581) (lf 134148204068959) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1098968476817162276) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 1835052) (lf 14832345229) (lf 14832345229)) (node (lf 15302459524) (lf 76972794044428) (lf 15302459524) (lf 15302459524)) (node (lf 13429788193594314408036) (lf 1062924286098538504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 1062942977796210730) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1220741) (lf 3457393) (lf 115455700910160) (lf 1220741)) (node (lf 1053944579064422562) (lf 927851479636181036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271052884099088) (lf 93464864358442) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135041812513980596) (lf 990868890010189836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 702640716170477700) (lf 9664364560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 1008923977160769600) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 122609103339594) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050869) (lf 747687703466000420) (lf 17249050869) (lf 17249050869))) (node (node (lf 12282159251) (lf 123159127375896) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 122610311200831) (lf 12550824107) (lf 12550824107)) (node (lf 7315693605) (lf 9002641686692668473352) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 765703202024013862) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 136351522422836) (lf 1269911) (lf 1269911)) (node (lf 963883583378350214) (lf 122605479264276) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584211047) (lf 666609716033650700) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 828760194950823986) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 1062964968028962898) (lf 11208417415)) (node (lf 11745452175) (lf 131956428636204) (lf 11745452175) (lf 11745452175)) (node (lf 119861130453138) (lf 97862910935090) (lf 119861130453138) (lf 119861130453138)) (node (lf 2039929) (lf 738671708655091732) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 1080943082922999824) (lf 18143082815497) (lf 18143082815497)) (node (lf 12148056213) (lf 9298140907827865796680) (lf 12148056213) (lf 12148056213)) (node (lf 15101305051) (lf 129757338239056) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 801730898994544676) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 16980123805) (lf 74773166751752) (lf 16980123805) (lf 16980123805)) (node (lf 16577781959) (lf 738665112659066888) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 945847186716491814) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 117660629778496) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1004396186398179364) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 738667311682322444) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211601) (lf 9003074055346641010738) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 990893079266000952) (lf 155659)) (node (lf 10773348927598900822020) (lf 16643981396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906611403) (lf 1099000915631702052) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 7453286323483111211020) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 12885450816) (lf 2885787659) (lf 2885787659)) (node (lf 63225878454323) (lf 1008926175378751540) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 1062972119954849848) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 7748461254658811691028) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 12885426200) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 981902372551442516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668512) (lf 129757338239064) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969217) (lf 9002902910864219226148) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 1008923974744850460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441222253865320480) (lf 891789698409218060) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906726091) (lf 828737105206640648) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 9002839863767970807850) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 1062958370959196230) (lf 2483101701)) (node (lf 1035927981061849222) (lf 864790088797028396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 990896932522786854) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187076642734132) (lf 909804095912099852) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9887580933094851559428) (lf 15033720916) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 123157785247802) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426767385) (lf 1062972120894373958) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558125) (lf 990873288056700948) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99516339626131) (lf 123156979630104) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 1080987070233444438) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 5460866824533992112136) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 9002956954059747770404) (lf 3252619) (lf 3252619))) (node (node (lf 778273) (lf 98967723868206) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 1098955282677751820) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590572) (lf 9002956938666584981512) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506487) (lf 93465468403754) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 129749620555856) (lf 1543577607)) (node (lf 24741897609229) (lf 1080973869248479276) (lf 24741897609229) (lf 24741897609229)) (node (lf 63227623530515) (lf 1004423674591936554) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147447) (lf 8707854071681992327180) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 123154966347792) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025331) (lf 1135030264285593664) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1099000918181838922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 6789167521225479897124) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429905047) (lf 123159664312344) (lf 14429905047) (lf 14429905047)) (node (lf 16845856939) (lf 1004392885984198664) (lf 16845856939) (lf 16845856939)) (node (lf 15906676901) (lf 7748299118475156291592) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 801731998506172454) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 15033876534) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 122605479329812) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 8707529812508821061644) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 9002902918560800620594) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1098999263142838360) (lf 1122313)) (node (lf 131403384971407) (lf 1135043453861691436) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 1062947375842844722) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621122649) (lf 9002749779680795328532) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 79724190736521) (lf 8855401004873196158992) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 963883575726997582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 115455096979538) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 8707664933691781955620) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 138548935098396) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671697354908) (lf 74773770788872) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 66528037642343) (lf 747672310303211528) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 1062940778772955174) (lf 3522845) (lf 3522845))) (node (node (lf 12953329809) (lf 136352327729216) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 1004411579561197604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242064) (lf 6789149493632830849036) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342673) (lf 8117459206319666413624) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 990893080071340088) (lf 1204357)) (node (lf 125355399856260) (lf 131955757547606) (lf 125355399856260) (lf 125355399856260)) (node (lf 1941645) (lf 1004400584578973734) (lf 1941645) (lf 1941645)) (node (lf 2007157) (lf 7305739392490930634764) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 1008911881861595190) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553951382) (lf 1004413780866187334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 8707691946493453205524) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 14362001432) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 123159932780628) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 120953259155548) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 909817291662245924) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361549) (lf 1135030261869674524) (lf 10537361549) (lf 10537361549)) (node (lf 12953526433) (lf 76972189941772) (lf 12953526433) (lf 12953526433)) (node (lf 16846250187) (lf 8707754990291166740488) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 891806191687614506) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 111057654382666) (lf 9463472261)) (node (lf 58827831877675) (lf 864791188308672556) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092016033906830) (lf 1062954526560845862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 945832893065330700) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887652997286160605188) (lf 810727101253746704) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339638579221) (lf 1135030263882940474) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691900403601495359512) (lf 122609103142986) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020102025499227553884) (lf 8707854076080038838292) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 98966516703378) (lf 123157516566552) (lf 98966516703378) (lf 98966516703378)) (node (lf 1116998273120780468) (lf 1080987070501879898) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925283) (lf 6567671468958578475016) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1098968476817227812) (lf 3318163) (lf 3318163))) (node (node (lf 778263) (lf 15033810990) (lf 778263) (lf 778263)) (node (lf 118211393167559) (lf 1004393986301149204) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484331) (lf 9003001974662858768392) (lf 16980484331) (lf 16980484331)) (node (lf 3391803) (lf 9003001993354556440618) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 1098999263142838352) (lf 4764917767)) (node (lf 1351139264859291684) (lf 117653516222508) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 102157552558725185994768402) (lf 1098971775352168490) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 8043645186436697161744) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 8855365006862502707272) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725718605909) (lf 6376063056) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 765702102512386084) (lf 1056863) (lf 1056863))) (node (node (lf 48932092846101) (lf 136354475212824) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953542837) (lf 1004403881100640264) (lf 12953542837) (lf 12953542837)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 828753596270444582) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 105565599039546) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 122605479460884) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943823) (lf 6567779557548658819084) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 1062947375842721842) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 1062970465587101788) (lf 9740205143286557491204)) (node (lf 16174669969) (lf 1008916279371300910) (lf 16174669969) (lf 16174669969)) (node (lf 51132995624981) (lf 891817741928415288) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 6789167512429386874900) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731940489) (lf 9298140877041540218896) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 1117005965339295822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 122609640210514) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 828752496758816804) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 1008901984511967260) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1098953083654496264) (lf 532543) (lf 532543)) (node (lf 13282160193960349040712) (lf 7453250292487068925960) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490079) (lf 1062940778773151782) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 117661166649416) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 122606553006116) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541484) (lf 747674510937079820) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277139) (lf 909828285704781880) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 108857557385286) (lf 1335431)) (node (lf 56628540137479) (lf 136354072559706) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523139655) (lf 1004411579695415334) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 828739304229896204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 1008919578443104310) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882133) (lf 1004418178912763974) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 9002920916466635718676) (lf 16846315739) (lf 16846315739))) (node (node (lf 46732801122323) (lf 16643981336) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524816023607) (lf 131956428636244) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1098999263142862940) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 90165859713060) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813389) (lf 12885426220) (lf 10805813389) (lf 10805813389)) (node (lf 680003) (lf 76972190007308) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 945830694042075144) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 945849385739747370) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 1062960569982451786) (lf 10000375941)) (node (lf 102816082649227) (lf 900825483422728236) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843385361) (lf 1099000915765919782) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461982863588) (lf 1062926485121794060) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720901) (lf 1008892088101863440) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412501) (lf 1008919579114192960) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 122609103208522) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599029) (lf 6272640672762163413028) (lf 16980599029) (lf 16980599029))) (node (node (lf 1237015) (lf 123158187737112) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9298239996915272777818) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 630578719991365640) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 1098968476817358884) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 109963242962996) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 891794096455729172) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 6272559594774731063308) (lf 16980484325) (lf 16980484325)) (node (lf 3440961) (lf 7305739413381651562546) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 990907372917162066) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 123159664312364) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 97862910869554) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 7305649324896429572116) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 8043708236831480463376) (lf 13892968591) (lf 13892968591)) (node (lf 16443187381) (lf 1008923977697640520) (lf 16443187381) (lf 16443187381)) (node (lf 1567320846287716436) (lf 6979977279) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 974943) (lf 9002776810074652622884) (lf 974943) (lf 974943))) (node (node (lf 84628054252200188107210772) (lf 98966515908636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980074677) (lf 1004413776705437704) (lf 16980074677) (lf 16980074677)) (node (lf 7986798631) (lf 7305649318299359805448) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 828753597881057318) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 136351925076026) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874249) (lf 1098959680724262932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040714415) (lf 738667310071709708) (lf 16040714415) (lf 16040714415)) (node (lf 3342667) (lf 1062947375842787378) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110510650499205) (lf 123156242333724) (lf 110510650499205) (lf 110510650499205)) (node (lf 16107552912) (lf 8855256909476329340980) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610133) (lf 101161445752888) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554745) (lf 8707628896098669903892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 85764859985944) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9298122896727891165262) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1099000918718709842) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 828752498369429540) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 1008916278163341340) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 738667311078342668) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 8707628889501600137224) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 9002812842170206535722) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 138551887888456) (lf 1351843) (lf 1351843)) (node (lf 15772246155) (lf 122606553071652) (lf 15772246155) (lf 15772246155)) (node (lf 7852679219) (lf 7305676342096147333132) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 945857082321141816) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p33968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6434b853aa1af080411650878402421a86ac16b0985426e28380df2135434e0209092a17f1a540b68342935b0e04352883b8b9e1c023c2c61302320ab239fc6030a76195c32247338a86083a397c56100b20ed2393c0750d1b1dec30cc8650e7d03be07790108b5303dc040420d821a1a32077c54d202618642a6901301de36342d48f5b00a215742aa8efb03ee4394296852904a243547c3820d04921de412d87270f0a088230cc0ef1b1a16a47ad80510aba155477d81f70aa21a2487290db1fee405429e852d0a5642043bc87270f0a207c11190e105e217fc3998fc3055a0ac41af89ab0c3226b22d4c0ef1b1a155477d90e50a7a153480990bf21021df4397883b0e9a436c7fb8551202a434c7c380930b521ac480784151c3a02c407490008b53161486b85a8a1a703bc6c690e50a9a404c86d8ff70a5a14a413282490742434a85fc52d0a52094486a90bf1f0d1a3601f81a102651a2634686e70d11439601790e4a1c71c4c36950db8aa2405429e85550a9a3bec8098409081a403c70e90010d6209542f490810b5a402e873877c8f1b1c4c34d86d28a471ac42d74521805603a405840ef8aa24054296852b0a4e3214077801b0042023487185190a3e148c2fe85ff20163f0c2aa854d1df6404c86a85211fee029404d8f871c3a00cc86d87790e4e1e143c6823d21e20cfc7ad82b105e2088c02c8fed07c60f2c247848d06211486077854d2026155477d90d50aa2405487185fd2016148428f808d004214f4295846b200212e42f483f1212e16aa871d0e30a9a404a871d0e501de14f40fb90d521c60e742c290d307c640047f685e90ab616ac87bc525106e218c40f50d38b0a434a871c0ef21aa3fdc04d8e1d0066438c7ad90f10f1a1c9c3bc90daa1e303bc7fb80a51f0e161c86a81f7011a006c29685270476096c11650e381de026c70e8033014a3e1c2c390d503ee006c29e85270aba42043bc8727103e14941cd8fed07c60fe41e450e1873a161429240ef8aa24054870852d007a009c07787338bfa17fc80581191f8503be2aa8efb01de3a4401a8551202a438487181f70a7a083c3bf873310a21df4397883b0a9a404c87890f38d62120431640efa1c214b42a890150aaa3bec871803d004e03fc2a6901303ee14f4294810d1f8617fc07787790e4e1e7414a833f21ee3e1c12690f304ca3d6a879c551202a43842aa8efb21c614b401e8027021a3f0c0fb85ff0a7a153480980ef0ef21c9c087900b21e611d4807881f073e1574292858508123fda87bc5551df607dc2a8901521c214b4871803d004e04347e185ff01fe14f42a6901301de1de4393879d05260bc4087900b103e0e7c29385870a4a15741178f5a81df321464390f501de387287ac1f70066095410850f38efa1dfc39787331076214431686b121e3403c20a84091c3a40047fb90ef84aa43b62f490eb8b0a16aa871c52d058e0af47488fc30072043401340f58b0e094c2d540ef81ea068408480ef018d43862aa90e31df600cc8708e1ca1d3031c0c9819b03b1439e42b883aa1c7438c02f820d1eb5438602e805b0026321464390e081eb067c07a80c6a1c303dc063819f032e0762106c1f90aa2405429e852d0a5215542a68efb202608341078251057a43847c350e3a1c643962aa8efaa1c7007402580611fda153480987790e4e207c3c6878500be3d6c0fc855b0736154480a853d0a5a14ac11182f121c63e1c2c382510a4a17fc7e182b1067e08f404780931c3a10347fb50e380c23fb42ad805f1eb61de43938785009607e4110825b0a5a14a412450e184960d1c7e150df8f02420286ec73310a218b286dc53d21014366332814f061d435e2f49000a1a7153480985551df64354808853d0a4e02341ce90010bd2434c2d5909707dd435612882551f0e026470e50d38036107420f83c91fd9434600d80150109433e2a482c704214336332814f092d432e3bf875d90861d723eac7d510c61d22864c187016d217e3b3881d10bd431e3d5887510b104f634d84ce826f04f400b81368117026406340898116004c04445b18a02143a2d6c5b10a2616b2862c1090265430e2c285aea173145c2bb4007800e001485c50c1813242fe1328248a17b04cc010810901f2031a084c10b0212076285dc79d10c62132857d0af0f09426e2ef8432a107081416c908280130024001909aa17317fc149478b8a0e10ca39dc73b0f1542de3c487d190361f4285ac6e30be221cc859c875108942c643187d48f931c9c3e450af90c620aa856c5870b0a3b4a855c8630f1942a616e90a4a14f1f2c3eb50a587220cf284ec1ff21391fde39987f6a147002400090a18ab60eca416c5790e571cac416509f83fe00a484ec2e70425085e0ff82168f471ccc3d147cb8e561f2a10bc555042d426e2c283eea13307fc1708212a12f1f5443188368f0f21943c3509583fe084a3eec10d02751cde39b87dc8f1f1e1c432878ea12707fc10b509190c61e12847c1ff043542362ae8578a117043c09d475590921d520a6c149029a009a844c14b028e009a843c06b045d06e60dc81b30d260d1435b90858f6a21d4433438f86ee0e3a324c2cd021a0ab2321c6490a56190a841c10d0c120ab2840c1f7041941fe59c849f165141f683e907f005600bc6de507fa0fa35240198d2ea0fb00b401880351a61) (ReplayFast.packedGroup 6 0x16c02e81d8a21f1cd43ba510d8376209a3acc0ed0bde1d64425510b8ba610d2884c037018e006c04051019052149287fc5d30bed43ce1db8498a1d300ec84a50d58232184c15750cf8026007409d50c98402451285ec03f2179430601f90e8a1430e0c890507fa2ae41fa43cc3d9224d21de100913890eb1c1c886487380624322435c54521e5148e2a2852290d3140c8ae483b89f6456a34cc69910752196100914c90c7454c89e485d8a02443a42bc37721fd214612a910890931624880481d84a6442a40dc4fb21a920361cd90a08f8f00d4867473383ee1cca1f9c203218108260fb820884c30df4130423b83f608ea1dac39d07e50ebe1cd83ae86f70e6c1da42f786f60bda111c1f9044508860fc822084c70df413143ef873a0fba12fc37d04bd083e0fb820e841707dc105421183ee084214bc1fd052d0a560fe8294852307f4148438d86ee0e321c5c37707150e261bb838888b30e7c22c43b187360ec21d9c39b076511561cf845488bb0e7c22e4457873e115a261c4fb0985109627f84248f8b1f1c3e247b18f8e1ec23d4c7c70f511da63e387688eb31f1c3ac41bb903a06ea3b6c81d0ed91f8e40e87e28f7320744064757903a1d5a3b3c81d0ecd00463dc80108f071ee43c147518f721d423a3c7b90e8d1e9e3dc87a68e6b206c39a48179036205a403c81b100d1fb640d87ec8e9f206c3a747f990361fe2423c849108d1e6642487988f2721243c947fd90ba1ff2421c86b10d1202e435880a8f6f21ac3db479190d61e42412c87510491ce643a87388fc321d43f047b590ea1ed23d5c8750f5520a64218850902b210c40a480590862012409c85710251fa642b87e88fb3215c3ec474d90ae1d323f3c8650fcd1ece43287b2903f218c40f472590c61c923f8c8630fe11b8e43b86e2904f21e4371482590e61b8a292c8250a49208e411852490432084292481f903e14923bbc8290a491dd6413852483771ddc0dd47718eea06ea39cc7710375004639c80108e6b1cd400847318e620042396c72d00211ca639480108e4b1c94008434186f20d021a1c37906850d161bc8344898b13ec26244c189f61302243c4fd090d122627e8488891713f4245442789fe109a1f6c39d07d90fc61ce83f087d70e741f5445b873e116a8b5c20322d504f6281813c8a1f1404287512f840244ba8a1c203228543c62b590f0842707fc10951138b12444a87dc61321f543d62a390f4a17f0de485f472f87361cba84cc045213109c61c28270842b07fc10a44378a0e10da122c203048909261018248848f080c12344cb8a06132a324c2050c9110c62838430885f141c21744358a0e10d2186c38306190c461c1831086270e0c189435587020d52117c201045d08ae100822a8497080c12542a9840a0aa2156c205055908a610082288937141424d44998a0a126224bc505092d0c2e1c1830a861f0e0c18742b1840a0ac2155c20505550abe10282ae849b080c12644938a0a124a24ac5050929134e28184d2899f140c26744cd8a061332268c50309a1142e280850a8a131404284450d8a0214328b8c54f21a5447e101911e85db154c176421983fe0862866c50521991e161028784a1b30e0c86c510782060a4c883812ca2df069409b476590ba1d928b6c5e91ded08b62b5822c8ee71dcc0dd47ff903a1ffa3d6c85d0f5942ee85d8292a2d7099c04e8248a2d31d7c429516780d615ac1e640db81b6035c0135165a2aa17da8b1c9e112220c744e6516183fe00ec89785272125457e0f08169031545760be80cf03b11dbe3e3876ea2b705b434a844b0981456601e83a6a2af12b424f894ea2ab17442e7853a90b7217442d5153a2a6243c18f890aa2a70ca419089caa2a3017c8a7c0390101453613282469b6f15546db514b8dce1bbc36951478c26451a89ed13d123d45262828661077a12628a3c11908d14516389883b225614ea8a1c59b0a75450601f808aa27f017c040513d93de0c744e9507fa0fe112c598513b821e11aa89cd12b225d44de01c8135226b0074040513388e62ffa898cc0317f211bc5ff512f80be08ba896c5030a0a1192895c5690aca1c02149c1fd05252996530844b14c936b608784689b5736ac6d684731b6136ae23e84771b5520ee389883aa253153c84951278ab6014c2bc912580ee448e419874590361d12890c3110296021a88fc59b014a092a11ed117047944762ee85d90a7508f60fd808f0479143e38e850e932b23e40558994a23712bc56f44a5894e12945755119a23205640aa8dc0a23338740a98dcaa22f42ac3a451158dde1b94345511383f6024c11e421b83fe086a10cc555009208623afc81b0ebd084e02082128437010410d47618f721d826dbc049212536be6db848108ee36ba6dbcdad08f236da888c52f0a621aa2843c56b210d10ce28080d50865443e390850c8193172c1be80c904c144362e585a50bdd43fe384838c85db07fc17690fea217023c29051098a8e161c0fd808f21ea08ec8558778a20f1e743ad5105a1b61c4438051038a0e14141e650fd8e4243f2880c09304751e76431879ca1ff011410c50fd8a0207cc28750fb823211b217ac37b05e943e603280df079908b6100806b04da08b2878c2f9210d4396282814d004e05bc0ec479590ea1e52870c1c303aa03f23b5c86b0ed542ce85987e0a1b7)) (q (ReplayFast.packedGroup 6 0x30cc5f15285834e36dc5f18035250328b41598c330421069e6db8be307020dfc9328c1104a2093c61b8b830da2069c1b84aab9b6e2f8c01a8a2d05664a0461e8549041e4a0461e92891b6e2f8c2a4928f006a28b415987810efe1d7c4148aaaa5034a3c6db8be3006a28b4159928116a24a4c3c0875f0256054c94252939b6e2f8c01a92931867150c61952939b6e2f8c51682b3041d4a1616f8c18a503154426a811d0dfe075437681c3039645641f1850d183a309421a8af3083e30842068b830352061c4c44aab825a18b4355929294eb19c423f862a948b1dfc4148626936329146198a2d07021bb437d838506fe499460889b1176a0b741758c19187a1a143398aab046629d24d8cdb717c64994608824f17060e141bf9285251e36dc5f1803524ca30446198543145a0acc1c2837f041e1de43ce928105be0b2c61e8c1525120a5411989b0a5032d441bf9281183149966db8be3250649fc932529383060e041bf8370a523181c31f52898bfe4a2460a528f820a040c6138c15251b0e041c1928b8232184c158528987020e0c2fc85fd0562046461352798b0e49e4608420984124a1e93b80b08aa7154c849528581ee09ea941c381070a49ca940c153121d29161bf899e9477291418e8a3aa4ff0e041c291baa4fb1824155421b8a9e086a93dc08f016949e61c083850afe161412680a5184149de3a6877ca4eb0e041bf836ca4e7026412252718256432c399526f8cce0cda1bdc3d90ab6014c1bd526d8aa24562935c035025649a6865820ea4cf18040838458a4b300e4538c10f027122de07488b6945b29c460a925914594976108925b8c5629ee414877e94e308645f1838306fe496c516c383070a4974538838114f608645f18a2d0466304412382450b220264932cc3704aa2e0a92ec38306fe0cd492e52638bfe18aa930c6cd06d9497692e837f1832497e484831d1379497692c8c1507060dfc92e8be324b70ad492d525da4b230541c1837f24ba30f415c925aa4bb496460a838306fe0bb45da82b724b70cd460c508f8076154c847525987020e0c15582a9240614ac3048017176a423c61e82c717c5495e1c1838524ab017c1145233894e48ca929c3790d262092928c70f229b079c8a6461188c6126a306c6110c19493e34986b6a49b3a3480482c71ded0a8e151811b0c0e0bba925c71d22a549263738498a48f07c42875245838e134a8e4c0cd2391490e03b92418d1a083a91fc17f0d4e133a91ec7190d0d48ee06780d1004d477638a91dca47305a43498342a46f07cc42e523583e216c2919c1430c9a1222918c7830eed48be844802705360c3a916c3210282193c17b501da03a406c33a907aa03b19c433b901ca237129c2568b10894b12944ab89430946253a252c4a522362cc2915c5a50d7548a60a7849a822f193433d4113822e044c0ec5227807204d2559c6930d222aca912c1e50e120c8c1c65223870205cc0ec51e58492175c8f248f9968223e421e8b0aa443177c06f8434a30b05c406c9184a3ff05148ff521f8466467a90ec19d0211486e0238138a4330d143c9c7b70f7909663c98258a42f164412444c38d2a130a90ac6090c89474e41291d2a42700dc0635207a40e05e415452118a961902907c0510445481e3c2920705554836295821aa417166412552098d221ada903c611099d48160a3830a8f531ea44385203821a0aa2900c14f093106e611981b8a3ff194c17a51fd87fa05f426851f987ea47e28fdc17903b147e637286e923ef13440e4878aa31f1dbc0c6481b8d22206c8c786b6a3eb1dbc35a51f3807e031a8f8c1c909a120863958820a3df07b48de51ed821204e28f5c0392242009a8f4d1210101479e3b287bf071947962cd878aa31b1a6c8c651e38b7a17da8f0d08707c9477e29485350c891d4e2a98214884b1724065875308494776277850ca3b707b427891bca3b30e3c0c691d78eda1f0a279c71509e505be0b78171004d47560ec830304e1474e42285eea3a3154432251cf816a16bc8e6c7511081472e32e8700a3931734212460d8c1a1c028e3c5cd04c14716022908ea38715e48e0c72b0ef51d4e3a980eca37f1bdc13840c9846203228dec71d0a1946ee2c88246a37315441d351b78e1246d61c791b38d6e46c642187bc8e971cac3a551af82ea46328d6c72b107146ae1f38424a3471c3c8d151a98e2a13bc8a951a7871a1d9c0b151a5a1120c428a6c38f229a03b28d1d17b22b617ba3b7c76f10e146860548255049e106c88f8fa69c030954700519f82da1a541a24e039c0609547d844c382da130a8cec05f21ad466e384838ea333153c10a519782ea13428cac56b0795464e0e480fca32305ac26d86910985463e3dc886ea31b0fd4268518b8a8e462612a90f5230f402c2d7518587f2029a8c1c3f5213521d634988750b9608cc0d9c8450f2a1ed40d9826083731a4c35b81b910ce1e54130518182fe1a9c268517f876e10c28bec1230315203e1db84350dee12623b4c15d0ed2203a8bdc1e122f31c3c1c751778baa17da8a6c7570f8513ce279914c8f271e4c3e051758076423a8b9c8470be145760b4818ca2b71f14425515383e214328a6c1ed0a191d9e3b387c2836706cc1a247e182d61a44260c44b09811d4e3f08752a28b0e441ba513d8d22130289cc0c30351449e0f685b0a243) (ReplayFast.packedGroup 6 0x5545b89363195634a62428b10998f2bdc99b8cf720fe140428285030a0e1b3c27b81a508122f5c6718cc71a1211cc0aa8b7126c632ac242841f15dd349602c856107652bde57b84151a324d9c69486f30dd6140420b8d2526df1b4c3588b2295ef4d9c83f86eb0a021be4684868315ee129c5904af79a524d9c9b78d090df21bac3418af7198e1bcc28085050812102c68c8d250da61ac45994af7a6c632ac83f85050a0e338c20f8af7094e2bba9b7cb7117524d9c0eb81c519c603f4074850111c94db6282850308ce44b400e853122054dae280850311e14d9e694936717ae11fc68453698fb24bd29b3cd29266a33dc2388d08a6cb018488153638a0a141c03083e3078d4b0e12992c2a6c31404591535f8a06141c9aec0a50b36101a9acc609055d4d1e36784f6a68b1aac27b533b8036031a83fd07f268a4cec9a385010896252283fc6eb0df24d643418bd720fe4cd467b535b8a02252283fc5010a0a140c684907f12914d6669485011a1211fc4a451c5a3621aca10dc1c5039a471410d81a8a6af0d1c1b653558a0a140c87d53538a0a140c28383c5078e14bc00d8406a6a30d1c1b5534f821a486a9a6c10d02714d2e0959169a2d218b29a4c2df0da54d1e280850312a1471e06691c6a68b4cdc67b53438e9a1d029a0d17307194cfe28085050a062ca299ec70f07154cee2808505129d45ce8b987c0a673043c23653358a0a140c99a53378c0e44b299ac10f08cd4cce36881a509ed4cc62a782db042944a601d9128a65f0b1c107532d87220cda5c2cb9122ce2e128e2c54f23894cae2a7932985ce47128dac7090d2246d28cac06b23294c9e38b868aa32706f48c953258a8229d2991c33f04951fe63af87f90256129c22c532180b20882960c09125814c7e12a87c6a63b093c6bf531b8a3e116a947c0910b0a4a3a98cc591261d4c5e29a824aa1bf1d3c86f5315a47e101a989c7170d064c4637b85f6a6070954981530f868e092a986c67109614c2e1329216a6131de484053078a864202982c52f21ad4c0e29f92bd2603470484052ff81d202da97ec09101614bee0ba84d2a5f315740288220a5ef0af474252f5812216141f752f38ab60f6402983b2a5e30be411752ef8aba483a976c55b07b215e2975c3df0bd215da914c6652451485616c9214a5d31e1c3bd526187020dfc16f9260a5cf15242ff820f05261e743bc52e585be190a39cc7390f7547660f091d8a4d349a409652e3820e180422d52e18a96191a430c15500ed1e9e3e288608eef0a543d38776a5bf1c3496ec67b10c21f141c652db8e1a0e3296cc18306d54b5e01f92d5821e04d2968c6cf25a14b4e29a863ea5a30bac32152cf8976116a966c3810706182416b82aaa597424411052c9a2d204b2963c5870b554b1612a9080a587161c29152c189760fc295fc3df0ab6014c2bb8075087a0eca958d00b0b55069e0d384170dfe1bb42fb92b0a57b156c2f483d30aed4aee03a92b9a24615da94ac6770af1429e0ab812aa14715548694009883e002485390a2834f069c92b90e125294ade2ad8576a56b429c1f752b38e9e49ea958c38506fe09f2957c60708d14ab61758138a557181c29d52a98586083a51bc321065228da2bac72b0ae9217e42f815ea4bf497c4dc52a780a601da952c673138d4a8e01a815324854a8629a8640a53f004c00e8138a53b1b34323529b87020dfc9305299811e02c2940c72b0aed49e61c08385049b166c052824ca4e31ffc4135265805e0af439951c3904215e261ed1c10aed30de2c3881e985f0e0c1bf8862984f16241f74c258ef2083a5dac541057e2ed2610c7f70f9d30762a191c30e6530462a482bd041d2f8e3469080976b17fc53a4b838ef21f244064b518ff21e02516c601103d26c601a82c102a649c20d3cdb717c628b40198b83082e30dc2a39279187a069c8588837253616ba0d3cdb717c628b40198b83082e30dc93c81cb034e1bd420684d1184200bc5a88003184a30bc4d88bb507de0fc420f84bb183a309c1f1913b0a564562516c381070a28b461b854d082e102c5c18c2124ca4a642bf8589048e3042932cb8324ca36dc9408be2a53349940488c250ef21e04858874f07de02c420f80e9183a2d4494bc3e322b149966db8be324ca093c6084a2d9b6e2f8c51682b3252e2e0c2068c21187a4a6494dd26504a2304294cc5470422402c8614c3d834e30bc4d88bb5145a1ac461e5297a4f236dc5f181a7185e26c45da8a2d0566095487a877d21ce148c61e5295870a0dfc13d4c3d85d630f2949c5ab10821e0c10541a7984a069c6db8be3145a0acc2098409082a30dc6108b830a8e49e401990f501224a3e3bc87810efa42c43a790e707de02c421e85aaa5130244615c7810e9e02d260cc55b075d30562f485aa936326c460a8c3d08fe30aa60ac9b1251e36dc5f18035145a0acc37a86ed0386072c60a8c19185e4a4c3c0875f0252061c26c8b83081a13442868950a50b01841e54c33812616241f84c19945a26c437686fb185611cc61385510c0e0b7c367868b0c7d305660a8a2c9557024405a49b1a51e36dc5f18035145a0acc5558c2f250a1de43c0877f0f3a1d7c414812d025630cc4d88c3d182b0b7c60c8157185526c64d881e1145a0acc944862d0c561c24194838d18321efc16587ad182a48b41494c339b6e))) (q (q (ReplayFast.packedGroup 6 0x1d3c3c092c4982b0b845e08c490b0e023c9af8d1900662bdc2a18c1511de4e0a60ac58726be34642a1937d182a16bc8e68cdca6fb00cc2a188410f064b128e6c5010a06136c5314c4985c24d7c5e08c49177131562d6900b21e931269af8d1918aa2bdc9bf8409189e473437e86eb0bee31242f4937d0b5a21043c19383a1ea4e061598136a6fb140428184db166d473601985430a06141c8e687810efa1d3c87380b5011a101c2bf935f26f94dfe019854326be140c283818321021e043be874f21ce02d404684070afe4df660a8c48a39b00cc2a192c49a3309541278c549783102c1704a6587220a142de837491db0acc09c48e78a02141c21d8a529157140453345218a0a140c4734453883e3492170c8ed08a6346445582e1239a29942c2809117822bdc29f88ef258a14829bdc53f19d630fc876841f213f20dc85892f48a4323b42298d191156473453282e1266a2bdc29f86fd0dd62fdc2fb90ed0a42427c41b90b125ea107c9b18bee91df140428187810efa1d3c4775345807244d409c4a6597820b845f9909d266a32e457b853f14ca4b8e0d2925b85ba04da532cccf0bfa2bdc37585050df2140c63d86850ce60b0c8408a6524b547364c5845291df439c05a85af03064d12473c8e711e6112c4774521812214fc87691cd0a41427e29f85010a0a2d7c5b28b63012216142f490ed106e42c41f88b1f08962cba5e0c033178236dc5f94bc1806600ac1708af7213e4b8c5a742e199960b845e080330432302a5e0cbc116ea332c1708af70432302c2a19309266602441ce81f70e4a03fc90d4bc19996339c99a8cfb26c632bc5b88d0e85c302441ce933519f62bdc1598bc105c20b346058c7103ee00cc66381070ef21e04392874f00964ccc5ba80390102038c05853338a0a141c0298051187732bc8b38c3a97830bac64782b3266a33ec57b8d2d0a8217f433982e71816331c3bf88290c5611c46874a45861e218a455cd1911da114c455933519f62bdc99985010a06069484e8d2d0bfa13dc3558db7181604dc2a082b305ba323c5e08673148942760d285010a064d1a5f2c2c3138d22ae22982551156262c5f948ab84aa114c4558bf71317011484e48e9931602ac47448ab8b0a34644768453266a2bdc37e86eb0bee22ac57b85e90a7e140428285030a0e36dc5f781a522ce4d8c27b8be5169e1aac2ae83df0b4e46b42bb48ab8bd216141ce853f0a0a140c283855b083e4bd457d88ab16061cdc3ba845126e336dc5fc5333805600cc6db8b4f18162fcc971d36317de2fdc004c3d3001134662298d1911d93ab61c882dd06e93466280850326652f061598732976f16441254b4d8aba156c30dcbe522ce2fba229c8ed1786186c2294b1b87220a1230dc39d15ee41fc37e86eb0a0a140c2838bc7083e0f4c2098bdb0bee14fc2c285e925ea2b5c4558b0315f61f5c858873707421cac41b877515ea15cc2d385f908a2186c33386ab225a18fc7564453978623b457b8bc11636114c2098bda88a7141c2829167176e4d8c5a6805100564db45e481f901220e7483f853f0b0a114c41592eb178d114e3928453103d2c6e5e09363169a02a457b86fd03ae1bac0e2850308262f1c07e8bdb0bee03a42f488f291db23b458d8d1917a541fe28285070aba156c5db9167178134665f08af70dd6140437c8bcf0d0619c49bd4b1b91da4b8c68c907f266a1bac37c85030d064dc49be84bb08de2c6a9bec50119fe4dee23d8b20a6f32d949b18c9ea6e3140c68a8cf108ea4dc283fd2e311da346499a85010a0641fc68a8cff08de4dca83fcaf70ce233c423a907e9927324c3398671190d324e68a86771925346699a8d18909f1414283855d0ab6308c8b38c96905b20b44274c2d8a0a141c616916719454dde01c937580be021a9b9c4bb162d30fe2828507187e459c659537189762c6a99cc5050a064ce2971c8ed25c54dae5b69363194d4b8e690933519e6341423892e2a6cf1414283855d0ab634266189167194d23b64768d08a23716442e048eda66e02a428085050a0e106c68c911b1a0a33cc66e92e311da4d8c6538485083e2be2476ccdd0152075c2808505038a140c07e8b6d01d223b447852e399ba02a40eb85010a0a07145888485194e4d8c07e936716d9446e2a88047074e0f3c99b80a903ae14040e285072236334c9718af3083e327c9b180fd26ce2d92971ccd3012202a40eb8505038a141c971841f193e459c9b18c2901fa2d94028802b01d201d49b5874109b21d3405752e38a02140c2838b0109ae1b34586511b8a02140c28384bb20fe11bc66c92e301d2446c5b452e399b202a40eb8501038a140c283936b01fa446e9b18ca3083e2c0283fc4bb0a06282268cc0a903ae140428281c5197232fc6618cb708de2c442428c9726c603f49b38b5e91db112c47648e1883e2382684cbc317a64cdc5e484bb0a02140c58b933719ef2f242378bce99c714042818a62998f150c0198210995712ec9714bd78c12043416c82ae96e3121420f8b7097532ea42808b2097531404282911a96e31404282850715f12bde6848cc71a3232ac5b8907f17ae2bdc175813703422ea499b8cf703ae14040e2846f19c603f49b3c0e911c934a62808505162132ae57b933719ee140428293631a1232ac2378d28a0ff2bdc99b8cf720fe140428284771a12) (ReplayFast.packedGroup 6 0x310c395824f10a215dc6578a7504ee239c4604c3f85d2423a2d4d3630b512ea69b1851d041a14bc29385e30bd232bc53ac6cd0b81213e0d091f28a3b30fc42793630a3923b65d4894a909f141428185fd0bfe30a487d8c168a3b14745f781f7183e30fc2a0820d0a6214bc28d884f11da0b845928b85267244c46148c97073e207c2c483f3188523b628e8bef187e150437586f9023a00d416388ed18361a1433989c7041e0bbc3bf935510522ee461448ed983e017c61f851d17de213c3ce82c726fe08a42a08265188630b453a88550f0623b41278251170a105c657484f8a821de442790a7806a4cba64fc3cf074d23b60fb87c7109d14761068527007700ec849420da6ca08346db8bee85c70f3c043420d85c6305c9b28c1f11da0acc28e82e1164a08345c248ed85c6305c4768c1b0dd61be464f8b25214e30fc342867305a6271a853c6eb0df215443459214993f0b8c60b9355185223b460d80350a86083c3c0875f185a304e0828473214d2ee623c862a85c74d9460f805f03a61be414382e3061e08ba5a6c79d03fa207c14a857f26450b8e9b28c1f225e46744278b4d17de0b8c61f82bf05c630fc2a08bb885c70b8c8474bb9983e17fc9bf879d109a29d46164b5b806e03dc0424b4d909e00d415d854304b6307c2d48b8504ca310c127808f04221de4855879d0476147c9bf45a9806e307c02f85a8909f307c1708b2517722e1228dc5570aba156c64f82b30a362d4c9b2884f270d23b69b29366909f15742ad851b16a6327c1598557183e14745a69175211e14ac61f82c5057e306c9788c168a3b0aec1608c1726a6306a28dc55d0ab6146c60b8c9f056608645a682bb270d146e9c493090ab6157437586f90a36306c34581590cee252a28dd3890ab6157437586f911da055428d8c3f0d0619c448f451b8c1215742ad9355185223b4082938902aa00b464f82b30a3614742ab85050a0e4bc48b3910316b6213c025801d0e7a2e1439282af011e0d1c60952f1983e0be4156801d25e1213e2ae855b26aa30a4082938902aa00b464f82b30a3614742ab85050a0e459c8818b5b0096007439e8725055e0d1c6098093081a213a476c55b0aba0b845928b85021a00fc4768c9e982f14142838c16a713156c2ae8c2ca70f0b84592907f1709327e2ad855d193e30b29c2c03d26e94e0e16d8218a6ff0bc417c8c5b02060a4a9beca7b041d327e9be855b0aba327c61f86710df21bac341930912954df637c86eb193e1a0c9848ba8a6cf307c9a9c05f25e1327e9848501193e2a2a095c0350255327e16f8c9ea69f1bf437585f6a667439c2d3532b834604da984c55b0aba4c249958c3ea613156c2ae847108fe4c24614532b8ab6157499b8c2908e611bc1709367082a2e1264fc55b0aba30b464f82e1170a4cac614933308de10549b353338aba156c60d8c2d0cee1be4375868b141d4cae64f9309a66a2c9260bcc5b22ce305a64fc55b0aba30b460d81570df21bac34586770a02255a614c5050a0e30a48b38c9e96b7141428383c522060f3c025807696a714142838b5b22ce2d4a93dc2f918f30e4419a4c1b8a0a141c63c91671835490e01f81a101152e1628285071709479e848873c859b0b349a74b4d8a0a141c5a651cd813209228b8c1a11d5941fe0d0813698771d1c3e94bdb80a2490a5dcc0f722a12df602f80370b512c961708b7d164a105c5ed4b2585c22df4592840d17852c964558bb303ee30ec57b854305c22df45e38bb920fe2f84592839d1046439c2f485a70d6210545e950998aa24262898c5030a0e026c2034bb98b0a161c5e1935f177142661e7909580860e9a61dcc3b0b3e0b845be8af70dfa1bac2808503082a2f4c2068bc3097617dc5e38c498bd22cda020c04117792c9628285030bfa17fc5e490fb177522ae4558415164930de2b9858510412e1e415857295af107c56b4b2591560b845be909916492cd65c3935f17292c965c68413175a2bdc37586f905da1a1459285e917312c961768bb115ee19cc20986fd0dd617dc99a8b9b0a0a140c59e8b3508962c925fbc1fb0a7e30da455c98b11552f0619191e702bd2d1666584bb19f522ae5e988ab17b62f045f086b10de61bac36982e116fa01045a28bbd85b642525a2cbe115ee1bac28086f9177a1a143398b4497830b845be85538082154a455c2e1265645c45be42e185c2102c4554b278042005409a48ab91562c9c5e745218bd203a42904b2791562f041708af70de61bac37c8bf717c21a0c338840917a61b4c358847b164d2fde170840911562fdc61dd33717912fde4558bd308de2f044558af70dfa1bac28085f7182a2f1a455cbc111560b8457b86fd0dd614044c58409266a44c42fb8bf7182b17a458f46258d6218925e0cbdb1156262c60548ab85c22bdc5e08c4911562f6c61d8c15266a33ea61dc5050a0e15742ad8c3a982b30549af8d19006647345ba9333260e1e043a2807501d2339a8e6c5030a0e150c9af8d19239a1f2460a80330a0242043c0877b0e9e1cac94c857726c6339c657843d075e2c042258af2a39b4d7c68c80330a864c2260ac3cf26a632bc1e98ce691573054170935f1782346457b86fd0dd62f1c2f485f71155305662482e126be2f0468c803315ee150c60a81832399305662482e126be2f0468c803315ee150c60a91cda4f6)) (q (ReplayFast.packedGroup 6 0x25c63689236816728c40598970946304840918a30a7d70cc4342527ba4f63c9c73182bf1dcd30ee029837b187601d29f4ce3d0ce639029f3c06108614f960de84cea7c7052423553e182820bd2394c6190e514f7e26884cb02f211a29eec76724294906326848a80e7490403953db8ab630729c6c053271a4ada9ecc10902a14f5e21c8abea7ab0d440ec53d3822a07629e8c43914a54f3e0bf817708d54f36017937b07b2014c39353cb829e0c42965d2cb0ef14f2601780331a894f1e6d3905907b2408a990c56126414ea60df8498a72b4e545344fdd9d620aec7ee518f822a4ea20d6c03321be4a620c8c16b231e48220c7c18f035606420b2c035210105860b281ad02c14f160d8818aa7874ec403585df25ed4f061a38370a77f1c348d353bd80ce08ba9ddc48302a1469e0f291a690b3025c42c53b9a1aa0c4a9dbc2db21d14ed627586d2a7574eac5a053b382fe0d529d8c06b21ad4e4e0339392a75f35941ef8f32a75b157497c90afa15e15da9d5c955095a2c7a1b9c17f02ea0dca9d4c349055d4e9e3b287ad10b60bd40af82bf0cf54e9639e8074a74709249d0c0150036021a9cfc05f00ba0c4a99dc01326754e7679382b91dcd4e6e191899ea7330c9c4cc5397868e44ca9cac4a714bd21660cb80c68fa300fc42c478f8f1e08823c4c7890fa21cba9c9c2fd045d28fe5288329147d249618f8924a7230d34125538f933626ac1908904a71b448c03a49738ce641d242cc1a1026602de01080c6816704944b94003816e000c05947ab8f5621629c5c1110559479e8f38074a71301841e45387801e02d29bfc1031891216642c867aa67f006c12452938a8e4a4a981c65d267d43be2a390eea5ff00cc98146258a8a1892975c53f25d54b9e15e92e6a54700ac97f522b85824a8a8abc707245521de92b88768593455c164521381ee484a962c03325892e1601a8b8494eb152c53a4c9788ee325a477c2bf11dd4c7e0fb931ea57b14fc95e50ed8a7e43b23f0c4d90fc10b9e12982e6a6f700bc98346118cba18429b9c1e123354636275918ca35f13b48d7485d83de2172424c1fb10911f1e0fb87c6a6cf0474455510b81aa442a9b2c36d26a70dd40b9835485cf023c2c3823a808b01140d282e702754cfe29c814d004e0efc24c5339807215441f183a6a403199490042f58c9e0bd2997c175099d4c8e0f6850aa63701a41e35309838e06fc0d445938b26101a97bc56307914bc603281d8a59f07a406881d8a53b040c614527ba4f60aec1638fd8a4f74bdc75352698c1a0aba90ac1e502bd2cc640987f48593255c2508b3085130a2416451fb8bae14ea8f9c4e707ea47e428681bd03821344378878a884f032c21e85c9084d45d6304863ea267026412551038dd21bc436950fb8e221a0a85dc50323f5423e0f0915c9a530c7c18e8956989317fc1494b71858e0afc5f449b1841a07140e689b116e22e84170811d0c3631240d482e11a0a061c280898898931bf437585070812104c65f8d0f0bee34a466c4b7193624cdc10686fd0dd6141c6248b71173633cc17084090826186c65c8cfb0bee334c694c41f0bd22bd25b8cc49041a26c4694811d05c22e942048b9516e22e62694c20d090a1414592861b140d31261068c4908de12146944c4989aa26c499b8501038a07345cd82e1030e047430d81a9131126c699b908f041a105420686fd0dd6141428384170bee26c466e8cf319863474589c5e9083e121457d49b18dfa1bac2fb85010a0e31245a28b13197226c46694b138a0a121423784bb162617a465b4c49a1761bf437585f70a02140c67d8c4919a542ee2828503090a427e2378b0ea11f10542069337041a140c2838cbf1a0a33c425d8417269e343c66c85e9083e2c0a64bc105259d310e2429266987f0b3c1564c2d8b0a169a320c6090c8130a601a926898470b044cc4c1f8a02141c5794c1785d641fa5f7c50114152ea62a5859114e92e16160820e96a70b7c8524b0989764c6c9604a35802e0e9a4d8c5e9083e2c22477c1030bfe42ec5da461b841a186c2098415081236dc47789b108fe11cc51a9337199e2ec4696825526f526c62a18cbf174233644d88d0e946b150c5cd8cb919a633ec4d8c41f213e43ba477d13317fe2fe423f9337181d186e30d933711ce348423f8d0491cf120423e8d148c37186c410c47d08ee33c230dccf308e63412226c2e9043108361068db7089916a620985f6889b1414283861a841b16a4592820d266a30a2106c5a9089a0b845c285010a0a140c2838417081a10549a7820d22ce308c9b98c30841b08345a9802f0a86140c65788e7192e326c25d85e9163111361708b85164a4cd461485070a0a150c4779167073e08345a9802f03ee146c20b840d11ce32bc64b84bb1936161499f92eb089a2082477cb25266a30a41708b85082a30c42378c2c8b5316a461648e7994e10542048413170a325c6578255258a02442c288ee90a3150c16089b1001a4a8a2d4c20d16a60554280891a841b4d8c1068c9a8a3b30f4107420d841a16a45c2420da6c6147460f8c3f17de2ea437e86eb05c221441068caf0bee095451a82bb0582305c93d8c1a841b214428e820d0a62149c94e485185c200c49b1851d183e30fc5f785431752017c106852f0a4e146c0e986f905660b7c16a830f0452083c12d82650ef6) (q (ReplayFast.packedGroup 6 0x38068bc82511c0145e66ef82531da9445e2a183d900a61c9a6d5c5c31b550b9e6db82e69f63048ca084ed7933e241419489aa85cf521476b83650c6a038c37b948b04fa52c412d80d301fa07c48bc83cf0566269c69a8fb1222e3b3c1738dd8a90b36dc1b29485296309a413e548586ca09f406994850c6a03f40f889a6a90b3b5c151c6350546522ca428f8d9f1a3c02a42c6f70c6a0d948bcd46d22f13e36710824f1f193ec612a94849daf1bdca584d359f6234d2701ce031dae094c6f15117a22e094c12a8ed4a22f52146ef4fb184a609546ac481d9f62392c1278f3485cf207488b82e6a96f40046c683df202136ae6d589f8a9635234a4454a183e209f4a3bc0d301f945e68af94a092af255c8bc51e7944e27b4194891c8547170c1b48365235209f42ef82a30b3e36aa8adc3d31af936aea4d91e685470a8c8d489f892af456ca3b42a38d9a162c2a6840b0746104c6db86352916464c8af86e9246a038c37b836504fa096c2ee80d304d2029ca5b8687062252c4431895705de0a8c4918d4b1b56282a4abc36925aa255a151c539079e41f41519303004e012c03a873d212252e4164c2c9141552e67ad92f9202152de31a83652916457c37b82cb062652d687d833a984f024c613506588e611f48324eab88fe11ec2388eaaa3cf25a451091a313d53eee02891e69ae73eec69c824f1ae53eee7dd94831bde093c7a1510f80b2443a7ddc5430a9239541278fbaa967023c0c380ae9e573cac73484791e755226a4486352916457c37b82730676525616583128c6b18d4a599495082a524c925889aa96717cc31a54978a8641ea31ac417292e1bc437491a9082a1b4c1b286352963226c88e827ca95f159486b54ad8bbe09f2a55c56504da435aa54c1551291529e2ae8c1ca92f0e84a4b549f891e134a9bed37d293d52967b082511e85528e2ff862ca9430c44431549f8bfa18b2a4ec3130675526e51094998872280aa4bc0c1082e525431e83a6a92b1bc437484150da5524e31e9492a1931bfc37886fd0dee4322a49c63522a9524619d82cb27dd523e48d84af1445523631c90faa91709b4a44c36504f934d669a82511a6146262d185a1291246241298ed50bd23b6aa44d48704a2521469a54879bce17a46ef5485a90209446f6531d849e3ee26a2cd45263a35a2a41c0510e4d50a62ca94289c070944701548180a25142a3fd071209e0f7c6da547d8a8e14fc799547b859229e2a28c5470e4d513673381531df51c9e0178727041d511e1029450a87b184ca264209811e093c1044f498a8e083a764cec904a23d22a17cd7304a235724abc2d312ad4d26a23943ca3b31bc43749348a2e71c3c8b9917a925b1c34494c16923b1249649489251259509e80d82551dfd240609189009a532b34a13893e954f044c2334a3f9a522a9c1948936924f28fc49353d795764f5c56554198a8606b24abc6f10dee5062254d42f128625242548956a8f3040c97354778e1e17baa3ac1e502b92a96552831d12a951ce086813484bf08cc12f42638f2a098aa38c41901f951be38785eca8db1ba437b946b8c721a1a90fc70f0bda456c8bc492f925e24ac4a8921f127529e652c8aaf162e487c53c54698176030484441ad849e06b2a33c3df1a812406386890106525042a32c24f1e61457e0df81cf01f924063b6893b22be2402243c64d090d511e0f281e112011ade34981690d6d1dbe3788177288e0d5235bc76f0d6d240e0f281e112052a9e6948aa6a8c72d04585843915d551867488efb05763f0a914d0d52451517e02c8222a2fb13748be545da29214eaa2dd403094951663d38116a8af40143389008a8ab4004a29d0510ce64132a28d447004d513e0cf81f4a89b046423553a9a75216c25f1cbe300ed50bea1784af095a2b6aa20cda128824002a25d1c10415372e73380331b9551264a18439128d511e37f86fd02224f4aa22c70f0719510e2b183cca053182415640d181aa10c2036c0d100d93656a21902907be0f4c6ca50299b660f5481454439b42407c1ec904c9fbb3f74799544182a63a82a1fd201094950f649f81dd12f150ee37f86fd2873025c04a81d8a86f010c0635435822a0d2415454338b2a0922a18c0a103b150be59084ab15d550b60a78923062550ae2e7942986be091aa13c4ad15855096339906ea8470ca42569412a843006c1e4541f8b2a091aa0ec7ff0f85217e42f867ca83701740a849c182462702a0cc6350c294e9e0a0864f274d505e0f0838ca82b0484a08c1dd28220e32a09c12303ca137442b94118f7e1f0c3b2876d14ad503e19189c6a81b06fc24b540b861e0c340a590d6a8131bc437b9407854e5016a028312a80329a4a008a58a80b071c1aa53c58b1617028fdc201040a0c32530c5952399295e9e2815e8fc313f43f0869110161b8a528c02f0e4e4dea525c5db23f52926278915294771bfc37e81090269127624e8a4b14a2127c5244a37807e04d2494ca371475248e10286130a7523fe14e830e89470f340348312893b23fc251849d14b923fe52b84a914c102ce05989231252049c47f5403829a1262a00c4ad12554ffe3038644a7fb13ac26853e389324f8c24953fb813a09229fcc12512c91dbe3b7818aa7ef050c8d353f58246063a9f9c347048d4fc61ec8e3ca7df053c18953ed83e64772518c1450911) (ReplayFast.packedGroup 6 0x110c04880e907da2ddc3eb92970f96306465853e589fe13ec85883eb07da161404892439a56105c5d74c9f808e327a62bccfd199a13fc27d85550a9a3034695858507d61f5c85887e7106e111c87690ef01c609445d7924318ad33f62048cfca13f043c0134cfd9a3e011c27f84fd213e0ff41fd83f527ca22a45798af9029a344c2378cfd08be517456a83db1a4d51761d0945ca7cb011c28493230a161b9496a93e4a13f347c02384fb09fa538468985092646142c37392d5037e33f424b909ea9c3347c27f84fb09fa2ca45808b1707f2011c689846f19fa043c89d852b26060e9aa6fc71d0a11537638e90fea9b71fa441754d989fe13f40258061076232c2a6bc60108b90a4e3008292a9ab19dc1f0857ca9a716141f854d1805601d2a67c43d150d5336a0f824d0f15532e3188637149553261c1865b0e01531e035856b079153163308498a4170d3c905525d8c1a0aaa307c54924b9182e307860b0e01530e8428344a98318143018700a8b3079c3869459071952fe34e8354990f04bc09880da990b321c64281d88317062c3b587bd071152f632b86550a7552ee2e4843d0bdd52e632c94b5876e43cca58c1cf086948ce97e87d525e919ee0a1864d0e1a0e343df87650ffa216c90a923308f219ea920c143094e4902a56c76728891a5e34d86970dde43ec31b93e3077a436aa50c7110da5526e1db92208be31b742f8549583d21b440d4548d9f86405415e8efa80f71c4c2fb40798cb21262000c07b000201e2a45c7190a114ee69dc89f4a913159c38054878a520e9aa42c54d074d51ee2aa83a6a8db0804138545ba37e0c4aa23c4f1264550b60f3838ea85700d410790cba19604a2969c54b25a61702032c065085d50a63038464a7c3149c29785c0a4a310f492853cba46e0a12032c3cb00ca1e2a9e1c06101094ee65078571141906460ef80ab03214ec62c685c0a7571bc437285f6a393053c90090cd12ea4ee23cdd1c723921f8c3cd477593622bda39bc7190b61113e1cf83ef0fbe1cdc008844f0ee94b5e50d8a2509b625a20d1c1a325ad23fe32f88fea58b0c849f051d5805e1cca701c547258934a638c923492ef19949e549758ad64ec2308c1490c211dde0fe87768ff304143fc42e7870a4752066c97528da0b9c1b280cd0dee4e8455c803d010e017c03090a110c646a4a2d80ef22b118d62ef85d304f90b9e06683e30dd248d4173897528da0d946db863512ee218c1af92011c061754a0f8d289c0736dca588d29859225e640e89a692ef18d46db80cd12ea51b41f186e9246a0b9c1b282b301c603cc07d83a11c06173c2e885d528564764694835f06d24d244bb83890f761ed44bc86f10dd21bdc36982ef09d6248c249947a9c0752c48ec94011c064eaa9cad39512554efe2b1853aa63b09547674e0384c63e342f48e0285cf17cc4ba946d0d9a1ba498e81f105cd4c7631a80cd225201fc03e897506ca0da4a4580f301f652c498e81c70816029c4bb944705dd4c76066897506ca0acc07186f70622218c8ec83e309320b228eccefb1c3a3e1c104c033041145e670d8f85049e3bda700c017003a021a539cf0b04a23e5a4bac975248e38042ea942905b603344808279062a01bc37b8635291a29cca48813f059220745348a41277e24aa700c5f312e9098e70082631c7e093c7924a3b859220724bac6f7019a5234a4586e9246a28ec8ec82db062a0da41b2949101ee52c437b948d09aa0b2440e89749c07380c12982551db5380ea4382511c0d36ae79e931d1ca525d64958a6712ea29048bc8a589ae750b48664a3b86ca28ea55cc019003e021a51dd4ad06d20d9451d4a7980c24bda51dd1a91476167c6d54a3b86ca28ea52bcf1f1c723e84a0c904c94771bdc36694b50dd248d406682cb291601fc37b8313038e073c07b94b10816029c44d908892ef00e451d492f8a9a45620b1c1630ece0e22493c56308524e22480c05f295d0b9e368850c8547136450d40cd8c6a0a8c8af80cd04f2491c37b948d0be617542e885cf0566038c17389010622218c6db84a91eb652dc8098efb29023632480c6f7291a08049e1856524020d7c47f940b094a507c29d82d11b2a03bc493881d9c062072173c2a3248e17cc52b82a30c6a36dc2e885d507ca4ec48af80cd04f2491c37b948d0be6038c1b486f70622218c1e785d505660d7c48086cf283e50046b982e71f19033615182790dee18d4151948d067629e42f982dd05b61754a1491d9062a491c2e985d10dfe1bf42e1915f232629cc1af821d278652bc90092cf094a36549a484d5019a13ac4978977157129e637b8635054652342ea85d122be0f9413c93b114e7521419d490194ae13541af946d10c6240252bc6f10dd21b4c4bcc89b292524be1c487bf0f861eec3b2876d0f6a24bc53c812314ad25de520893f14e62aa409182331cb239fc12a8dbe819b03344bc42639c023e9a066c389130a25dc3dd80cd04c5521637b9494920325a49a48a0b13d60e24511891b12021f0a2b2c565045550464f089fd065224428c4c4a1142945e63878fb0854736dc31a836529420a8a199ceff04a23e2a173cecf04a63762151c9a706ca09f42ef82e713f2526ca5886351c020ccc1b294b105450ccea4483330c6a5284a448333290a18d435582b301c6522c13e94b1134e28842ef91892936))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc27f8b5d08f62e8c6608c9f0fae1f2c3f38c1908863294074929716d52d761ed800316ee13fc493880110061f2485887e91026306422184410bc6314464f80e9192a4a5c5ae4c5189fe13ec5d18b9309be0fac355857f0b812f465e8847f1a05301623d848117992efe2c7853a971f110c58ec7e90f990ed60748442874b17cc38042e389fe13ec0498589076902d627f84fb09fa2ca41db8b0080072ddc2a68003016a348c1e983df195a2dcc030803d05c502d61e7854d0aaa14ac294853d0a4e13ec1d28c051a0e0f741e88b6f195200f49c480b508120fd468b86b108f62c7458b8b7f8e2a142205accc529de1f7c3ed90b10f061fdc40a883716fe33d405a8d1708361ac45ef90c3090209445ea8c512276460489940b5882a2e9c05a924296ff13ec27e85fd1662115422e8d1708f203fc0838bd518da0694169813a874b0f6c1d285e90aaa14f45fe8cbd29de2d6485886b1106e340c8778415173d2d662c294ef212e169a223d4ef19fa2f7a1d2c3db07be0f4c1e7840d16fe149c2aa8bfd0a560e9420485e916b22e3c1fa84470bfe33bca1e8c66971f4e245b34b59971e2d646528c9d04aa1ac45df8c54888f2d9c2f480611a0633bc89d8447179a20a4163886a96ff17a41ef83d3079e14b429384fb09fa17f41d28b3108122dac65280612712111c1fc87f716fe009a3f7c5e909fe11043f787e70fda1e0c41c883323aa15f42bb861f0a2e169a5c4c4ff29de0ec622081a38fce1f5a001c00316ee068c2f483b109fe2e2420a840d08821f943f590b1100a53bc493847b198132362e98c6f8e2e17da61cc717181319643414b898762068c2f48b8897b330646504b8989fe10342208cbd0fca42c4a774b7f81fe11725bdcc190f9a20263f484408c930184a7541a38aaa153460483b10a5614f468680430ce2068c4008809100a1f243c18831183232b45bf8bd916f600bc93292a90af231bc646855d0c920be461c4b7f80860b1c8ea8b7b96e603dc9e14b49803a04d20d1c92708f611c423f8d1b19f2068c5ec492789fa4c321d8c54d0aaa14ac29e83b1124e17a46048b4924b22eac0c18d1b16f613ec3c0881716fd2dee01992a305660b1c15e8bd918de0434157834718a6093c8404b49924e17a42a68bab0aaa30241d8818309f62dec6568c190fa61f3c3c188151692346c5bfcd0d08f613825bdc54d124e17a45d58555181200cc1d8818307c62dcc07484ff08861fbc3a3875129a2002c0574b49a5460b1c0d28bd8924f0ec40c1854d0aaa14f427f84fb0742110492c87ef0fd61e0c40a8b49124e2eac68d84e309c2188c951492789f634ac4938ba2969313ec6048c01124f1ac427143b18a9a155427f83b118122dfc2f484410fca1fac8588815193e2fc42048c0117be11ec5fe43b18a9a14f429383b1074a2eac2f484ff09f62dec5c484410fca1fbc3e490b10f063064a7791d5171e2e4c5a49389124e0fd45708ae30e3a17da5c4d4e1169200bc7a4877b0e5615f43388b9e96f70b1c5c48b7aa9c30f8c5c78b9f170f156c60c86710f922e1a5c4c2b3057a04ec0868b888763153429e8d2b09fe0ec43bc87810f921fb460c8443195a038c0748b7329b300f49e1c3e327850ec629e8d2b0a9a4a8c15982c7057a2f641d88c6ea54700cc3994d2b89fe17a412a84410fde1f9c3f68783107220cc87a85ab0b5a145c30f857280072ddc6958002a48743d498f82b321162f521d8c0470fb902d698f81a517a9000e2aa8c05174e00cc2a68d2304aa14f427f84fb09fa0e841d292430306496468b86b109c6204440c87c90ea202d4951800300162dbc07183b1278632a292cc4fb09da13c45705243974e00cc691825524861024662928f21ea4c7c159813717a9490e5d38d2309fe13ec68b841b166233d4921897b07ea25f2921c18725aa2f52695c555180a1534691853d16ee13fc27d8043082a103468b8cc50d6253bc3ed87d7216220543f3883709c6110c861818301c609440458c509a4f069468fc2d3026d344e00a8080996300e496a4c9f89fe13eca734c9184b609fa5efc4fb17bd315e0c192d488ab13ec27e85fd08a930361638f48966313ec27e85fd08ea30345988454981b13ec358847509bd2d6e0308b5a977f0acc1639259177d2f7e35884de975f13f40aa8473096653843f8880096ef349c64f8b77175e3244a728c5717be13f460683e31a2632c40ab8677183212dc40287ce981b327c5bb803d175e3244a728c5717be13fca428d2b0bd214fc22087ef0f062e14a3d8c0c993f327c6934ccd812a026c3c54c9fa9ca13fc9218baf1922315c5ef815329ca1f943f790b10e8e0004a788c9e975f315c5ef84ff09f653645bb94e90fca1fbc858875129e22ebc0748d1f29ce333268fc4090816347c695887304aa36dc60654f1882e34aca77840d199953be27f84fb0b0a0faa921c441088617a40749242a9db01d43a387eea9b3349ca7294e90fca1f24a6c803d183232c4a75c3e3010d306627f84fd183153a6a7284ff0882110c2f180e31635539e04883eca9cb349c1ed8d12888f13fc3f5844701c60212a71c18709c1538627d84fd020a115a9f2c3ed19fb42c44084c5798ae349a64fc0e9175d315e67e8ccd27ca1f9427f94e11a5617a462b8c9f0881538667e8ccd27ca1f9427f84fb09fa153420b8c9f175e) (ReplayFast.packedGroup 6 0x22f21d7c43301920ed42008b77075e13f41f2848d876e2c421d7c3cf09fe13f41f19221195233d422a87f30f960ebc3978557233a30d2200c4c716ee000c0c58433091a03241da84010dc3341c23f8bd488030fd427e8047021e10045c383b7077622c4013869f23f910060238400898f2ddc1da84c7076a341a246c4330192062c1dc85db07ea10ba219c4ff076a062c0648433091a2bcc1e78b771a0e2dbc662847b1a2e10542098ba709d6348c074802b161a2e242d29232898f11c467a448d89fe1234579417982f2009a246c43309fe22a427e8af90192062c1da800316ee341c1f28471077e0ef467a840588c2117c263853b080a009c0238c0517a110ce5bb83b5031613fc01e8d0715e611ec23f84711a2e2f5467a840189da4b52064c4ff019222b456a40c983160ed40018b770dc213e40d786d708661cdc22f88ad114a2b6c52588bd091a0f0c34f853b0802426c3c58a770392075406a870111ba235c574918d15da1874575871b1576487ca16859f0f7616743ca80c891af13e434c871715da187457548bd949610bc21a8401039e531429d48ad876a000c8ac8b6f07ba341a39bc3b51a0e13f456f83dd076a000c8ac8b6e886713f421983b500062ddc5728b108867062c3f584330dee12463788429248a125a219c18b0866073c0f644338fd6062c24b86ef036e07b61fa878a836f072421584d283170ed400184ff09f613f40c581b716522c0445981ed0fd602d41e18ae10e6e10cc248849701aa1b9c32e88f10a7610fc59b85b70bed1cde0db84fb031613f459484ff16021fac05a83b50dee1ba43418736892306dc27d818b09fa2ca427f8b010fd60f0c0f688b3076a000c3c58433092e19745d5443389f622cc27e8b2909fe2c041e180b515c213e40e88491220a25442198b388fd7125424981cf0dee10d20f6c4fb036e062c0018b7703da2cea39bc4fb16722b844a88433895e341a0f6c4fb09fa2ca458b861d167219642498951016a2b842558cef08f2249c5e641b789f613f440181b703da2cb20dbc80303160ed40018b77086606dc39b87eb076e2b9239bc7370cb25032219c433115922e68d9838c915b062c24b81bf0b621ba439b850b039e200c5bb88f50ed710243c5443389fe13ec37386f70b620704219878b15e110ce33086590cba200c0018b7709f623d44568baa831713ec27e8bd9031610cc4018b2c88672f6427e84fb031607b65bb81ed0e322cac30e8b0e83db43f427e84fb158a449c4c681ed0ed61ef49b941ed89f613f44a681b5035e45f4587418b97b210cc87e83b516ee13fc27d81b5035e06dc1db848d157a2bc445c88f50e6e1c6491e81ed0a12251418a898309aa048c0c548b997b2200e38a84ef0a1106de87e84ff09f6200c0df81c103da126403c86f7086a2bc455e8b05128a260c09184ad036d200e39b85b10dce1ba438a8499296223d2219cbd916ee200c91a91a903e21ba438c850b11ea1024219480397b22ddc27d88b90a121c6438e87151006238c56c843f167922e65ec8bf1000613fc27d84f909e22b9c2d881c3167e22e446b89451306237c57888bd0956048c0388bcd19622d9a46bc5d3163122e659f8bd915ce13bc27884fb15b222f445c895311e612ac0448b66917b13ec27e8c0915b922e687e84fb09fa10fc47b88eb11ae22f445c8659095648f418a941295b32dac56c48f395c623cc0388952967f2f6457385b1038613bc5f8800316ee13ec27c880311ea238c21f8b190ba62cfa58cc60b086a1e2c232846b07860fdc012853a95cf2f642778bf1076a000c5bb84fb0dd21c6438e880311ea238c3c5843f15ce2c625f8cb7709f6070439b85b10e3a1c5440188f501aa238c21f8b3f96322cf659e861d167d23d627f84fb0fd62bc2471c8e311ea187447b4ae788122b9a5ecc4fb14352eae1fb853a95cb33d423c8ae4974710bc21886f70937073c24d4b9380320e9a5c3c42f08621bc48f84b7ba51e43d23f5c4ff09f61faa5b9c69f09a52dae471843f16311a7e34f86a30a75217e2e9878a836f0ca436f81af036e1b5c42f4b5981aa10d2573cd1709022b965ea8927808e0e9a409c7831c05200e56c8ae70c3a2b923f7c019004a04d23f5cb050c3a2c1a221c26512e90ed65bb84430bd213fc1da87ef17121fac4098b7b081232523f5c7ef0bd213fc22087e50fd61f2440a880317be11ec65048138a82340c5c38ca48fdf0f4c1ed8ca0876b2ddc22185e90a82000c27f83b507b611043f58805124e11ec94b8db710262dac3f78c0090272ddc2a084430bd20ed41ed8b891b6e10542048bf11a562e4a1dac3b5173e204c20a8d0290272ddc22185e90a821ac45ac840d19790ed64098003076a2d7694b8b66876b2ddc22185e907be0ed45c487eb197a20545ae84091a052d766028bde90272ddc22185410006011c1d39297079e2d9c3f78db717f9200e1e98c188887000c2218803082e102c5cf8cbd193e1f5c3e587e7076a2d9c8ac9297079e2f621dac4ff07be0ed2401cd0d0887000c5bb84ff07b62d74401847b1a3610542048bab1992327c3eb87cb0fce30642218b731959200e5ae83db00062ddc27f84fb124e200440187c921621fa44098c19088632b40718b731756010c20684151992346c17184e118a6060c0454b7381d24a5c5b94b5d882e104c20583db0006)) (q (ReplayFast.packedGroup 6 0x2bdc95e8cdc80ab01542a18af680ab2e9404886c516da4d8c653839b006613bc0fb90810f020b84200873500b2015c36b80551a41015e30d8af680ab1244277803321021dfc41487810ebe1de43f890ab01220e6c0fb8b470a0213e42838401058e1cd4935812d0c5a183c02c805700aa07740c2877303761edc3d7922d25ce31ac91c9355222633cc6278459068e0eb455646d78f024d8c653839b05c2100439a80590ee91b165d286d71a42152436d8cc326be313c36281ac8db71b5c6908549174a02441ce86db006613bc0fb90810ef21c9420082e08daf1b5c36dc5050a0e01440298d088daf2e9436d8cc326be313c0478551266e33cc1cf86d701fe100408386df17a51b6e5d2839d01221b5c20086da8dbf31ac0238bd70c120b6409d83610c8d1b5e01984ef03ee1cb43a686d68db70b845d246d781621b160748cdc89df13bc57b8cdd07b63412277ccdd09de4cdc67986c51a3a09541288ba5189e026436b8c1717a62db4682815508e64d6a36bc40d19864cdc67985050a0e4d8c9098ca71a0a068420f848517a611cc57746c589de4cdc679839f03ee105c5d28033049e313c9af859114ea330c2f18af70eea0b8404885430a3615dc200882b0db61c92277c4ef189e09441278d1d082e2e92277cd2126be330c27786c5174a09540488d1d0b220b1c01a8401092215240fb8c2526be330c1ce879d0e4a1b5c4328c310db70164028936a8daf0cfc1a3829518d51b1669084ef058e10049af8cc3073a12442a480990dae31ac36d86c516991b6e16380350a92309236bc099058e00d49af8cc3073a12442a481f7068e092c2bf86c5103e3092362c51b15ed1a8e2a4937c89df348457b8bd326be330c1ce84910a9207dc28d82e1174a02640d084171a3a161440f921310562db49758cdc880304140818400892317fc2fe840198d64d5467943fb8bfa116a1dac3b50a2614443c7823a876b42040da87790a2e42ac11d41b5a59642020d7c80b0ff505f61c285dd0e010326175813680070ed400180c909ce12442a8850b0a1206f438c929102f9032600183b501921b6c27f84fb036a06bc36b83fb15e2185c27784f1160e260c200894487f713fc06484fb076a43f455e80030c2e1b6c0d786d70a12251438c871d0e2a2c1458183fb160d124638a84e90a1105f626786e50a1105e60be8178876b032427f8a0285c71a8c2fb41b788ba1aca064c0030aa20324248848d076a0b8c0db86e90dca000c8fc83f5235e1b143c586a301aa1cdc36f8b4315da10fc47d473795b62c7c21f88e48dbf0ed40648491091a1dac39b86de8ed725fc4c9843f117d1cde00186170db606d40d786d708011b7e4a18955087e22ea248c3b505c6032437280030c2e1b6c0da81af0dae13f48fc91af0d8a263c599849116211a8e38b87130c7d0fee19483fb238a4b6a1dac0c90e2a1c641da449ba1b250f486642e389f60b8c50d43fb8006185c36f81af0dae17a41fd42e381921c541718667076b06dc24d800285c7032439b80c90d4606dc37484fb11662ce438b94b9166e2b841da843f11e203541718bab0f151cde27d8719143d1a8e27d84fd16521c64595449b876a18fa1e1c1f10a1506de064849b0e421c640db86a307851b8635a91b125b50f0e27e84fb16562b144a683c309fa13ec37084ad161d1b8600186170dbe06bc36b92dc8d47032424d80030c0e1ba43738497037e073c3b5850a893706dc00186070a56032437486e709f613f4594849b076e2b8424b81cf12a21e2c35184fb162e12ac5ae46a389f601bc03888f1081a457a0dbc0030c0e032437486e507ea10bc0db878a8937126c21a40c98192282c06484fb098f47cc50443c389f613f45628329129903261e191f3019213ec27e8a12892310044a7445f931e048c4a7445d90e21f141c743c3819213f450a40c987862f64064842d838216c21fdc38d0f4e19e21e1c42d019207248c681d509f2000ca60845d085a0fd421783c3076e03240ea84f90006530432c87010d460fea216c0c9039e1bdc216849888bb154431f44338aa2292a214c52d0a7218fa202c2d521b1100626e91f522f90fee2a883a7003214ea171c5db078610d2064c00309f613f406483fb0dee175c2ef84010bf2182430387eb092e0edc21481bf0b622b844a884ab197a33bc633810708ba1fd43ec82e3193e31348e68b9e88031bdc2eb800327c60edc2a883a700324efa1fdc00309f21e2c21a818b076e0f0c2a883a700322eaa0f6c54b177d032606481ec83175304303860303a2125a064c0030aa2000c0c586070bae176c064853a876b1544001418b8dee12443f540c98de203240e383f5293e10c2064c0190dee43cc1d34003831603241d784010192062c1da800316ee13fc37386e50866131c39b93230a1606f40df84d1099e452424c845f077e0fec20287ef0dc10fee45383fb0a751cde0c584e70191131e21983b500062ddc27f83a7008e22b43708ad2891b1ba437394b4880303240c584ff09fa1004246871923e62bf2246c0c9075e062a200c0c903162ddc27f84fd0802123430e84c70a1216c427481c103da2bfa263cb77091a1874064818b09fe13f438a91f315fd123627f84fd15de10ce0c591f301911006064818b0dd20ebe2738508819310cc064818b000613f420083af091a13f4588845f115e) (q (ReplayFast.packedGroup 6 0x14e4012801f0a6614242d883e509ce06fc0e083cd08d61cdc37b8496972714b45c945a98402080c2ea827103821c742d4850c97ab007c00c808097a71c64286483b81be177c39b41af835e20ea5e8c7070b4a1aca571c70715c51b562ec82708d772db4344865b06691ae635d86d50d7106ce11985cb036617b25e6c2a506a92f2e38b9164890f0ddc386864d24e2121a5dfc26504f92b86576897f09b62b825d5c55d0a8615e25d3c6f70dd21a0a2b0c6570ad9021601e808488031584200460f857a183a5d2c4d909ba2cea5cfc48d21fd2e76387934097130794a56921496f73bcc77a841f1ded2dde77d901304a23e1a5b7c7f1192d2db638b8682946350bc6c846538ca628c25b5c71128d52d9e69a8d448f671ecc3bd4b5d8cb60c42310c621064a51620d8c44b091206c489e4b4d8356530a394c72900ed2d1e0f29444967f1c341948fb09463112c5184b3d8b4a46da17ac117218e0bd2596c24f1c392cae7818f8f049e388a58cc6910e121ad2583c79324712c1612a8e1c9607196c1864aff85e60a4c3cf878715d12bf60fb85470b0a48c41084af99f860af480a4aeb805e151c958908095d31584a2f4ae7870e0a12572c2ff045d2b8e2d2924e95bf3cec77582b91df92b762e9842e95b71e4c85f413da6b2435408a813c86630cc432d8383061e0c340e9814b29561c0256cc63b0d112b5614c833c95a7159c32c928494f3174c53c49cb86460c644e54ac5877a4aac47b458b8b16163438049bd864e26f255ec6651ae52a6e303864695330c0c9ea4a958e221a2a396d09b0e592a0e29492a094ff237449cc119219924d649c8935063a0c645414a778c0e11aa509c09d013e1672504c6f70dd21a2a201c0d9080527ce31886370a75266e3bd8517250125ce79986731e6d254e4b990708f971c6c3e5494f944e0c9c4e24935926a0c5c4a04943a0ba23bc7eb493994fe24e41918a98924b159c32c83cc91ef196424b4463877a052423148f58bfe0a52231c49708c614ea479ceff0ce23c0a3fcc4730ff1100e201878a91d734a404048e38ba6510a42fc0d510bd237e4d088c100e2241246ec66527dd1f1e2ae92948e5b1cb48b3478f814a166c12446f58aa2191a126d22921b1075612280d92999074629485350c8d070e6db81c31a162fec0ea8b9d2506312c12885470dea07441c0837f06d60db40d086ab179600d410fd187210107560e18d0b03aa312c0478db717f609543c78033185636dc5fd81c31c06342a0eac1c31a1636dc5fd82550066151c37a878f03a20e041c2837f049a32ec1b680910d56473a0e1c1d103aa074494d81d10386238c68041c39a22087c0e886ed0386135428687c714651e3e0e8838106fe4b6237ac381070a161c2c28c4b049a32ea10fc1d107020e0c46e41d584322fea0e8c1cb043e319494686f511be133c68081c30dda143467682b303a207541c186fb06fe0b4416a82d305962fec6888bcb190a1a1c2a4803508ea0414351926b18521aac26d878f1671237e10f8c6503a2075437681c303960e0c37d837f11be0b2c47548df843e31941598415259a2e745fd84130812342c65d876b19a9087e0d381d103aa070c0e588f517f6087c16e8c8505e623cc68588df04aa09445ce9283189523ce47a8bfb034e070c0e581d103aa087c16e8c8505e6237c3e3d27f1896093c20b8b9c843f23dc685821f073a250a10fc8f3173a23d45fd88f71a1649fc625824f011e2f2c01a82b3034e249416f8d110f8e15243bc821f0b12250e2058cba91ef23cc5ce88f517f62f2c01a82b3034e0e041c290f504aa151c3bc88f7189609341238245197615fc046839d124a087c16f8d1091ef23d45fd82b311e62e7487a87790a8e09545e58035034e023c2c3892505be3444441821e91e72f2c47a8bfb056623dc49282df1a221f1c3bf882911e617fc43584151a0124960d381d103aa070c0e58383190a0bcc4cd48f7a506312c47a8bfb04a223ca47ac1d103aa1bb40e181cb07061bec1bf82e905b623aa479c4171a1523ae642868710c5238e36892748f1f0ca43c748df8706266a10fc79d03f217fc081881f0e4a087c62448dd858e0af45e5920318c91f8e3e187e3087a172406591ab019610f43e187c10eae211c07694bb0152167c20d48d78eea530245ec505239522c613590d6915f00e484f48ad87c649b2454c265260a0fca2f8c70b0f7e1f0442d88470be219f2453c0cb24a1229632f831106260a7419e4871a2f605a490c486597662dc4607484b8a4e14c432347fb845608a4297933e8f631ec442547f3848a0274a1847cb8662196c345476b8a8e1daa3e2c72114910a4e08382928f5f1bdc48083108f4f079433d4795a7b207623c7c321152a187454d45af8b5e267a3b9c5a5236902b6019821124ee02b23b5c03304aa2dea3a6c27104f91cde101946c8e5b433484346df8706051c9e986db8cb60c3a36bc29b06151b162a392b11c0518b62ae85768b5f0e1c49244ef83ca079c45d44918b0e16ba02ac0551b6e300a22cc1fb011e1c92024c04928f510060fc910e80ab337457b84ef0802329c9b18b6d26f61df48738055081a330c87684171a39100602a840d198613bc280850719ba107c52943ad883e27ca0c2c43d14a5015e00d8d1280ab1b145b68ba526c6329c02a8cc308163474701877b0e56) (ReplayFast.packedGroup 6 0x32ca10dc5010a0e2612076c0ed19a64cd4675811f89022c92076c47519d503ae0a1894881972e540c382e0818b140439c80eb01da2a2c06580eb023e333c3ad84d5039a071459a81a9018a0b1c1628bf3177a31ea08fc4d5039a071459a840d035103ae065875b09aa07340e28b3503524cdc0758477081a32e2075c4d5039a071459a81a90aa6032c39c850101d6104436692e117e618245e18a8a81d713540e681c5166a06a42a980eb01961d6c39c84d5039a071459a81a9018614042818b1716460d84557869502da33dc2068bf281d713540e681c5166a06a42a980cb0e72294c28086ab03a244c45f98ccb04a22a2c62293971785032e065811f07ce1d6c39c84d5039a071459a81a90de61bac280850315162c5c25d80eb07d22eec67f821b26de2d121f4c5050a0611949068864823f1d6c26a81cd038a2cd40d4847701da4cdc2a98bf881db239c3ad40eb81960f9c26a81cd038a2cd40d493370aa6340a065c5010a062fbc535875b17de1ce426a81cd038a2cd40d480c3015214040658a250a020d9c4f540cb8a0203ac46586fd0a02079c1f480cb114e4534076870d0eaa1f041c482c11526047c54843e98a02140c28383e881d7140428185071a0e079c07583e996022c34543836105820aec5568adb071103ae23e86fd0a02141428188a701d62ca459d8a8f166e18842de8c6f167103ae21d8421083e032c23e8477073a1bf4280850509f212f425f83e901d62a4c5468cd5090e047e2de8c6f138d03ae0f38377006a07dc160811f024a0e243e18757037603ac02787289a0f14044654cf791ca2a2c59182c105760d841b38aaf15860d0c0f3879307111d6606585c90b4a1d623adcb3516491ce659a875b266e1ce44108cf68e7314042818d070e722c5a683c36926c11ce63ad81d3038a0b7c37c82d5061e0d741b184d5039a2cd40d480c30a02141427c850711ca2b0c5578af316222a844a481e306ee1c24a16816d0196051439c4d05806a3072671d1d515ed119e282850301fe04142338cfe8eb71d6c37586f90d05302e2fc85fd0bfe44b4631475b98160b2c16d836305662cd40c185010a0a0b2468a8bcf17fe31a42408035020604b43ad879d06760bc46244c0b966a1bac28085050df21a1c1648d15179e120457b8c9316412cd69b38b3497cf00540108138966b14045f38503162e06845299335166a047468284bb05c2102c5ca4be7a66a068408e82e1173611bc5d04a6b89ae286a529cbe71816338c26b84d50dfa14040e281cd0a0e06a405480c3119e294c53583671482229c41d8a6697cf04740d0933517ce34161708b9a914707944514c0b8a0229625f3c5010a0a140c52f8a630896296259acb351a0a4d7c68c8c0b04a62f9a682cb4504aa340a5e1cc5d03420aec5e14b35975a2e045cd825109762cd2681cbf309762fe2432c5050a064cd49aa942910c92eee67f82c717f12dc65b88be117660af45dd4b7196e231d415d8c0e841b0144029820c9a03289430f8a2289d313a48a9440585be10120d8c86f0f7221b43fe81b0874b17d41d24cfd9cae093c7de4cf98b6a16ec29d4cf58b6e16fca5e4cf3887a2c7a677c36304f933b601b91e899d318ec319853a99cb246c51184ad1415338613c886299bb25d49004cdb833e022a66bc10d05b204e2652cca50292125266ac43d152133466ec8e23057a382a664c2c71d051a6e34d93b497ab094c7a041ff840a07fc1018f7f056a3b7a5e0d37b0ef21dec848872b25de0bc466448a382862f02287c4a727ed07ce4518bd5113607cc2874cc9a4de15e22bdc141028615ea65dc4ed02ea32ea662d2e10d05330e03492f08323136c0c84cc1a3d606a265ec16f035132ee0f49138996b03740134cad844a516a654c9752136531a653c43d1195329624992010cba0ab2650c6f70dd21a123c4c125064612840a193dd071115f60238a708af71e2457445118afa14442bd4861805a21822b1c5632911194e85b9320835f06bc3294c9d8d6216b2056c24f0159183e2ff860e8033009400c81389933129c0b14c9587ea2fea42ec4e710b932465048c6e98ff14b429b836504f21702636c7a50fda1112635c1030bfe1dda632c5a904b60814100853304063192633cf4b049e37e20b1c1e502c53196185940b038e1bbc1aa4c5fa94a3b0262ac8dd0675314e32c932686631c6c19848d7834e235a606c0351819062e282818a979b05dc5e64c5185d645ba627c69b27f91b5e2a18b848baf051c36b44038bae100a5e2c00317892d860018b60989b000c6704c4b8006336a623c00318fd2fd60018bf4972f000c5cb4c3b8006339261ac003196930c60018cd09857000c6744c258006326260bc00319ad036e12d85a901b5302618d93a6980b07748be4c0386465052600c3d918752ff623f906497f703543c54bf1840a08040a081431112237444a4bd98006311a5ebc00318bd2f5664885a8969b1a4c384924f169a46da451c5a904b609ea44bc1e1236d16a62d4889a910b415479082511f4521f6a5f836a90771c4c8f147739dce3bdc15b8e628e6f03341b545a9910a16a441d82732352034c39b86e922a6449c26a84e710fa227c44688811146225c0f087729727081410181bd03822e4c1aa483b907622143908bd697271bc439b483b910a2e4c5ea883a97af16a4142483b9076)))) (q (q (ReplayFast.packedGroup 6 0x3d203bc4510ca2122202ac0c500aa104c0628055082a102403b81c51b6e2ffa03bc21300ee11c406586eb0df22bdc341867111d901de109821b018a0154204807726c6032c37e86eb0a0a141c6598d2d199e121420f8af70bee17a457d42138436031402a8409082a01dc9b180cb042632cc6968bb1199e33fc1cd841f01224cd49aa92f5183e2f8463a84670fbe00c40fe8af70022016430d421381961bac37c8213266a2bdc59286830ce211fc47642138436031402a8409082a084c67d8cb917361dac9b8421b818a015420480cb19d6339c65b8cd90a8a1614170821b19a50b860658ceb00ee4d8c64d848508e22bdc0658ceb0dd6141437c86710d062c5210dc07726c6326c1cd8213266a4d545e38c0b18c233640fe8af70a364404992420da50e331a094d0f500664a1a065c0c500aa4cdc03b850726c600f420a855108260e9c20483cf15ee1dd49a7851b03f2032c1708031041a04a46518d0f197e336402c85850a7e17a4048841f089e2bd2106c07700de4de465c8cd319f6114c20f93690f9904a603b80c500aa4cdc9b184150826102457b934f01960b8428084730252326c60a8cae825301dc0628055266e4d8c20a803d082615442048af7074e4d3c06582e108e604141cf80310eea07e41e782130a0a141c25f8059090a154c3e9801115de2a241f4876101220b3c6098c7a819714142838ba1175a2e545cc8b9b16262e4203bc0cb041a2d2c0658077042603142818054819701dc062805504361be406583150dd604a43aa421b8826102420a81c584260712094c129090d07166878cbf17421dac66c4129838a01dc0658159043501de065831500ee1bac28085050df204a45ff450388122d7c2818b750ed62d8a281c0c508260152065c0cb090f336403b8bff018a01541068ba1090e102465f44878426031402a876b0826343a106c0c5082a01520e6c77b0e564ada065c0cb039a2bdc1ed8b62839b08345bc873900ee2d3c3338af70eea2eac41a87830399083637585010a0a1be430b8864839b01dc5a78213018a015420a8413169643d45ba40cb8196073439c41d787220cea0e6c1d7039a1bac37c820d164a0b94341420d841a055448a420d839a01dc1068c0f266e0b945fc8473164908360e68213018a015410682e5081210542098ceb199e2ec43b58d2c841b071437586f9164a055410d868283af1bac37c86170d05073633381c500ee084c37586f915ee1a0c28d933703a62fe4409815508e607320e9c02f183907361098930838b0f8457b40cb83ae074c37585010a0a07140e686f901960f3c642868b0949032e0e281d3041a2d5c03b8bed03ae073424380cb1909121e10984870c321dec6714487805e1d5c9538c1a85af00bc5ed421b84262bdc3ba88a723a90836062805505c210545c641298d160b2203bc077132e1404282812926ce0b245e7821b1a2a2da40168af70a82324c43c894b194611e49b68cf0825301dc4cb86eb0df21a1203bcaf7132e031402a93370dfa075c37581c5090e01dc641841508262e3464080fd0bee14846474077838a22ac28189b1090e083401680c500aa4cdc10981d702a601dc39e909125de0bcc0948c63082a0b5c5cd80fd116e334a094c1291155140e1e78048825304140a9820d005a084c06280550a02140c03b87430eba04a40c19346890f26c40fc851b018a015499b821316ca1024024839f08264d3c5af8b63079e2dd429f85e90b0a121c2bb82d7105628b45aa499780824cc437e81d70dd607142fb80fd16351d6e29886448de7023412442138eb60acc8cc875b0de60acc37e81d70dd607142fb8b1b04264edc07e48658d060b223adc2b3018a01548b78b2510ca1d6c37586f90d061ce2432c75b1a2a0b1c5ff475b90ca031402a86cf266e1d6c15986fd0dd614042a8864708262bdc30485f718c231c46318c690bd211cc58f48e7950629d2453c68d0ead21960628055213a2c923abc02f00a201da379c7570df21bac34286f30a0a075c0e98501038a07341648c848eaf1bcc3ad8c590566031402a86cf0ead204e062805511562c94170932b17011d6e3ad88130de60aec3948bec904311cc2a948138eb6047414382b303a61be43948b710eea08741898c788aa70f5c2a9475b964a031402a81a527011bce379872985660862379c6f3018a015439486cf05662c9416082b717d21d5e30486f48e531ca460782c517651ca616082c317c11bce18a86f90e521bac37987558d0e1ce6280850505911ca6062909d00a91bce68a82c317fd188685887f11611124612884908aa7121425f8c2124cd13e618c8a968437075c0e981c5039a086a25fc4850e5d12f640987d2890f140454843fba9a6003c1fd444b8a920af4a51442187a62b5a10dcc8516d2054c5e740cb82aa055c5ab40c5818a2fba064ccf315e50316065821b08ee03140648b2487d33174630841f18b5086e0659337018a086c0648bc88437032c99b88208197086c26a86f30dd61b4c20580ca843703145f785010a062e9410d84d7132d086e2818501023f2e944c840ed89ae13644cb85bd1325032e5f780ed0a02140c283811f09b22c04065841f07d211d42378d148197105c065411f97de03b406285010a0a140c10d898f1322112c1f4841f199e32e499a811e87d30fa423d811f266a33c21f4ccff26da) (ReplayFast.packedGroup 6 0x3ec607b8d7e9f333bdc1288f849f1f35e41288d629f1b357c1288d749e730c744444f339e0e09547124f03a4020b2276cc3830a76318c306940a9d0b09e4741cce1067634aa729c5ff1e4d393620f92f5034611126a4cc811a922f826ffcf1f209e095471c4d399a72357412a8d909bcb3bdc70d8255200d35f66f382531db535ce1228b350e710c9619289089a9309544094325921e0c9448f4d459aca09546a04d2d939224841938a2a9a573e346958253263934ae6ec82511bf92c168098b051df5348e11280269a43091c122852f2841347695c8000976707a41ae8738964b2ecc59282c31d4d213e593884e9907318c1874c819906320268dc0472909346605093909a2f0d1c1558535226534564a8919f1275341e1ba8d0706e1344e0f48370849702841254463a606118c3084d1183d2065c05f8651178d343e4ed869314491a9637586448d430d5435086a49a1b0a641b84c9b8136167249cc93921b114061c084510a02326a685c6a106a9340e3778d02983f307c39c40cfa42e308493f80cf03b13426a5e86829a0f0b2c1aa4ad395a610d2678c59919e1340e2ce8c6299ff1a9c9d94cfb8bfe375a3cac03710b21e5267bc5bf0b6e318a14fc0bb0186009c1b88177053d33ce37592108a6f14dc29685c0966b006c59a4cf1869e091a234c60b08d133b61aa837099d70fe43c54ce79c9219cc72646a999761aa243cc71b10f1338e49882288d9707a40d446c38d861b2a66cd3df08c933562dc86c119a7318c2284ccf86da0a9c9a94ccb865e33a434247378e6e0dc215fcf031dc20afc72e4cc786220c4c661c2cb067933065d38a0919d20cd262dcf0118b63a5a5b5c65b065e2daa65fc7110d3132e62ea825b0b520e1438b94bd08a132de283822e99670bfc2284caf83ea0cec17e81d8994b421c202916699471e1465244f9950213e449f429f853e0d522c6c58d19371a8429d48bd917a198429d4c8f991e2b0a649c3bd0ad9323e49f84a1158d304e54b8c13159932164f98ca08d4b1a9429d4be197c2354c0ab8db492a740744a94c83a23234bc0ab8d408d971b2c2284c81a23234e263dce1d0ce2387a63ac34d032e0dc2638c47f0ce641aa634c5630791318e331865f0a7531866be82511acd1a7e34f84d182f2134262ec19d0aa505f6388825b0b5219fc0be89f298b70aec7e44c5983b222f40a84c458cfe1a042284b3580420542457c8af16690586256812502c1310e315819d032a2e62610c34d01422eda60fc34d03b1306e36086c908a130568e6852921a5304e190893e981f03349e2412da2d204b2605d333105d2ffea5e868497f34fa470d4bf38dde2daa5f7c097018d2fb62a7911a95cb15a45724be9972217025f0c15902a63aca5edcd7b02a639ea5e7c21d034e1834182858b0a752f2666691668df319940a786f9245d2f1e117816f211207625e1c6ef0dca1a125ddc5190aed2ece5928e62976311143f287c92162032c40f4bad8bc64ada5d2c41f17434bcc58ecb1d08892e6e160926a973305440ec4b958fd21e825c8d4bd0a052e36375853a97030f4c7864b7980a2157495d4b75a64e1a242a594bc96e305bc0ec4b6981f203c40ec4b6580b64f9a54dc55115352d8e5b18de90a7e379a5b1c5430a8e394a11ec23d25312d7e1eb83d314ad2d5e0e481cf02351b4e86d86d296ab17248b94b5186ea4f041774b4f880e2d2e0bc84ce968b1a7c2654b398222054259ad28b05dd2c9616082c51e4d2c562a490a696274a3c7014b09a1621fc4a69800f08ad2bee01990df15e92bde0a6849495eb00cc97e412984aa04a2577cf1f20a20af47e94749a53211643a44adba1ea2d446214ad78c1a0ab2556c43913092a9e5428a8708722a42547ca8f154e38ac1278f98954f094412a8dfe8b2f165c20348238d3e13421fdc5450b0a0e7425d85fd104614943ec87f707f50ff60bc83fd014d2a6654c82c1056a3a1254cce8d05763f02549c2bb05823f0a547cddb1e1a094c7684a899db237941298f38950705ec0bb80268877232c21d8a0294ff1cac2884a6b8a1614240df924884bf172c12f4a5383d2186a516c03902120b7445580270306023405749b1868e43524d6c0db04e1265e132878e92970f7c2bb493180ce018c0ec48ed8a82423245bc2bf26fd064e243819303b1052624b8149027122ae01c8486914f02840ec48798cb64faa43bc54b25c207443018605074a1702432c6590d1520b6332814f239229fc013923b02f60762409c813105a05640aa8e5c905b35740ab8d48902751346b2405580aa330a3f9c05523d11e5602a8cec8ac701542b1477580aa33021d2c05507491d8602a925c8b1701542c5475d80aa2a623aac0550f291d0e02a91ec8e7301543f9417d80aa05f236fc0550dbd1c0602a8aa68dfb015493446f980aa50e2305c0550c151bae02a94c08d330154a64465180aa4b3a306c0550c1918ae02a921c8c370154911411380aa044a30cc05523d50b9e02a82e68aa70154890452180aa430228dc0550d31141e02a912a8a0b015443b450380aa4412280c0551359121e02a90c482130154084446780aa42f2228c0550e01076602a81d8889f246c8c48a0a87d30f5420f805329da1112170c541105a18aa10dc03300623972109c02d01d252ca0e2c51707dd032e28f851907de002c1d940c58bd2)) (q (ReplayFast.packedGroup 6 0x16145d84d719f4a09447914d69838e341c05c80bf212d359e17e833a948b29146b04ba18346107c5d08eda9ac30f944fc4d1d9e463bdc29f855b1a3a054c7318d53834228de0848a369113068c6b0431f911a22848fd831f111134c615986429a5f00bc9c64c6da12e307a635c02f16f11d76115875d28152e56101940b0eba4692522c3cf008636dc379948723991bce3798a4504a23c2c6af83df1e0d29166ba8f9707be3e4a379c6f304a2359c8638f8e8de71bcc1ea83d91f491bce8ad8f8e80131c5c38986e504f209dc2f180e3170236dc7098a4500121bcc6d58a8f16ce43bc6f4802b271a190629e85411e820b7c32093648de7457c37680e3172a40bc7868d970a864f24689833b1f9a0bc419e8b53056640cc3798726972b1e3c0718b951e7a3c946b48ba51e312e563c780e318d60cec17c82f1067a0acc636911720b240fc7f1841f05ba0b7c2228eb9172a41ea636c2b31b4e36746c382dd05be107c6a98c6d1b752e565ca937e98d71ddc8779059176740fc58e8f768eef35c46d34009948a384c6db827704f21c4c38b8b810bc6038c0048a8f16ce1cd43bb8b631bce4e3483e87a585ba0cf23bbc0e320551cd62a382551ef900268af86ed1702038c3c7800918d6376c7858d5f1e0a14fc015839d0b0a02446898ee303fa2de4761833b05e20cf45a982b305ba2ecc7878e5f06e217fc9bf8103067e1e943bb87350aae012c86b4c6b8dda038c12a8d3b1a2600bc706833b05e20cf45a982b31c5a5144379c00d25cd00263c7915f1702038c19d80090de637746988ddf174a379a379c2f107361e3c37680e31a5e34dc6898053005614fc2ad833d16a60acc16e8bb306e20cfc7848e4d1dca398478d81fd26fe040c63587a50afe1bcc39a4f098f1e3c442c28d131dce0cf45a982b305ba2ecc7938e6306e20cfc6354d439a5e435469bcf231c9a3c5a697cd611c9a358a004c6ed001131b6636937e8013095417880e3067a0acc004805328a1002619e878f22be34fc6a18d3d16a6344c16e80091a8e34dca3c8d2e948b384c8af8db704ee09e437386ed0e261c5c5c085e301c63c245228dab151e2d9c7de830f21de37a4015938d0a7a15048ba8f409f7b36dc7de4a4581c636dc882915f148944167f98f011b22406c877c54327924e32784ce1322be36dc13b82790dce1bb438987171702178c0718f09151e2d9c7de830f20562d8c7be8de7271a00a483e90c3821a40f61698138a0570954129802b218a3b6a7dec7171d0933b61698cec9efb094401790c29e13457c6db80e30f1e3c24522ca451a270d1c68987389e1334e46f28f031c32385c70f8b6300124e32781c255220a3bca709cdb704ee09e438b8f0921de3c0c3c78dab1d0a0cf440e82f111df2d4c16e82cb20563df41278e571b9e23bc7094f7d9efa3ef44778e7ea05739b47a088ef1ddd3c0e8778f0904ee09e437687170e3a2e042f1910f12860cec781902a928703cc07d80e3067a0cec90082f11b6e307c5a982dd05960bf44a182c9207a2c747ba4943a0b237fc4a18ea4a1df3c2407980fb1b6e09dc13c86ed0e2e1c7488990ef151e3fcc4318c1f029e0b2481550ef9e1236dc13b827922161c5c38e8b810bc643bc1318d2b10c6480489650ef81e603ec6db86ed01c6307c0e39119029e43bc896c2c9207a404c20f8913140a0ca44f1511990c6338c86f4f0981e603ec38e87170dda442c13c82770bc64464887878f225a370e6db833d183e0b7416582df06760bc40a78f091c52370c7068e2d11de389a784c25505923c22887c7170e3a36dc887512d81c6178c13b82790dda1c5c38e910b170203ec07991191e2a36dc19e82dd05960b7c8908c1f221f443c74248918e2e1b9c13c88911d0a41569ba9054a2572a0c1b851219b6e0cec17882fd029e44841648e31163a37d2890ce3d1b8e384472088ef1bfd3c566db825504a63c5460f82631c9a3b4a78acdb70676053c78a51199b6e2e04889910122323bcc12a8e16a233218c88c92010592389a88ccdb704aa3c0c78451139b6e1e3c6958863221f3c0c40e5101873636dc07191011bca441470c8e1f16c637642c2841f0ab607dc5d8510584aa393477a510190c636dc07192011e2a43bc1648e3121e7107c5014f1584aa43bc72682c91e2943be1648dfea1bf401c7fe8b1d1ec1435601590c58a7e4e32719c5270a6218fa6fbcdf7163a38ca861d38d1c0d2e0686190c51b6e3cf45c08f24a18b4314869cdb721a6359c78583df1abd359e1e983d51acd434e7998d63218f0f6479150c59b6e09261248263151e0f4c6be50c3840e430c1318a8f07a636ac12882552179430e12490c11b734f1c6dc902f07be365a6dcc3d307aa36e2860c20704aa43048618d4307a634ea861c3df07aa38a2860cf3327e234fa85fc24904c636ac1e98a8e84930f3c9d082490a52456285ec263151e0f4c70350a7a9220cf2603c0e31ac6357c6b08b1d1aad032e6bb841f1ae9003e20f82f1180e11143f287c90f3a42c41d980cb184e145c76e83ef24e61d74007833f052e3bba0d1c41f088a068c6134d719ae2365c58e8d9c87d711140d183eaa13f02e41b8509d800a0a5a84bd0890675355e07b8d569adb03dc6b64b1d88a6107c58e50658b124192846c37506e20b2c67f50658126107c95a8452a0ab4e847e1d089198d) (q (ReplayFast.packedGroup 6 0x50cc5bc801b295e3d92057c005001e36e48c9915f001217dc2e786ff0de209e413b85e301c602bc2b294af00361944a198b671b5643bc6f4802b0e6e0d5414c82a706ea432429e938c815f0e6c6dc80af02a22d9c02990ef1bd23b2c76e802b29a22de4600873d0a82120c84884591e824bbc07f92af05e23cb408381051dde420c73641519b7202bc3c794330eee0234877874b049102be82c8dab0f1e2eca007c005001217dc13b85e301c6003c6db8151151e50cc00d94af045614fc0578ddb1be231ac69d40af8a7e09546af80af1d8508ae71482551e1505462f1827704f200242fb80051b6e003c8c9915f0dfe1bc407181510aca52bc009801b0ca250cc5b38d750e6e0d5414c87dd20fa43120a8c39b0bc609dc0028db7001e038c0a8878f16ce098c6ba87350ab6431495e902b1ba641f44158dd50f9242445fb837b25de17e424182f11b5a37842fe86011bd6420c6eb415182a22d8c14b822b08022c746ee8d2f1a7910066ef8d2f1a7d08ae6e98d2f1a65054612a8d42815f00ac5bc400fa182434a002c0090bee173c37f82770bc6038c07d80f3120200146db822b001e40bc7158f651e1a2a3c2ae85430066080ca198577003620cc41a93f30e9e1e0c7e6873305760ad474d8a2d1fe5003e00485f7015e003c37b868b10d61bdc3458c791b6e34a4636400f800a36dc0578dab04ee00242fb822b1202178c0078b6302a1003e13b80090bee24040028db7045602bc6d5839b0de209e40078ecb1dba07e402c808f0ede0cf415980cd05be0b7416586411e8239b477785ff0062040c39884010f4608dc47a476f9b6e09e4695886312ee491c51d400f9b56178c2a1824f001e3d2a057c277001217dc2e78005045636dc48085d10dee09e42f180e304061e3ca19808d04922ecc2ad876f0cce29146608ccb06ea060c3a580af1bf22c7471a474b9d962c7478c40af8a8600cc2b9874b015d1dbe13b80090bee0014115876f04ee00242fb878f0dfe001411582790bc6491c4a1476f84ee507c3c7820304f200f448085d10dee178c07190df10c6502c85082a707424552124c39b1c7e3c9482c8f6f03ee150c01993f300b24adc7eb882b106a4244392878315d20a2c399422b9b6e42fa0a8cdf9001f4adc415909115d20bc4742400584ee00242fb890101e603ec2e885cf0dfe1bdc13c85e3000a36dc0078a8f04061e3ca1980a103b205443338d2916da33042a8814f0a7617e41158255089e389a115cf0b1d863c1429f81f90aba0e7461b415181e600242fb86ff01f600146db8a8f04ee3ccc2e7800f0ba21bdc13c85e302a2491c6e141518456054470b422b8f1e038c7818151a7e6502c4314005a48e092413b80090bee240407980fb0b9e1bfc37886f704f2178c11586671b6e1a2c007800504c635d429f855b0ae620ac3e4815117020db49a98b9506ea1dbc1a48dd30c36154c39782fb27752e062ad839b05be0b741658c0d04a22fdc67d8dea82a31bdc34586ff0de209541298ebf0e5e120c5c0836d26a60dd43b783490c36154c17d815097031a2c435c2df0d05001601e8db70cce09dc48080f301f617442e786ff0dee09e42f180e304061e3ca19941f011a0084050833f03b22db46608ce90aa20bc417d81390a7617e41ba8183000a2d8c14b855b0ae620ac41990910fda21ac222841f1bba371470782bb1a0921ae5748df2852f37dc71e400584aa34dc29f855b0ae620ac419879d0e9e02bc0028031052e396a115c39b04ee00242fb890101e603ec88582790bc6038c5c08db719c6098c115833d05ba0acc16f82cb1aea156c4358c0d04a237ac6eb8dbd0bfe2fdc4269325103930366ea8dbf1c124af48e08c0c90d736dc37f825504a63c5476f8ecd1cb2040c2ff803108122a240c3886b09024b226bacd7d1acf094412a8e06845736dc1154ce381e603ec37f80e30f1e50cc88080a1067a3c540ec833b05f60b7c16e9120849346a413b80090bee173c06690e90ba21bdc88582790bc609243458a45066a31b640e9201089d2e56128854704aa381c6f6855b0ae620ac8488ae905e20cd2522c6f7040627cc3414249819a43a40078901067a44043c7822b9a56218c4bb8a3a801f0f3c124825104aa4e8c85e400984f209dc2f186e70dca1bb43898717001203dc522800f04562e540208f0c972b365c8178db901f203c4071802f0a862de47b282011ace2da40218c1f053d08ae0078ff3063e08ac3aecdb71e1908ae6cb902f1b7203e407880e3005e150c5bc8f65008608ac14f8b6919c60c0c8448355213d08ae8e692730a5e1d72007cdb901c6003c1158db718da356479280e31b6e35645ca4c6d81c641647dc840d182b068c81f4b959dba10341f5c1a31e3108ae0078db901c6369c6bf840d00db068c6ce400f9b7203e407880e3040602643c791cd24e630542bf852f0a6a31b40298b950086425c5b48177004e1054036822b07d63564792800f1e310fae82c903f20ee107c1f584bb279e419a5cad1cd0a5e305493980991b72038c0218b9510c63c0480d8d598a8634ba636d273239a14bc04c820301f203c40218c6d1b222e54431429f81c6065c1ba829f0566012c3934a4584ee1c7400480f714892ec60719171176235c4731853f005a4e325d8c2510a8e34bc0178f9d07d23e92444c8891ab1032e1cd8d770196) (ReplayFast.packedGroup 6 0x3c38b85f714c217442e790ff00d2032c002897504f209240c9819705ed064e0c9829f06d90bde13c800504ee25d4065800900d2003c38b90ff0bee173c2e88a6104920dd414fc68305be2822124c0c3019a1cdc0c981c706920c4c63c868a83271bc407c8b6900aa0d541e68205029e3302039c02f00e501b60d08ced06e901a637686ff0bed003e13c800f067a0cec0368009019609dc00289752922331c03488e30bee1b94389871d113635a20afc55d215e4bba007cdb7001e0f3c036800901ee032c13b800512ea09e42f180e302be09244318977062201a447185f70e3a0b246da90711e6a064c7ba424994623c0462f901b032700bc2a18b7882bf002413b800512ea032c13c815f063e218ca34831082bf002407b8277000a25d400783cf00da178c0718a31066614fc62f8b79005e491c6728efa801f36dc002824900d2032c13b897504f2003c663833a801f092400f801b002601b400480f7019609dc00289750bc6038c8d28ce11462003c7808f61200e064c80d400f801203dc0368249003e09dc00289750026032c00d91a519c228c413c85e301c60ccc29f8f9907be27f448889e1139a0794386838d0282193c3df800f0eca1eb4254815f05ee00b45bc4249819609dc002897504f2092419d8cc704f2092419d806d001200140a788e3079617dc29986e50e2635a2124c0090492103442f41938a8600bc0c94249801203dc13b800512ea4bdc1e385f712ee1c7467081fb895252dc4fc406d801203e40788277000a4a0c0368069183d01b613b80092506080c04c91cd0a5e03c48f28005079a01b407c8c1e80db010c0a64009800a002438b90ff0bee092400487170bee43fc333806d04ee00144ba85e301c6457c0fd8db704c636ac5b383df0a2220cc3a2829f00a2319c765429fa9a201d40178de883f7173c10194330036510c97b81fb187109262e885cf0e2e09dc4ba827901f6018453c944300fe219461c82490a5a2af414bc2df18f1092637f8ce9105a3302115c2db0679054616890e8801336dc036827900120cec19e82f102a236ac477881c82a309e4004833b019609dc002897502a2457c66340938a86520a004c0cb04ee00144ba809312ee0c4403488e30bee1c7451d80cb04ee00144ba8093062200248af409380da09dc002897504f2178c0718e8319c23c047b08e211bca406c2a1803302a2024c0c9c3df16f1032e373931080db36dc13b800512ea01b437b86e90b9e17440c980cb045634a440e8a090d06154416f8c79157a113a115d15f0dee08aa065c19322be01b42e985cf0dd21bdc0028277040650cc00d92f72886032c34181fb8aa22b12065c19304ee01b42e793fb01fa07c4002941f22be1bdc4ba827901960cec0fd419380da00141f18a7880db17dc373871700da457c0c9822b84ee00144ba8279198e3a0a0c9c06d22be17dc38b87130dda1b9c13b800512ea09e40c98277000a17dc37387170e3a01b48af8975062207ee6708ce51609064e689949c80db01b42fb800502a20f8c01e889082a30014004c3e3001101b603681511a6a098c1ef8d7482a3457c1e785f70e3a1c5c3738277000a25d413c878f10be34840658ce10676523c58240cb86222b54189409384f2338419d8d3880db0f3c0028061009700f40434009800a09dc3c7885f271214bc9d1400584ee178c00485f7000a03dc0498db900da40bc6cb875d2046038c017854316f23d94a57804b00ea1d04057c7e9089101b66db800501ee024c6dc80090bee09dc53085e301c61034057806d019635641f58f248197305482c406d80da369a057c0e31dba3ec46ac8fb8812736dc00485f704ee001453080f901e203dc2e886ff0de2442c13c85e301c61bcc0578f8d14e6032c1008565295e0bc40a580130096006c49881511e0e3b440fd8d110e6e0cfc1a4817f1dc6164c782839d012608ac14b879d213a0d24771833f01f203c43ce87250522040c15981931cbd08ae2fc85ff22aa15447874151840214fc0718251005e01d414f87410d5610348738c2d1f21032e00485f704ee001453080af14e614fc07b8f8d0de603e407886ff0bc6038c0658ec316f200b46a98e5e819714fc128802f16f23d12057c00501ee00242fb827714c21bcc07c80f10ba21bfc37b910b04f2178c071815104021594a57814b0036007449880af0a7e156c0658d59081a344439b834902fe502c1158ba51da63b9412482978fca1122124c55b07361f245fb837b0bf21804241846d1e2508ae0718d590ab60e6c76a8ee70456038c6ac90ad0a7e20dc2d386ab176108ae3e48bf706f617e4300848308da3c72065c2010dfe038c7c78d110e6e05fc2c9888903ee032a057c5e304ee09e488580090bee001407b81510dfe03e4a578931003615940a58a610de603c42e880e318c235c40578251005e10341f48f9c815f080437f80e3015e34442c9817f0e6d054653086f301f203c437f80e302a214fc2ad840d045635641248b79256e00b4415909125de0bc414b8ba51aa6398214bcd1d1cc60b7463c42499ab23b1c5d28ec48457038c7c7822b180e07e4065c251019508ae6ab82511ad9054653086f301c631846b88ec9081a02bc1288b1d1f3902be5d08f16801f105492540059b6e00140078db9001217dc13b85e301c602bc8178e2b1b2e3c34547802b0a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc231ac6352885319e60d830105fe0764610827098cb37fc4d34c618bea16ec1e34c5fa1f21b5262cc719082a143261fc5e916391fbe0d087ee8a5b196c2964197833e065c0ec472d8e5a25d261bc383115e4812616c6f71a0526e64e389b90642242260ac027115f044445746ed8df61bb43454c138cb61a0a18bc90b062e243a607c6c70a0930364df83271221301e74a8eff05763f1a35ec54b0b161af42e04b25964a2c7a5ffc2270ac10456814860900130454088800905552fde432844e93a70c644e94bf193562ed69cc89048d0b1c4434244cf9536133a2cbc5970b261a625d9d44912a908f62c3823c97632a44a6788d4974b4e6c48249bd9756150c9804325864a26f4194940e937b26f44f74ba1997e0cd25ccc6bf15d92e5634c8cb69703426c56a4a8d89422a325b8d39f06692db62cc859518892d7e34c8334968b1c445ff4b3f8706334a1e6c3f707992cb668682ee964b25542508b2e95fb46041b84aed8dde1b9434146158dee1bc430a8a4a955b25fc55689928eef07cc04087770a751fa638887e895c314ac2e04ad59442329c5014ac5949610d235bc1dd0246137435b470da222141a287c70d0a1d2af663188ee8cbf0c3432f863e9577005c89a4aa399ee2a860668c1a94fb372c0188de294f320a45da48a5839e229451f40c58a7e0312287c3290a1d06c626b81b08cf7079433d4a7387b235620b0c32702c129be0028c0e8923151c2484a5398fe07ca522c609187d13a638a84e8947f33e400281f28a0f08742834a39800a09ea33dc49f0cf528c62568b3e8d8b09543624a2da3f648ba4c4d09b12e925267d690271ee6412c832903892872c94926411b8c12046a49bc9eb13860c8c48d49318a5e006c86b492d941e2794194891491eb27ac511832912351b8638286e091df47ec8d248bd947e304a27cc4f9117322e44998317126d22e618e832314f91a1e4f98686915f04540ec48a1863e224244ad209156122264ac893f12761a4c4444891944a246c50589eb282625a2444c709117121f638491c510ad21ae3058b4490bf053424b482d917a114208dc60702351fa6a5e8d090d7a11423f2c93121ad1eb61ba8a5306d9186e1ba836d26ca0bec30d47a783d203cc03e807f16e104c60978131004d1e26386870914dd1dde02f85608edf07a406180fc8ebb1c341c5474b90fa0dd2106c03304191cd64cf89ab120a26943d389a28e6305bc8954005800a491c4d346ff8aba30f22e7c5cf0ba233a46504507834e141a320c6411256050451c4649873a2bf20ccc1990c920762379ccdd11b91b2e0b781d9027e1902354c1e50f111a7e69489a68c9304fc32446618146009a324ca410c83058c49542a78e121acc8d89224800b36dc00242a185420a9c19a45b9877a0efc34f45b382f213322b2c1c7014e422229ec329144514ce2dc85b30bea52f45ff86bd074914b61c19089004e076408a83128a030424913406988b201a21f5c5bb0b6a0b7c684400fa3261b2a002c00f07d600142da8d2911362dd2034c93700d22a8a236caa104f205044a444598282058a1f5c005001e491c2dd85b50b7a0fac38b889b1a110fae16f926110ed0c7e48d89eb063a273a124c0a30492009a13cc163129109de0848134823f154c5cc40ed84ee03b408f42779646140458b41fb9f46093c790418b93d6288c4ed892d12d1003e00281fb001e062c1f58279067a0b7400285bb0b6a16f41c1859f082e104c2f9915f232609dc2fa889b18c60c7c2288cc70a6215ac23683e508b1140626d80ed131111666ca845888db0f94a1f44598d1e11641ae86a726922aec5768ae1236d1166354837087d700142dd85b50b7a0e0c13c845918c610041f58c83074a0d2c888837106da0b4c65d445984020814632830b06e2030c8af43eb8a7610041f58c82880351a48af43eb91fe0fa6153836c87a336544fc418b800a062c0fdc4132495062e00285bd0b7617cc2fa800f082e43840fd83c704f20cec67085e301c633940c543c78dd618fa0fdc00f04f2338419d81fa83170f3c1f28d8d202a404477d90870a8200bc5bc8f5a819f0f441ed8ff0801f00142058277031600142fa820100be08a407980f701f617cc13c80cf007a003a0c5c0050816062a18fcc631db2140419e837105ba1b2a0c5c0050b7616d407980f701f617d42f9827904ee01bc067803d03160c7c6318fc283170e3400284132496226c0c5438d807a19220c5cce104f20cec0028413249609dc2f985f501f603dc07980cf242e178c071818b078e0f3c164838c878f001413c85f30bea09dc07d80f701e6033c19d818b19c2104c925921701c60f1c2528fed16be40421e5cf87165a3bea1e3cce104f20cec00282770be617d407d80f701e6033c90b85e301c6491c0c584a5071b3fdc7f68f87034640020c5c5bb0b7a0e3400983c719f219742808493031622bc1b643c78cc215b21c6c14d2806531432e8cf8819f00142dd85b50b7a005400d80210046064c93f8d1919e2033c2288c6318b22cd43308cf886f714ec3308c9286673eb4a328e46863f081444682f711ba21ec5f888a119322252007c383001e009c844824903b10bde446887b0652228214fcb2705dd09260b7817706e1064e053816f02f60dc2034c14302c5003e1c185f50be616cc66a400987020762002c00904ee) (ReplayFast.packedGroup 6 0x1a6034838d02fa001413d81b116a505f60348b5302fa09f2124cf351d660aec7ef417d80d20e342a886810cfe096c2d4817d16da09a45df856d171905f60348551050a096c2d480f304921b5413886f10bba4474660940902fa33a41b6424980d219fc340838d0aa20a1412d85a900fa0874a5588d704920cd4281864684930b7c03441b18cfe00f42a88081036218cc3048b708363020402f8abb01b607cc88e8c4504e216643bb40eb806e2df44d6406981d6092406581b1067601a402b81f3007a0204844805f198d0926034838d0362092407543018a86157428e42498bea17cc19d805703e616ec2da8a3918c62cfc905824904f3017c01e8080849309c42b688a4836301a40f982850e2e0e8498985b51a1106be5a188fb087a2c32075c28500d3001407980fb00fa01fc03480eb067a0cd4694889b0492196c0d790fb036109260528bbf0a5906be64181ae836303dc07980fb00fe1d0c03e830106dd06be576819986aa2f3433040eb871a03ac19d92010c3601a407581b100fe01f407b831503320d7c88f881d0e690666002827d04b616a419d82dd059603ec07980f7062a01bc0d7835d197a511c88f881d033106c6165800504fa0cec03f807d01f603cc13c81af10060b22075c2dd00d201fc03e80fb01ee00141c6827d04b616a4075865900f2500c0e380a5049206c4180c4091979092632c80cd0e221a5c22841b195da341a075c00504fa096c2d49221065e0b7403f807d01f603cc07b81b106ba1e9c65e84ed223e2cd407541b1800a09f4197807f00fa03ec07981b106be0334388911f04e22e6428241b184b616a4910832f04920dc40ec811f166a044c204923f26ba03ae5f4840680d301fc07980f7000a01a419e83351a52226c13e80eb0cb643ea075c7ad06da31fc2b24069871a001418a82dd00d20cec0758cef06ba0da412d92010b520c043d3813f00fe01f407b80fb197a03cc26a800500de511c276819903622d045978b1f12aa19ec56541b187122b345618ac715922aa4567864d03622b8a1c4c70f07110c0619d920104f3511c16440eb80d20cec165861b00fe01f407d80f3000a0e34075827d035e09e4180438b9e4638f412a9058860303dc8d48c6484f348048d482c881d701a419d82cb01e601fc03e80fb000a09f40d7861b01ee03ac26a841a81d703dc30d800501e60e34034833b240246a4164807d00fe03341c586ab04fa096c2d482dd056603ec071831501d6076418090890d8602347238f31025241b2075d20105922efc13e825b0b520f3c0378d19014215fc0138c3f0226332c561827901d62c421c5c00504fa096c2d4833b01f603cc07b856504e207645728c6d083506be12d85a9196e0dc4398823f212e07620adc4ad122d01a616e80f300fe01f407d80f7000a0c54694806919de0d741b4825b0b5205bc65e815b0cb2439405382310d061c0c26a84ed035d0e261c581630f7a25644aa893b10862b8a0d7c1af071629045648acb15522b3c8cf908515c506be3dd87bd0f6a210c0d7838908da2ad48cf8b3688db1694571889487132adc8cf8b3a835f298c8cf8a3c82b701a416e80f701f60014677825b0b521e9c1b4835d065e34a4079838d0c360c5459a941b022619041188bbf24164bec07d80f30f4e506c089807f00fa03dc09f83cf00de335465e84d5000a038c0ad8c3f07122b0c54b8ac9158e06bc5544389997a1354365846d02c60e244ac893b04aa2d320adc9a7164a323c387933d0f7e1eec3de87650f6a210c557815b03ca25644a885a52411056e0ad89590b4a22220adc15b094211fc5998b1916511d3613189a68c8301bc227881d0c822902034c07f000a0e343a6820304fa01a432c9403047e43ec1b840698e9a0014694832f05ba03cc1c6861b00fe01f407d80f701c60c5413e8269177e08c410182b3079e106c1d08aed0ac2334c08f811309a613dc355835f172215fc66a934900de113c61f806919962b0a669c23104060d340bc8cd299ab113c6324aaf955e467c58b4cd3a69201bc227806913d5332e1c4918b20ea3acc23c906087133ca473384791e6d01a61c487bb00d21ed468a474d9a5203cc03f80f70e9a071c0538ccb11360532665c74d038e34a419780f30c3603ec07b811f004a044c20d83a1174e2bb42ce84d31a121c4427b474d81f603cc0ec807f00fa1d341008ae521f61cc23a6c00501e62e9c3a64c3f9c96392461f8e3098cf394c7734c3f9c4e30fc6fa4c218a9241ea5f4c52f225e1b5230dc07f00fa03ec07b8005071a308413e825b0b52186c5df859104d2319c5f4833c98d70d3c1b64c67800a09f412d85a918cd186e610800504fa096c2d487a700fa01fc002827d04b616a40b780fb01e603dc6358335028e0bf413886f10c3604e4a4a4c6b84b616a403f807d01f603dc633c2dd082632f2610c07f01f603cc002838d04fa096c2d48c6b177e16441348be91842076412d85a90676425c633823f06e132de12d85a906e21cc41aa81d90de20bf41384c6b800a09f412d85a900fe01f407d80f301ee32dc19d833d0a9a102c537856518d532de002827d04b616a45d38aed04e22b9487d87311a0d2fa62b0854d17d1140e5ff8502994f238c2fb4c9984f645dc1424c93800a09f2641c2fb0692076263fc23f211131b6361873098d7076412d85a918ce)) (q (ReplayFast.packedGroup 6 0x7cc08b93270b9e195432b8888818f36dc06340ed81da2442063c0050646045c0638931025e20742f985f506420f041e886ff28210f461918117018e24c4097881d0be617d4190885113f10f066c694b72002387407488c4864300140f983e50a9a25d44ac91670816426a097c117018e24c4097832104f609ac20b80050646045c5bb941110c6513c11285d5038645dc6ca8713232a24dc202814f0eed0c8609780c7064609d44ba83d0825f105c0638117025e09ec1358931000a07cc19181c316ee218ca2782250086216437c81d913124222123cf1f209e09447d0412f84ea25d41f240c78bc60c8c08b80c7025e0c8413d825b048e52dc43189770baa36542bf827107821b9c188830d26360a6413e43c18baa15fc1388977000a07cc1e0854d0b22318c205831121364c6a123d411048d0c8615983630642214613a871f07820d5c8dd86ff891e183678f8e39049e3e82247c48f275e093c6bd83df1f5d123ea338e48878300146ff90ff08750c8600285e3118a258c0558e491bc637d437f8d40825f031c191812f04f6105c021832081bf037c13843218baa096c2f180cb048e50444318d950afe23bc04c8270848f363477d8f5b296e40442a193ac825f031c00283230386045c38f83632676105c9d590ff18d20f42076c9cd064227f2063c11705660c8c4df88f5022e031c19182b3137e0f9412383650a9a17cc38f8363079e00140f985e303860acc1d1841308163184097829f01da123c29883c102f213348a38dad05dd123e00281f310d628fa14fd06f20d636c47988f730aba19cc0e9412f8b6a1c7c1b1800503e60ef44168a3f0dde183414f8462818f0c8c08b82b3137e010c063827b10c617542eb80db04e2026420b80cb11dd031e02183cf000a07cc19181c3022e1c7c1b184172676022c063841507ca17dc653812f0726246ca1d881317c2123c1288fab1cf63ebc6bd8fad08ee21422bfc977039e43e43318310848f0c8c40e85e3022e09d41b18357048e091448d857f002a008409a8c8110261b145f049bf879e178c6c68efb1eb6404437fc5430dfe47524ddc4531fed24c6132827b06ae091c49882449313006c1f288e3179125661f283bd210e2f3c86c43238646339233dc26504f60d5c939412f807e134c09780bd004d0c8e191867a92a3125c16447fb84ca1fea49dc013169124de10082d3007e042486c8bc9004d235e631830c914b0d5c139927291474f7c0c0489584f60a14069827090fb37ac5ea8ede909f488413f4777832e2cb23b0c1a10ea70e1426946ed834200fc04583850dd90ac645782b08deb0684269c03f109e04d407880f90211042e96a81350216134a376c0f901e228da317c363050a09ec069876e8c5336dc20b8813049e320228ac62f0a2a18a235cc98922cd19ee33d8ce4884f52ec85984268cf719ec08b8689089e1964345871b080a0c7a0c8c5a50e0e064233dc1170d12185c31c844f0cb21a2c38d8a211236282c51289eb0b4a0794a2287bd10fa210c68786b909ba0d744b44117822e246a0bfcc7b1c45045e08b817f0c370c9c4e1417f82fe288a08bc1170cf6363400290011196270c0748e1d141604943e88e90822f045c4d3446781e2119a08bc117138508561ad89ba822f05fc30d89c30cf61bd40bf827b01de085477d81c31446246c51089eb0dda1c2c3ae81e50f7e216c60489cf022e28543328977177e09b47c38c1b04a2404a08bc8a3058e045a37ac67b02fe270c48d86ed06ce25a409081371d211bb651089c31a02289480a85a511ce404a33dc17f19c90f761ee891f0636242a1eec32713a505fe4d389c307ba1bd4993865b02fe19ec993865b0caa178c3448753079e40446c68efb0a861bb413d825b275a47847ad46ed9df61c5c3768a090d121d843bb4889947e31ba3bbc0ef0c8d1bd64e1911514121ddc37a8cbf0cf70c5c1c3867a8deb1ddc49b86890dda282438d86eb0de919ee33d891a8eef05fc34487530dda44545048efb0eee1c4454a8cbf0cae1d8413d825b0b5227cc13d828501a61d4c77d86cd202609447c382410ede0daa3b0c367026e3a44549835b0ec11dde3bb827b050a034c3d3c76f06e91dde34480ef0dda282438d86eb0c8d05fe4e189a702fe0c8e629844e82ff1e9c0bf87770646246a3d3c71117ed05fe48d87770d1244540bf44cf8b4a2842153c36f25c105fe30b8a2113d628942d281e5288a0a9c3de8d0f0d22210c50d915702fe135426747778e362fda18bc9cb062d1cd604c86cb84d250ca34bcf85200e094477b4641a0120af477b45998b3226fa1eec3dd0c8227e41ee84a9296d1a068669087092612542b493bc87bb27e434094b70d021a5c1f083dd20091a5e6c783db1b150e161bf83848cf70c6433d89ea8d03270c48d8319064619ee3e589ce86470c8c4f54661981a27f2320c9c30c37246c1938a228b33244418c89cc8a3b034c9fd4505915e0aba281cba5133111b6525842e80d34edc0344283a4420a0a034c069070b0e1413dcc9304f509f688f909a80d301a404480fb1c024e8455c803d22b2009c294855308da0cec9ba8089000a09f40798ab920aa34648df446d80d2022407d93a11572380401e80270aa645642a8852926ea001413e80f3174e346413843898d3a32fa1b7c53515c106c67ea82bb1e4505f65d981211559) (ReplayFast.packedGroup 6 0x3082272c18709c924fe791905904a23e92277c4ef127e078c46c4b5784a2382249fc4ef127d2d269008ca28a13142487e944706e92b2e1db846c928f23644a38aca83b7076c0d4934895af377c72082c71b8d0e061c08ad68267065409948e38dee2374189814b11c52d0e1c88068968306bc30e80c88f67056c3d9495992b2289259dca3700f12cce32d8ab6947f1b9c51f44a3a19a128a597ce3325222dca58fc30303b12b161388b5713592afe55f80c887730ee45624b0d820a11dc6144af78a862f02572c543289615e209ac56516b9038659380e102691d66383875889431284a2945958bba2ffa08bc0bd2309035e06b811684df1654137489f83e6001444f41938036064a570c201178d118e2958462959f120463843fb88ea0fea3acc43d0eb1116618e845892a70c544a945c58b8a171c40f40c981922392566d1bb06b6446a564c5df077623ea563cff91fde3e248328f5c87770eec52b418594ce06144674a37838e073c51b4abf917e13740d744799b9a394423c8e4295731b2c2284ab78aca0c3a55ac15702b23532557d43d08ca11ac46e826b022509be13793fa8df71b9c37d4aada8aa2aa6a2b84a18cea19dc82d449fa032403c338901682b7056c50c84a1123d056e24f815a952f0ee42ed842e952703a4478417182e2029a542c61302322a4a46ac8d51509021602f808492ab426c4ba895495270364525878a95232a4401880351bbd2a4673180331b8d2a36757906f08f2417a0a4c65d02912a2e0878af694f7412c82884752085298e0ce81950aa5295e06c843491ab2a4421f88d487030e0415448fb804e036467547158e2a454a2c6c58d280d23c647288fb09ae23c22f7c70b0bdd0f1e39183c692ab10c421780dd295d251e21e8abe917722ec4a3843d12a917862f0845081b3036465a4a5394f6145251fc6e90ad928f632792de8bc3141c2f04a37814e0532503c671294d06d62ae81b486a707641a9850493f7422418949f38be22d1a386c70d21ad274e3058dac9397507492049938dce264a4dfc9cf123628844f581411711264e37786f7105922fe4c988bf087a261237dc6ef0dee1bec416400980120ab206fd221210e037a196c32d00d124ce5458a8d126526e62c287e493134d0c000482380a21574411495989ba25a249cc6750cee3952453c09d114d24de1288e7892174ccc3be40b7802e02da462c3490615229614e88d69147273c4e18319123514ce1c2853291131c5c00281f30c6218dc8b241b78e1206da2e7c00503e6173c637486b8b0e1f92329c6531a4910ee21d89f88acb073c2b2485181d22302411d1250aed204e58183168fcb151c95882108f67281c48a84a7141d1956305846487bb0f744dc4317862e497a070c0e1021110666c581551d190cae19587b3041d024e32a809321fa106413d86410fca0a12284c7150da214223f2c41329bd1dde4fd85a513fd1bfe4fa8911095a27f237cc5070fc919eea138e1e8cab106404990fd04f615fc142864183e251da317d4710785106604990fd04f618bc14294df083215fa317c0930c5310541e143c5a98e0f12306c27b0aff1c748bb4567a9be0a12247c6411f8110164e78a230636270a1e5c71f21fd0f062a892908647408424290448643089413d429f8b0e1b12123c39519e21142121c2d326a104be79b8f3108ea3ca208bc24304e1024e04989a6818f17a428840938126031c19181171b6e04bc2a686890c72105c88d83cb05d6246c3148bda825f36dc04980c70646045c3448639025e2c1440e893105aa0bac5818d491216247449085a51eea0bcc7ef412f8126045c3448db715b22824123840d212a2fec1f28ca5022e024c34483231b6e18e412380c715b2425431782d5064204bc58188a5063d070e9108ad481270c8c0e18093053e0f3c2058ca91b290a7e19183c11b6e045c04989310796070c2a680c7080a29bc100840b17f6464c2bf827b10c65044069822507460f9405380271272459a049c3231b6e070c2a683c1018e045c159840501c629bc049889514a60d941b193e10816104c52b9193091e208c8ec92d325ae0a7a049c54d1b6e0acc101859122360d9436086c9167e218c6c690111eb652dc0498efa880b15346db828506ca102c88d860d170209fa1e2c977078a4c6c2b383108783105c0e1cdb706460f0458288f5080a0c8c1e0881d0386045c13981ef06ae457c39c440586460f0408b881d018e09fc1428357223e2e046ff43c18646070c08b8321048e03e40218405040224c41e0857f04f6218ca08826d044a0f9437c9167081a2fea2bfc27312ea3582202c11706460c8412380430386101413d886304b625dc2eb85a90176030c206841528d223bc5b488ff06161bbc14c88a2880b045c191824704e60d941b1835724e60f0409789f887830f04202825128fd10166bd8faf07be3e821e0d3af1e3d04be12380e30646031c0e1811705660f3c2698a21025e41c46da8f3501263dd2097c5a5025e204c49042478646031c08b827f078224c4206909b15aa091a1e0c0c704fe096c08b832305661014a3e840d21362b5478f8da11ed2413401783c1041d10168388db51eea3cd41e8d1d507834ba497c43218566363477d901120262ddc8ea867b0ef63d6c395855d25d64002097c2511e8e52046bd40df8bbe037a063c0c7000a))) (q (q (ReplayFast.packedGroup 6 0x5167ec8fe50bd20732041c3df00a2150c915855d23aa0b5c0e987790ef60554848872b241e15dc962864f0bd61eaa014c1331fca3f6401483d329b23f3a014cdb71de2020c0198e15039a36dc778808300663854014813301363d447f2855d0a863f642f4857710561f249e18fcf08a610347e840838266026c7a88fe50aba36dc77885431fb2020c70a81451fce17a42bb88350f061ccc5a181e2828b020c20b8e14810736dc7788fe501363d442ae81330a8605142bb882b106a1f243c1803d0e660acc5a18fcb170a3a1c62e857d01063f6c1f18fcf097e3f820a2cfd91fca17a47f3814508163f420a2cfe51fb217a47f38b431f9636dc778814501360acc2f1813303e615340ff9307049e3dfc2c8911b11ae2d141ee41ff9fb2026c7a887790f92114c94b8fce828b2d0c7e5809b1ea23f942ae8db71de2308c60e413381363d447f28db71de23f6419c8fcf07a604cc0a287330ef21dec3e4872b08a64af47e8840b1fcd05160a28db703fe3bc2099c1451b6e3bc409981ff806603dc70a4133856605147f28fd906723f3c1e9809b1ea201640718db71de2150c63980f301ee03ec70a8b431f960b046388e8708a600e4455810902663f440d281ad1efe07fc0528774828b3f947ec83391f9e0f4c04d8f5100b2038c2ae8db71de2150c6c4823b005e01d4a418b7918021cf43a385eb212220d490792ed028a0c6c17a43399fb23f9419c83df071a362219cc0e3067208ec7f0433981363d447f2855d1b6e3bc42a18fd900c24a5c1f185270a9a0f247f3841d0bd215dca6d84448477038c04d8f511fca15746db8ef10a863624017805100ea520c39e87470566424441a920f0af21f1c178866706723f2a0f1c2b31b6e3bc47e586d70fa23a1a04dcfe515ca024c1a682651efe36dc7788bad1c2a026c12881cd882e3f9a04dcbad1b6e3bc45728d89005e150c1a682651efe096c9bd87790f021dec85587c90e8a1cac424809b1f9e07349e6834f25e64afc0f18424813736dc7788ae51b120d341328f7f04b64dec3bc90ab10923f446498bad1c2a026c2a1826b18e615ac9c984111fce161c11d800b17c6294407185211d0e05547f04bad9b6e3bc45728d890a860d341328f7f049e30243c0874f18fd2b9602f8db71de2150c1a682651efe096c5a18fcb175a021c1e78ae505662df470a8c81049e30243bc877b21561cac11d8517176a15e2572c05f069a09947bf8b431b6e3bc47e58bad010e0f3c2a1825b16fa3854640824f18121de4855823b0a2e2b94611c6771fc12eb67e58db71de200dc01c8e151d0e0bbc1278c22839b150c9bd83d903991bd62a181cd02c90d3e2a183d900a62f8a1a6cc8f069e362492a827b069a21e45f88b431f950d3e7f28db71de225d47e7834d26f64f343bd80e317590d3613d86f51c2a36dc7788c73049e328c7bf834d069e0e4c1ca86f8991f36dc6478ca597020bba647c2b30dea38546408fe51b6e3bc46478d8922a209ec071835719460832647c2b31fca36dc7788ca501c6323a652c2b31fca36dc77891d50ef62eb63958bac991f445c6474c7f9b6e3bc40198c7f2531328e6db8ef104aa093c7f391bb1efd2eb67f28db71de2150c4ba8fcf04fe0f645d646858cb61a12649c3df1fb11bd65c08fcb1fca36dc7788b7d1b12150c63989751f9e0f64029922b0dea3a1a647c9751f9d134e0d08c7309a51b6e19786da990302440478fd1132e3dfa63fc0e91fb131767e582b3003a004c6398ef105823a1c867813318b915d670186c50ef6145c2ba4c7b8a7e15dc8d680f498e315743e987c90e761e0c4158223041e0c6c5d5424d92ee25d4126449b89360b22636c0d922fd314e19e8c5298d344ec24b4c6586be0cf2630c4a901dd314e19282c901dd1b4e297852923be1b4a61fd11d050130a6019928918112ece1cb81d891e70d5c0c0424b91e619dc33a8f3e82e707240b9824a96731e1491f9206965b0f7c9d644c1a4165282216cb2d085912360b584c0886b0014044412d8bfe040c096442d876e1234216843493e70ca44f94b2d876e1ba437b93a8960f28843858a22957348d49ca4aa584aa3bda54fd20b15712a761778b2d1671204e40983248dab2ea436a8a7494a736fc6e782511b791e8658393728d0f1c4467a85b70d0d0c7600293d7000a2ecc18e8aa5153e2a72313ca53162915be2a287a10f461e748738525109a169c2b7862698430e4474c49bf863e26fa4acc959141530360448092981300cc8404be3805e2f8a5ffc4db236d2fde03a912325d92f8606184d286a341f41a88ebd04aa39ba0bec00502f90d465b18e571caa37ec1a88d4697b73dbc6d394831e4920b636486c10b6e20b25ead3e10a9a14dc88d86a0979f3c9c82e82551c810d462f48b7885f70bec1a881d8979b09547b74bc986ce09ea5e3c46f08f64122125c24b04e1258e4b1816913b12e9e3448a950c8d09f613e80de974b3ea41288f269733154449345e18d921b0460d826d0bc11d6e293875a953309b4659435181420d4498b85048ee72a643b944cb858a4a921b9c25b0b510d2626586c106e505de1b5834d02ee05ec1a48d2328b52e3637786e50d792e2633b942497030e4413d45418a86150429f8f40953f10e454f45f18ae217c25b9c0fd01a609ea5b8c6f111292db66d58d7d1ace36aa5aec20f1e92) (ReplayFast.packedGroup 6 0x257a0adc1ff03720c9c03b8273000a0a74349870502b62fc44a789af0b4a172c43a81b300060b820adc70502b608dc4ad42e18cda06aa14ecd2d06c625ba11bc07704e6001411b923709aa0d8c4b5816d12b908de1b1896883ff01dc1398005030607541b281ff160e25644d38a21136e05b451241ffa1fa01da0eac07721fa186c0dcc077033343f4511417b83aa009c47d83f90aca1eba0b6c5cb0b4a06e20adc36300ed045e14e8869155d035e434943c80ef01fc03e80f301f603dc0bd80d703320bdc192800523ce218c617831500ee243c08b89170cca43640a78a2d050e0764434816702de246447e869522f61e4c1a14117800a05ec8f38077123e01fc03e80f301f603dc06b819905ee218c61784fd0c9a09ec13282271dae045c013908915c242ec48c8695060e0b8208bc91f02b623f40b689210b4a06ac2e48117122505b61b4832482b70084487917b0f76056c564891282b7247c38583790b92209434a83fd123101de0bd8ed702f6056c03b81dd11ea511c4b0407781ae00145df817b23ce056c4f7870b111e222c03f807d01e603ec07b819906f20bdc19282b310c60bc40ff813f2112053c2b289e707ce13f4253864d07fa0fe44f489e302da1a542e4910d0dc6209c3db880b0ffe0d141a184c5248201dc11b82930756108c3d191d30b4614920ffc17b05ee01f403f80fb01e630bc0ec8179064a218c18a88ff04f607fc55790cc83ff01fc03e80f301f603dc0bd80d70332056c17b8c2f03b205e44f4869502de258403789e70f6607fc496415b80fe01f407980fb01ee05ec06b819906f20bdc00291e710c60c54194870f02b6059c0e3817902de287c4b684fb0d2a45ec3df87bb0ffa1ed41a1828721b20c3c50c864b0cc6050c412919d0b92281491083a90f66122a0adc32902f600148f3815b1dae16945158307a35223d20adc17b00fe01f406b8ed710c603ec0798c2f03b20c0c18482f703ca00148f3870f065203dc0cc8315177e0e3c55b87c307ce1ee40ad8a2b060e135438a88f4860f0ca42618a1f09d214f20adc00523ce1c3c0f2838f0f7a210c3df876510c603ec0798c2f03b2053c09f806f0d2646dc5e8815b125906660cc89df13ae0ca4486419985ee0c9400291e710c630bc18a8299150607641af83091dae2efc67f8ab706aa0f9c347835d05c20c1c4f789f113d206644b043078652240c5158a1f12da16945ff42e1921e248448c88fd0b4a136c44b41998e16169426d881a81af05ec431832500fe0c542eb807d05ee009c18380d7079e066451582e113bd0c1e18b827a85c3247c4f781e5062a218c4bb8a1909fa050c00291e70e0e0c94159806f0d260e3c3df87bb0f7a1d943fe88431dae16945e88ae302b60c44170921f0b86172444a830714090b8638382e10b8e156492943119432247c0a185fd0bfe17ec24487a10592511c4b6415b82b61204a3a419980fe0c540bd8863064a175c03e82f7004e035c0cc89f1062a218c4bb89e70c9a13f4192800523ce09ec76b85a506220c5c0d589d6862f073411f82990dee1bc4a024311800a170c2e4889513c60c1e0528bfa83571a4c3859253108a219c2f686730d650666002817b23ce1c2c03f831510c60c942eb807d05ee009c06b89770652248448b864d04f63b5c2d28199112a0734118890d169a1a4c26a887111fa4c8c47a419992ee245c27e83770dee170c18682870532243434992530dc61eec3db919b03560d0a06bc17b064a001406680d70406225206bc17b064a218c18a80d70a6a14ac45240d782f60c940668005112a09ec0bd8325019a01fc18a88630bae01f40138c2f01f603cc06b8db70332235c31e82ef06d209da0ccc0fb00fe0c540bd8863064a175c03e8027185e229c18380cd06220664228431182f60c94066838d0ada0e8486d4199871a28fc1d0833882f70c4418a80fb01e601f403f831b02f61b7c013417b869a0c4413d807d070a03dc07d94ab062e0c6c1138005177e01fc18a80f3079205ec17380a703321a842a88bc2862f0c54388831f172a2fcc18b43c98622008403f807d11d603dc07d83e9079213544ac92ad19790fa618a8688879300144d389eb123628845128d0f03ca2cf21a6c31100fe01f418a80fb01e60c6c36f8b030a5a25dc18f83c9069a0a741f443c984f601f431a8689039a0d3e16a9358869b0c54344831104f601fc03e80fb01e60c6c296859506720c5458183850c76141450481cc867314ec88e80d6863f196c54a431b80fe01f4475831e86230c54100820510f622345818f3885eb212c9ac940a85af2cd4453423b8bfa2ee20ffc14303ba136424681230ed1078e88a8a091729019e13288a904f6018c0338393183d074e4c98492839b008400a823f1359070e142827f21fa070a0a2c551212904ce2b28c2d062103f62a593b1278a31144734083810609fa04dc3df0a8601bc014827f01c6520c15a808317022caa041c59127f603f40f7827a805336dc778809b1ea23f647f28543026600a46c4802f07be01440418e1501d253445288b790e7a093c12a85e321223dfc7f392f90a9a096c56682808107020c2698e868107026c7a880291b1201446db8ef11fb23f941ef854324563f2c04182b30aba0e445e08133028a15dc9d6882b04b64244140920f05e20cdc38b84171fce17dc1288a611efd)) (q (ReplayFast.packedGroup 6 0x3ec09a8133200a3d7c7f8901b1ff6054422984bd1dfd04ce07980fb026a038c0998ff3200e3d847fe8453083e2e3a099c0f301f604d407181331fea02440a8813f9dee00cc12a92871c0504ce07980fb026a03dc0718151026504d61029279014a3052099c53f02b600cc12a8e0325fe4a3c7f44117840a387c70b8b8b1c4237bc2f488af163a009c0528e188163029c03f820500fa03cc07d8077070a22bc01380a1014a16440048005079e1534056911b189e50f40e982d705e2318c54a849b20023fb47ad8ff715d242dc22940a7879e01fc03e80770012029c07b82870b3e44a405880fb0826102c2858ac7022e33947f68f871eb641947fb4117840a1a2488a8a09026a420c2688561197a1a1c96b40df806626f2058cef71eae3fac70d90051f0a150c0198059011e093c84083b50ef21dec12e87c921221cac3978ae917564adc8ff87b10bdd029e0a8807701ee038c0538ef71c364014a0c8f84814f002407b80f300fe081403e80fb00ee0e14457802701620acc06f80a71a56102428589a681bf0814a1a80a3231e14ac09940b181c603dc03b8d2b00fe081403e80f301f6045c4578027011a0f3c06f903d0161045e5f58b8b0412310206fd01b1c42083478040b18162387c0948efe816317a405880d71c2d02c610d820d01623b3c3a888410189035e6ec86f51b8102b620983c28013050c07b807d01f6495c100807701e601fc00280ad21d21d0c06b800901be09cc1ca919d0a0e149c2988569077205b467881170aca0d4c55b411799e234ac55c811712b610248078e1d030e3a4208bc20106ce0d6465e84c90e19037e03f80f301f6495c3a180f700fa52ac100800504f62efc11380df038e0c0c184874b197a1b0c1b686a109e2314a06fc1d902de05da004c0ad24ae080407d80f300fa01fc1148273001207640b78a8306d5002603b87fb015a43a407b800524ae01f411480df045e05b469580fb01e614c400480d702861d6c2b4827300fe1d0ca558201038e1d2c65e86c326ca1b9455c948d288e28ca06bc0f301f6495c056807d01ae43643fd822f0a621a04089820101ee03cc03e807f004e0ff423540d7a4ae080407d80f300fa01fc457802701ae08bc298800881af03ec0a780d7219902b60a19257040203ec079807d00fe057413d80ad06be0da413b813f02f606ac45780270366053c08b90cc836708bc29882b083570bbc86c86bf181d05ee16890d922c104fe056814312620acc03b80f701c636dc8d482c923b102b603f807d0286057449880f701f652ac92b820101e6001439881d9015a38cc11785650aa210241e183c6815b01fc10b80fb01e6495c03f807d02860574100873103b209ec49882b301ee52ac03b813f045e0b9c844814f05de023413b8183288e038c1648e1d20223bec7c38543015904fe07d80f324ae01fc03e814302ba080439881d9027e24c403b80f700de00149f08d2b02f6511c52094010f12469c495417b8ad601fc03e814302ba15a429880fb01e6495c100873103b224c407b8277153a05341fe93e282bb495c10080fb01e609cc1ca836506ae0d8c92a919d0e1a09dc2938e3302f2424c58f8ca48287050c92a865b04f61c6c34541439b6e03cc92b80f700fe01f4100814311d601dc13280050a4e05741dc816d1a56269a0b6c5690a5e17849f0414384ca03ec07b827302ba050c03f807d11d6080403b80f3045e1b7c18f8027032605b42058d2b15b228ca0b6c3ff0a75057603f807d01f652ac92b820101e614c429a852b233a08bc5c8827304ca1cc417386a106da18cc344415b9e0237647798ef50bd239320a1c15b04ca03ec159814300fa52ac92b80f300fe05b45ca815d0e2214c4667822e82db001403f807d01e603ec07b80770566050c0ad826521d223ac92b86ef0dca2f0c35f86bd10ca1d0c1b68d2b06961dcc62d8c0714be24ac52c85e90d52290a0aec201172a1c44398936505ce00220adc27b028701f492b871b03c501de0ad807f00fa23ac0a18077134d050e0ad807f00fa23ac090c005144101de18a807702b609cc07d80f302420d9c1b18359028621e432d86df05e9050e03f807d02b623ac18a80770e362194090844f01ee0d8c874835906ce09cc1bf80fb1ae61a2443b881c824305b418a815b00ee1c6c432807f00fa23ac0378121144a1c1c2d28a15028625a40ee844f1416256409186b702ba276c3b183571086270c3119156824305b403f807d02b623ac18a80770e36219450a814312d2077413989b706fe03ec079806f06ca0d6c87484871386276c2278121046605a40ae81ab0ec5048609093f912bd048609089c082db056c03f807d11d6246a0adc0f700ee09cc1bf831501f603cc03e807f000a056c0b6836506ce43a45f883dd090e0d6c43d8907123a242447e890d02d208cc0d5879704be471c10e8913186e05ea0d5c3150f221edc1a08287056a0adc3b982570bd239aa0b6c15b00ee09cc0028907123e247448289210e1605b41ee81b3121a21d400181aa8367248448f8273120e001448e870b0b960df443d837f01f603cc03e807f15060d640ec88fd029e245c326891b122a1f8442e89188357169438585cb0d2606ac33681b282db0d5c486816d09aa48dc48d415b80ee056c0ea835721fa276a0dcc3650429056e03b81b9064e07fc0ad836506ce) (q (ReplayFast.packedGroup 6 0x41720bdc02f006a35320b8c5e915d5056e0ad816da1362e020b1c3e11b31056e04985db17f62a5c04441518a9617020a1c0c9035e135c4788b01087a2cda04dcbfd1519020e6db82ee80fb12e4a694067984e1f5403e404b8136019c6aa803d1d76020c6e884171d7a3a9c2f48143010e3a7c753804b00c22d942108e9c8287020c2068dd08137019c0ad8d548107019c6aa8ea701063a7c75d816d07a60e3474e408388163af475d8ea70bd236dc73785431c061b143bd85170e5615dc1ed8eb480cf3aec0bd81431d7a019c2058e9e80cf3aec6db8e6f01064dec3c0874f0136050c75e80671ba20f9c0b18ea681073aec6db8e6f0136050c75e80671ba201bc025824f1d0209940414129812200ac07481292749050e0338dd11d7636dc737825526f61dec3958ea707be05ba033c0671d76054475340679d7605c46db8e6f0136019c0a1417b87be3a9a0b8c9a90097012c75e817b1aaa00140b88dd11b6e39bc12a88511d4d05c60cc804b1d7a103474f858502f635542f18aeb00ce05c2025c04b082e3742025c04b033336dc737404b9d7605ec6aa85e301363a9c0748a7300963a720bdc00502b602220bbc7e7088105c604d8eba80cf2f7412880671d01012e75d806b02e20f3c1ef804b1aa905c60b8824f08863a020b8c54318121e043a7840b02c73a7c0b18af501d235520b7c5430bd242e4362416d87ce056c01e808700c22d941d68e9c82c73a7c0ad8db71cde017c4aa80871952005401b8e9d2616374420f8e81049e291a0adc3e31d3a3ad475380091d76056c74c86890cee070c0cc827b2442281420f8e9f14461024a6f415da56e178c0e1415b862a308403441518bd2050e20b8ebc813700bc75383df1cea15742a1820700a201bc0a18dd101d22de4a0c8a5100ea178c74083510e7a1644848822104b64fcc04d4143805e3a9c1ef8e750aba150c02884171d7a17a49758b79165a20ac419883501c6096c84887450f06088c3ab91d505e20acc18c8e9918420cdc989827e827f0ad40144135839207040d441339c36061c7464129a1621f24029841f038a0eca08bc14b061504263338baa81af0a1413d85d504e10316217826f0861029e0e381cb183d023e1c8809280ff364c15e8d8080132d0c004407782f211aa004c07701ee03ec00280e3011e44a4004838d0a9a31dc7f88e171de63fb4209850b2832226c7c085912236045c672407d8066093c94c4059857a281a004c0770012016404791291d823d7c07b8def01c601f4a0c8f4280fb03dc03b800900b237bc04791291d8200cc7af855b014e3d3400283cf17523d8c15e8c1d0ce23d6a02cc3a9011e029c03b80f701f603cc03e807f000a0f3c0628e1b1716016406b8e1908a61f4c39d932104b6485c13d91bb01420d6c5ea405980fe01f407b8077014e023c89480c50012376470580fb01e600146fe813300b221ec482890902120bbc09486d5121a08cc483413397160acc15d87431b81016603b808f2252002407b80c5079e15ec00280a71bb201fc03e8dfd1c16387c02c81f9073604d46e0803502061ccc3bc90910e4a4c8411a8239110204ca09ac00501ee01dc004808f1bfa01bc08485a9110214dc443823303720d7c09a410981f601dc07b8b8b01e60424047807d00fe009c13b840b02e104d61758005112a275c3748ca10e6e058c8938ce4826726644ce812995060d541ab8b70818b0ea4047807701f603cc03e807f000a03141018591070a035c2a680ad0b82045c1d480d119ca40048798ff6822f28243f440d78b22080c052878f223e009c910840f02264c52062c3cf018a038c03b808f2252035c832811708163fea08bc3cf018a038c03b808f2252035c832941908163bd206bd00528323bda062c077011e44a47678f8b006600141e780c50cce1a24a538a750d9a0acc0e840c5811e01dc0568ce51f0d023e053800900ee03dc07d80f300fa01fc1e7838d011e3f247f980c51b6e404c7b08e2120360f3c780854301be302433387790f921cbc24187b2818b3fcc1cd8f6100b207f48038c8b1c42406c6db8d2b1e02150c01980c51ffa024422987d30e761e0c0088ae90516083a062c203014a166c3c78027241648842048113169d023e1c680a7001201dc07b80fb01e601f403f800501c60f3c0478db7018a387c70d8def1c2e17a458e8e190812142c51040c59a5608c412a8ef71de604fc770408f81ae023c7e08fc71f7e4bfc6db8ee0811f035c07181351b6e07f40718143073604fc04780c51ebe3b042f4853f0ab608340198117051e08f2062c08f073601640628eff006604a43a4828d047903162f481330189050e7f88f531de617a429f855d187a380a09fc0e3027e069c7af8ec11e863d6c2f482031c9a3d5405280270212044c7388f59057611cc56d413f81c604fc6448f8b1dfe4044101814305661d0c6034143991204a487a808d0ef2009c3e48113097e403209fd2ff17d63bec767815b040602940138109022639744108ef8826b3d5c8028feb0a7e01646db8ef7027e00cc0d681b51c0602443cd8b8281af038c70d8e171c3e14fc2f48def17162c7470c8133258e37f410180a5004e04246db80d6826720fc3f68448822f161c87b92c6816345b477f40a7871a029c004807701ee03ec079807d00fe038c1e780b10266045c70d413381e6) (ReplayFast.packedGroup 6 0x447c3c092b317b104ee60b8bc5008a04ec62581cb16c22ebc61884f51535072e022855109fe13ec27e9297288e13b427a8b0116522a6c3f5413b978a04ec5b08c4d039608645fa41cb83961de436b8b43188d072e02287c9183222b4612413b89aa4c8c5e2847d295104b65cb804502764ce45b08c4d182e00ac0e58c4b021e2fd416c8137030604b4408881921621e0c23a847918750b6602284fd05660b943998c470f0219dc0ac8807096d072e0228413081230ec61a94ef0fbe1e0c23c82ed17e904ee6128045189a30643e787cd0fee20543ec8c9f186a102462582eb0276060c0968c168277011c02284fb09fa072c16c813b18622f5c07f94d6825b011427d84e109c611bc3558a9b1861043e1768044814b1f64a774045814a011420a8b96814b312c0528469187630ac0228b97081a111c61a40a5985601145cb84810ec22f12022cc2b08d230ec0228c4b014a2f14087898b17e902960878bf50e5212042358c350d62139440a883d25862f64052859b030e00c42a2812d261e2f5a087cc1708aa30c423d8bdf1032205440b8783107a214c87a92c308c60acc5ec89b117ad011661584691876305c22a8c3109fe13f42048c3525ea1f6c402848717ea01241e78045178a11fc25886752706311a022c10f0089121e27f92f50fbe1e0c3a88455186200cc12a931f21ea2aac2438bc488ab115461a8b310812312a22ac4ff25ea1f6c3fb845508e2305a243c2b30306072a235c09109fe13ec9f2846a88f309549bd44758816327c61a446988d2105c61584fb172e305c2058413074630d46258c9f08f61f6c3fb881508aa11ac2708c3118ae2f12235c4fb29c511a62058417185615345cb8c3508d2104c625446989f6327c3ed8815124e2f1424094e283f715240fd446783d22dca231c6b108f6112a228d3ab21c5112633b8d2a888b00d48658210887b282c21e891503ca001450689b5134611144fa84510f861ee48d48a1108c62594524871927721122231c5a508c2280484d83e72322131a230c5c90872468a228d19b22f628442798964889324540f28005141a1c3c1c38a0f125a12bca2287bf0f82216c423867d23521b742244445888a26d2224c4cf28dd111600486290c81030e0f4800901862dca220c02708c22d2a21ec9e504e626d2211d11f0835087e2a3821e8137108c04d8eab0095094e529825304aa3962218c73316b90afe15f843100960aec0144431857a3322212d1a9050906e66d7804b03723542211c09b151a012c23a8ea8870b2fe41c284230ce63bdc8bc8255068e2edc8034423979e3c9c12793191f510e161c58f23049e4c647d24277870a09da210c38514c5074e1c281d2883b0e145f04411870a2a7a207c38508cd0bee1c282fa87ff0e1464143fd870a2a62070c38501c10fa61c289d287b30e1432a4203870a080a1e4c38508d10f1e1c2850487770e145c64197870a065a1dcc38518350ed61c28aa087670e143f443ad870a1b0a1d5c38519e50e961c28cae87370e143ca4397870a310a1c7c38518890e0e1c28b6886ff0e1443b4379870a22aa02ac38500a90db61c287f286a70e142b14351870a0e921a6c3850b150d161c2875486870e143a14341870a1ce219fc3850e010ce61c286fc86530e14305431f870a1baa18dc3850ca10c5e1c2862a82270e140894311870a21a2185c3850aa50c261c2851a860f0e1422841d9870a0762181c26d12010b6616c87dc85f30b0c02542f793f2232c21f8a2085eb2ad4a2042e79a8a36d2170c39706790b5e4a1927d0ee50586912876702c103f61c280fc85a348843c780c4856301bc049429d84a24b1a147c55500750a361c2826519e209ec1c98395014e1be2145c1c71189092e12589731df50a1e339804a84df00bc1f089bc84bf10740d5425d8e1e505a12bc05f26ee00248a742478e2e45da06cc0d9086108f637d885e84770f844304239800a247210ec47f02aa00b410e423785e2421a11ac33f223d08ce2ff91068137026c5fe848108ee418a040c0090101014e1ec805317ed08be4e485a5133108a675289371cc505ee0bd8e63005a358a113d41f03fd04a602981288447156c1eb857884430be4522421d820617fc9a541fb8efe20a43c08035058e17f43fc823a83c714d40fd40a78392029a00fc01f03c5085e0f88c5880c7018c458411f800a047a10ac52b0b19064e00a819284130e0c55742038aa21a920ffc37f048d07ee29c846283c7004c1dd41dd840a2a120eac0330fc9072e023908a838b11e40e2804b08ee39120e2c475090237220dcc4751a9d06d679581b51cde11dc79741b588ea1204732411f8b22047c0f881b50a3a18ba0dac5910a3a49fc08f81f1175246a487e8bed288e2d0c2808b50823f07140da911b0d921b042c88d190012147493f82032742380407d86cb105a2cfc08f41b5838a2d0c2c885bf0a9e0714004927f17521a240dc93a11c022efc07d8bb7036a0d1c1ae881318c10716047827b0b22023c0e2927f040609a4049854d2236306c55194bd067507162c8851d24fe023c0e1826901260cd419e865b18361e9a0e1c08f04f506e62c8800904e64e8a0dac2031a3218645a841b3a7a2299a0d6c36311e506ae004812193f25264090417d82fa2a9a050c38522d6099498587fb04f6028417e8bb2834f07ec71d4199974a))))) (q (q (q (ReplayFast.packedGroup 6 0x944435416f9c0647040b7437b97420cf209fc2c3027d02b620980ad077107362f985f503e616ec1d185b5147210b41bd8a651d5a0dc416581cd158a482c219cb3f19720cea216c40b08262bf21bdc3d906520dea1f9c41327950f3673e8e6904a23ada1dcd2370acd0c865e3904508e2415a022c6a100890abe05b808b135905c62a3825518510576746815d1b82105c1dc8e5d1d2a3a5c29f85e902ba37041e685290aa2012c206841506423a2c74985850d62169c41c872b055e0fcc73b81711a9603dc04242af9d2a3a5c29f85e9055e39c21e6ce9502ba3704206832121290abe157862c877305748518dc082bb0ac46a583b91d2a0ac46a5815d1d2e0e3497f8e8887730a3c72e43219d2e3a2c1908e8907630f8c04943218bd216141e7841f10121f34406800b07620fba157ce951d1a0f7c1e98d4b071a3a2210dc11f00ae4c2a0aec03d02ba0f3ca42415da252397474a8543055e24bc1f1815d1d223a2472e8e8d0826105c2058e931b823a2c10d824f083e083c73b82b305a21424579846f08f63a3c02586cd15350abe49791291cba3a542a1815d1812105c6e0415d87c63a2400491291cba3a542a18e8d0ef61cac0ae4147868e44cc04c8d170a6a0d14157918f078e005c0a3838319b505c62c4825102e10b6633f82d90c6218dc88e41b383662932009c01300360c8447743b79f6e39441278f3a872f19c401a82c7162a30743bf851910524c9217ec33d066a196c17e83b90f590d86a4d827e80d7459c0358440868349b434442f987220b2c62a42d780b610da155c547162a1ac448542198efe147c86e412987aa04a20e1c2c105f104b610c860905aa463c36786c70d9a1afc1028551025a191400481c327160ab43c28b3911ee008400e838308360d8416c94bd0cae0f341f241c385aa00243048645040a1a6488e81c284331afc10c82ab0d8e1a643048637040a44743e5827a8557086431b860905aa28d415642a584e60daa10cc2d50c12474209ec60905aa1912096c3b305aa1b3c30482050aa204b415782ab027a00843228397083504b62a8860905aa081409691550aa231bc322412d8c120b54367812d054a043410c835b068e15441d986bf068208141db82d90c8a1cfc33f88030b3a0fdc16b895b030a140c099c13320050ede304835b0aa2081461f412d8c1215441d986cf0d8e081420d83b722aa04b21dbc60906b615441028c3f0d9e182416a82ad0aa21b1c35f82050d321b4c59f43b387660d6c3638c988767182416a8341016e0aba1cbc6c70d7e1a64a65859686c3182410284330b250d161338244868318241b4800f23a104ee44a813b04f50926562827e801f1b3431886370766003a02ac00503e64552007c2d90e221afc34c8639076e0d8431b84f3001e4ca40ce8195253e0154124911f0e99015631c86bf001e06740ca929f0e220b6434c83610c6e0154124c65900320d14a5e81cf0b3a099c1a0405589e60d9c1b086bf076e0b640078637265206740ca87110c72032c34c838f223e092402a8b9907ca00240c282d789f234aa02ac055124909260ca819d0cb209242158055072d09265ac8282801f0d8431c87110d7e1a641c783b70d9e0d9c279824905ae003c71c842d145e468410c8f1e801f092431c86bf05b2032c1c783b70d9e0d9c279800f012603560048284801f2354553800f01aa2b4a16bc2490c720b6432c84f3126509261db86bf071e1c4431c82d901960d8434c927d0cb20d9c2798249134e2c9427c82d7089a1dca16bc44d0cf617a462d424986c249f41b3844d05ae3f7412485e9126a51821dbc6bf06ce18c431b8bc906a20e3c08783b7050910b645c9000876f03dc04943b397920d4612d85a92239000e00190b485db000c3b841bb800606ea174c00310490b6636386bf060d072e4678a4d087e299a0cdd0191dfa0af47e2413b87fa0cea096c40b0bed043e20b8888816b18141a840a58e2e19fc1a6854b000a07cc3189155076501160cb83708007305c0528c25008a000c27e8415189611f409683cf07c62d840aa84b31002105c20690b1187653bc61a4045978a02d4001819b027600fc02284fb09fa4b5420a9339082e10345b08c4b186a30ec618813708de2c240878c4d05661de48ea8bf4816b04ec001803f008a072c96a84151732103428580b50fde24ec2d941cb8342000a09dcc25014b0294096c0450aa2425400140a580060f3c6268c19082e10343e68c3b014a30d2001c04500060f3c9368c1716c20f8462640318d9a0a9a001c12d172e2f1400180311896061c022855109fe13ec27e813b0746072c4c2887f1322263c1fa85b9170d072e62580450aa213fc27e948b10064a446188477130210b44c3413b89fe13ec4bd897f23e625f2018c409082630d461d8c9f0fbe1e0c01880491c062fd2018c409186a327c3ef8783082630ec0228bc509fe00c409d898515e6049c54390f505d22fd209dc409008a154409d917f076e03542178ba303e6181c525413b978a13f422f8b10806313ec27e84e7006210b4587898d02462532018c4ff09f6260c57881231289000e00180450aa213fc27d84fd24b2102427684f1074622cc5808b29016a31b43088aca800704ec1598183172e2f14018804518960ba41ae8bf50006102c61a846b08fa305a001cb97000630ec20d91a121ea) (ReplayFast.packedGroup 6 0x496c36886c10d9203f41fe833b077a19640128893091f0f2404d43fd8832033408f800505fe225210ac0c308321b4438a86c10d92047c19e833506d60dec32d85bf04f6226c1fe821506a1030e20c83670185106620c83910185106620b80050012047c8c983910a9a4ec468340fd8d9a001416f80fc858b0b240334195832a04da15fc48f08324e7215bc2bf056e0b0c16244b38ab6150c21c44b199ca019a253c32703c1126e007871109ea1a0c67a914a8927010c2208bef06a911460078450891b07c45b9448b90c60cec0334489800a08e44f6896b284628a218dc31b02610c861908a7a890f09ac4ba447980422a2a23ac67703c111ae55681e0886f2a2421b825104aa3812234d01d12a6019a009c013145910fe0cf8381012510a609f8af887570eac8ef429d8a8e0a72050c59101410f4e07b910883c719740f14345802a10fa04ec09d068906f62a893fe814f06f4053401f803a007a0bbc3d302ed038649d80e0842b14c410a41938046064a1a4c34909990e6e2148b2e870303dc1cd4339a7c244ba182c381060a0ce2162c2b9058a396a230c42112750ade0258029056e0afa05ac603016910e661e86d6885b0e44695442587220ebe668813f085a37aa0f0ca2303c21c841d7912712d90ebe5118183084a0ebc5134425944607849f68a2b0e0e26ac2d29237141e13542738a1f02d64824437876d180a247a0f0c43914461094a2381e0884b10e42128a228873288c8ed83af92da1c7421c816b075e287a21cca0f12da247c21c8a1f09ce48dc4f7845f08c110e621c8461900628aa21cc96d123e11ac87e89ee83c328ac4f7896d144e288c0f089fd123e118448f8439140a47cc23c443988722d520f0ca23145625b40f08a23145627bc4b693730f861db448f800903e228ac4b68a0f09ba11a20f0c91f144e27bc0f08709119a4dcc23a847988d6287a23ac4e723e61f8c502446b82d6117c5074469a7ea02a45b9446192da288c4f78a2b144e27f42348a0513561694230446993de47cc50f816b2772117e9b991d718091176185808085430a8468540b181623c0213bc04704ed115689b83e4888f0e448464441813250da21fc021013226b221bce4f049e3ed2216c2b91bad106609f848e87d34cbc49d8b4a877b1c4467a8306875704dc00781d0874f149c2988657174d0e663038cd886f3372c01a8a7c869b2d640d5434387c64a120cdc5510c120152042c08503350bd632d88ee85db09d41ac824c85cb1c2422e8b1885c30e3420580d081b310bc06c810d0c290b5e2a38574856329fc41c4283807a0202130c05f0101097e03082d684370b54304812d0c8d08360ab8b9a83470f8447640f3993a19a433785830b02000a043c2ed0f320982040c081010d03bea2082f5083103561c881ef12e20d941b386cd2332023c07981ab06f2250c4e140c5818a2d0c1f240c5818a105c023854d081607cc0d180d50b720ef40778c390cb2446c1b78a3718d103be05680ef0bea0e62077c0470a9a07cc077834d0cca0b7499640ef8b8214ec2f9832905ba052206ac0c50346011c2a681f301aa16d42fa80ef1a1245ac16e82e10685068e172837e81df03542f980c50bea0fa41c8840b03e61cb413d81cd01ae321c1bf86bb06790356062854d0816446c1b793e10b8236b43968c5f04fd03161c880c31d5902ce059813702b9021618a813f15bd019e1588d8d01de097c01d85e30562363480080ef00ce10347fb9095252e0f3c7f68b7d01a9019e1588d8d202240040778e1d00ce404c8ac83e325fe3fb2033c2b11b1a00f407783a70562363401e8067079e0f8c7f6913f2022150c01d85e320023d6c316882b08161f244dd403b81de0ac46c6803d074e019c80890010562363407783cf07c63fb406281a3030a00ec042901316ee2c142f4840d1fee0a3406ac41f10123d6c3e68452810b0ac46c680ef00ce031480081a3030a00ec77d8085082e387412780ab1f0e22fc88d836701a9068e1588d8d07c64884033827e818b0ac46c683e3007a019c05690fd03460a0c06241a380ce0ac46c680ef00762c145bb9447011503168009011015a404c2f482b11b1a0f8c7f68a551006511c20f8a5b14da256c7fb84dd0859021680882b11b1a02148948efb0a86102c7fb84171c3a2bec1588d8d007a03bc1d381a301de02141588d8d22523bec8008067082e38741278f872236200c2058ff707c63fb406288e08347021420b81a3041a3fdc2f182b11b1a02148948efb007a40040778e1d049e3e1c10d8f5b087e5212106c40b0109068e042840b010a17d42f982b11b1a44a477d806703e640447fb84170b6a16f470e8b7511a60244468820d0566187c1d59014810b400480890130bd2019c1588d8d086e10347fb844100be0214454838d079e3e1c0d18fec888310dc2068ff72002404480985e9056236340778f5b212a10fe94b83cf163a3fb221bc43700ce2c14460443785623634077803a84bf00ec77d4067886e047c7c382b11b1a03dc70e80ef00763bec07190010816104c7fb83c304be019a21bc2b11b1a03bc01d80f7001200148089001202617a45828a4f07a60e347f6442d8812403a03fc07f1ab906560ca819d03b1094e1298a531cda093c73f43c7826206a205cc0b92112065a1a5c3ff078d0ce6183834b06710e661cc87228773)) (q (ReplayFast.packedGroup 6 0xc00c8b9903a20b7409b89272436149c03183168033000c00c825707ca15ac16e80632726065202cc1e71a7d0066001801907c60162003c2eb000d0066001801903a21544175821b1fa6113400c857d20860f946d08067209a3c7c01782b50e661de43ce82370525016612b83e480330064333804700b20bac968864323a229c45bf81490591016602c8aa90033006402cc04705ba080492d8139012e0c5c2438479089d006600c825700b2078204bc1a526450166100868917320f9488a82eb0afa011c09b8c510756486c1f48be70342106c18b842b080d006612b816c800f028436680970c85000e052801900063db47b88671042a000c7b680191ee219c44c58ec701420b747b7857d1ece11c42fe8b431ade00bc1198df31c0609543bf860f10523d3c3128d271ed5000e00c800305ba0742001c0031316006400385410aba07e42be80df0ce2016478e8f25073e11c42fe809d11da470c418858510523c4431284091e4102764c5805900060f5c1f08f07071a358a02cc00301be19c4003898b003203cc10a8391046601a4131809d021a00bc1f080c500b220d47eb87831c063842086c1fd1a7d02761c8810d04860d1c0ce809d05f60aa2079c00301be19c4003826f0afa006410a8391046601a469f8d9f1b4e00cc70184710bfa183c3bf8d831052349c3128da281bf001c001898b0032011c79380f303322ab406f4199872208440348da881bf011c00c898b000e03cc793800301be09bc6d440f3979e06640d0840f0115037e00c898b000e000c793907f179e390406f83d7071a4092003c01901420742001c98b00323c8c82d8549000602842099005155a0b3482982c305a611ec7ea926305e6213442a879d0f06001c608400393160064001893f0dda0e2a001d05919be416c79180031faa0b4c2be82cd208e08cc23885fd1c7a380c3bf877d1052439c69390530c4a03cc2914003a0b23c8c2a482bd04161dfc414846320a6069400187531c79000e82c8f230a920af4105877f1052118c8298cdf0066102481b831b0a920af410587790bfe07e41ce85850c92171410f855f0d5e1ab400142cda0b640143448aad17c908f629f8f2480330bac2be8551008e04dc62883ab00322f9c991823d089d029605282cc86530c341ee42cd859a262c023904d1ed2019c78f905117320bac2be8cd720863f4c15a82f315fe0a4c80f879f07c61e1c9778da0859b262c8268f691e3e41445cc83cf0aba028482782dd072208cc0348e391b42095457b40a5808e0ca45de82cd014a0b742be80a10c2e41347b48f1f209e2bbc2ae916f2086185c82583210d620fec35190350066103471c43298c2e0742193c55104350c6e79189b920b10876731821d1dcd0c06637819b26250bf613d82398e3e08e2130c03d04c1093e175837e84670b7483f42118aba0f8457b41fd9b6e028403481e79ac609546d341d18d1211aa0e6c6cd06fd07161778357251507063448aad057e271a04bc1d116ea0a9a022c33f0135008e0118099012e025402240158036005404041b9a00e3bdc34b82550132386a0dac53507ee2b2a0d4d1750cbd068e0198b128327402c1084173850a43f4505416d8142024a09dce491bc60c046fa40cd9ee23c9c82d83d11b51031633881a2814b07dc0fe8ee6814302b417e80a5014217d409d81f307d502861c880a103c2031405282b3266204ec03489a706760bc42de8a2519ca3c7c6d09051005e187420b88cb1c720b2c16e80ab1fa608cc75040c585be029685285f30bea031418f867f014a3312062cc1318f102865c082fd0b7a05b420980c50816105c2fa8b430baa178c1c8813b2706167c0b981cd06e20dd4050826b23020b7c0c992d703521ae41ec80cd037229620d4c5b5082e102c1d1813b03e628dc061417385fa16f40b68413018a16d420b85f50baa0e442a6813b03e64c240da86ef02e6125c194945c82e7282c09d816d0a9a0e4417e8b430bea102c20b84130b7a16d406281b50baa0f9435c817303520704138920b18d6008416f848e837306e40e280e9119d06d62ea81f3086503360da8ac311ca079c06641b5836a06e40e2824f01d23ecc5398f9482db102c0b6813b08750bf61c882850277105c18d839100d2047c002919316e622540e081e905fa0b2c19386c90d8204ea193cbd506e10c6e1c88069023e105c18d873704f6464c150854d06a10c6e1c8841700d2119a09dc27b04b616a41de813a862327d44638071122908e636585f683930c9c0334175839207041b6416182c243f45104161850a05844f68a210e4248d20b0ca0d04720e1c510845f03c2479c24484f3145205d44e2833d024a05840ae806f034212320bac48902ea0d744ee4175896e2744510845f03c212242798a290c3a08e4256838723ce07c40f2889f0d264b7c370864d09ae285c50e814f197605d4188831a896f288422f81e1091213cc514861d047212b41c391e703ca28f2244ca2108be07841c391a90911117e50681f10e3208e4286912723ba139c4b58a29143a05ac22f442183ca272c96d44198a5214d42c7846c87fb00e40408421219d0ed643e825516ad097ea00806682271e3ca19825e80ef07640898076842b1a240f040fd8a8e525a066cb23236a2c5a012c0250012024a061c3a303c65172012c391083208541da80cd0186) (q (ReplayFast.packedGroup 6 0x1dec873872b01ea4adc316810c810f2e0403ecdb7005b006c13a80250afe175403d802d001a01f44d381e1071619cc5e7826304ca15440d488bc80fb005c4d3402d8baa006c03d857f004a269c00d81e1144a282c972861d179d009600d8246802f2a94803400d9c72000c6e3800d02ae055470d8b431a7d003671c800d1c82005c3388e3c802f000c6e3800d1c8236dc6ef8b150f021d7c56b8e3908fe04ac0818e11100e07ec71b9147090612d2006cdb71bbe000c6e38e3d004a00b40068016805b377c0018dc705760c9c7084017812e38fc0018dc7005a38e439980870ef21e04239847d21621d1493691b91c6e38ec69f801708120f844308a771c5e002c03e40978006371c71c80a10826386c71d82c108fa003404340259bbe38f42a180031b8e00b471c80970142006c0128e1b0cee055c1608ae70655025e1e78e3f1bbe38f42a185510006371c0168e390436384408182bb010e1ccc239847d0ef21dec71b8e3b0f3a1cac30386cf2522191c33382df0af2144470d85190bce055c1958295125250aa006c02d001a040c04b8e11013638e469f8e3d0e661a3411d409b915a49b471c8b491c4a0f3c71e82cf27b619dc70d4087840e026c0578d3f1c72055c70d80a116c6021a057c09b02aa38e204dc09b24d5021e71c820d010d026e2a18e3c812f03fc08292af1c6d021e5a18e1a810b09ec13482df010a1afc1bd408585be09ec1348c6b071e4b92016c11d152200b41478d3e80ff0df4043401d8bbe1eba00dc0850b7a16d400281f301422dd40b6828f003611ac2a6821b049e01fa00dc019015e16d40f980a116ea025c00c80a1074616d40f985f50be6024c0568a0b0826020400d801d00ba030c1e48461013502be2de80188093032447c84ad117500662a68019109e4a5c0b640198032200c56a4019800e0fcc68d804900fe15340e5821b0031001e9f0854d0b824f1420581f30142001c0da842f0686024a003c413279636dc2a681f3030a006410d800700fd0066205854d2762104c0579197082e446c2e093c503e603443c5840301ba04d40988047269a0062068c59f019206bc0a183b70c462ec41b1835d09de251c8db91b501a102be209854d27624f1420580af25ae47dc55f40af8a9a446c2098417015e347c05083b701b2521406a80c906c21a24164833281b30e8c17b40d58826153420580a101aa077404d40d596821a2447c40af814201fc05780d50762115206acd1b00fd02be03f80251a3501fe050807f05de006600c80ad1385021600280a1181901fe2a680a1006200940f9807f08160eec36692d3278a446c209841707462ccc04283b107320f9419c8ac5004a09fa042c0a100fe00c405786cd004a0e8c20b84130a9a4b4c056911b010a102c0f986170b3e219459d87030e360ea41f183bf0b721cc45ea81db01aa03bc06c893d11b2109c4a040d9836e1b644ab8ab281ab050c4a382e5036e03463498ab0815f00c403f86cd004a07cc050815107621062042c03100fe009457386cd006201fc205802503e61534050859f25a6446c20b83a3010a219459d87030e360ea45608ad1084e236a042c07f0062009420b840b0746028496981f30a9a446c599841307764f141d8839907ca0ce4124407f806200940f980a10b6a16f45ba8096806315340509159012500660508019056e0acc03f8030803301fc15980310142346c1d88413056615f403f8d1b081602841a4802503e600640568689010a011c2a680d911f2050c12585b70852074c164407f800a07cc15980a10be617d403f831f01a214cc970407f8bc60acc2a680a1056e0afc209857d010a102c20b83af00fe04fc05782b91e7e3cbc78d8601020e12ec04880d508b618843fa882b0fb24b041f685130a2e107c787894b252e35aa06ac13f0566028415b857d015e0ae47978413010a11bc097407f81420adc20982b30afa001420583490b7a021406a91db01420adc20b83af08260acc2be840b0692021415f83fd152601fa06ac2b306ea43f496b40d18bea17cc1598202815f3bb40508ee1015e04a42db85bf0816200c77380d103e6054c0ac8b45005214c433986c90d8223e41a9846c81a33b9c0948803081616fc05780a11dc21b3401280a1005219cc06880d528c61a1418e40d18142034484d8bfb12ea1bdc5378ca10651056620b8dd71dce04a4401840b014202bc77081f30d0e054c014867311f229a484d828106ce26520a9c6cd025304a40a98d1a825304a405082ef1dc200a472d86890995054e09484131dd600a40a9847b1dd1054e01280af02e504a609484171bad04a60948e5b015e0bac15341299dce04a40a98d5b0a964a5a0a9c0af01423b841ef8153033904a67738ee302b2356c094840b1dc905660578ee908263bac23e926d004a05ca057c0a11dc2105c6eb8ee70826102c77280af1ab616d400281f3071a3b8c56e8b751dd2537c20f8677161502be07483df015e1d0400081591dd102be07485e3015d06762a6911b1d9a105c2098ee71bae3bac0748989042503f62a480fc833306c47514195a00a3fac1eb8066829305a40dd4139807a117209bc4af1a520782086d02312ea3dba079ca250b4a269a06fc4ab1235031623e847b009502d61ad835f06f50296227807919c902762b881e0812f153431f80b525a5018e53587b28007) (ReplayFast.packedGroup 6 0x3666db8d63162a1de43ce82c70142369c2a3831503ee02fc441899f120a26640f282cb1b06040c62485ff08b217141cb8b9c81ab268405f859901aa458a00bc00d002e047c8bc40d584e60d5c1b289b313b221d44ff40d19f764bba064cf8f1b4d02fe00281608173038c5ed4099817e02e200cc01b0031018603080c901320c9400d8099019601846db80c900e2001438f81eb00ae2fc41ee841107020bb451d40999b6e0324038801b000a019c04c827503d60d6402b8381048a10b4a00409980e2001403380611b6e032400d9401138609ec2ea8abb268a026403d864326ae0ada064c01b192102660758d2a812f1ba4016408d8e2e00b2030c06101920d8c038809880c300140f9809700ae006c01e8081029a018404640978192078400d80c900e20b24065809706c6019c45e830d0bae0d7421a83cf0566178c01e828f11de430c1a780bd06f2092c23482550275032600d85ce81333b5c12f4097800a09e2048c0671a564e52046c0cb0931021e00d80ca80ff006c637407d80361832038c71d21fa00b201fc499007d01b600d90fe807f019c695849c80572db440e83d7151d008e019802b1ac50046008803f00da008c00d90591b6e3c8c1198ea3127e1cd4637807b0a8e00142f18415081a1104829903703061614155905b01aa15449488b0d208d01b6043803f804636dc008801b071600fc0118db70022006c065893f200a1cd404c8c6f0472218c02188ee807f008c6db801100360a3449f402d800a006c64c4023804643f44d3402384f6006c01140118022006c03880238afe269a008c03f003601c42ea807b048e36dc016801101b2026c128840d00da0994114808d082a154401180e7252222140c18b0d1f3d01b6002801b00e236dc01685d5068a010c157824704ea07cc03683a100fa065c84b843e80fb36dc038802d0086006c0028859081a03640088251007e175403d8247039e099c06d808d023618fa036cdb700e200b4021800500361754157819f10b20d1420680d900220944123827500da07641338145011901b60f99097181900fe00d80710baa01ec6db802d04ea4eac0d0803f000a45045f7806c80e3000c008807f001a006c6db809b00fa098c604877b0e561df487387810e9e00cc04b80d90bc61b1416b80d101ea16b406e85170cce35e4355857708123e8c0c388730d6201c47d48d31019101fe03f807d0022036400d8db7013600140f9840d082a15440488251110a000c7cd8e790046060c07280e7161a3e7c3038bcb2521039e00d800301b200441288e790aa20aec7bd83010279039606c85850aa2105400d8db7013600140f985e30d56114403d94930b4e01540de81008047006c6db8023082a221406c8005081a00441288f9b0b0a000c73c93ab008603942a8809b0bc602dc07386ab00f6169c02a8a77020320dc2fc8b6f1f3d039e6db801b082a4b5c44240238aa2105400d80050e3a48dc8f791bd0bee50dc0df85d10336200c01140e583e613448cb933a81bb43ac14e8f9a8123105413d9237134d01fe03e801101b236dc2f1840d011a09442c39293056641fc03f408d802203642f18003082a39e47d48fa31f361614155407f9702250a03ec01b00fa026417e407d8022036400d8db70136178c006825518121df43bd90e70e5601f42bb85170b5501f63c780110bc6006c6db809b01b2003412a8c090efa439c875809702c640d2008cdb7011a025c6b181071b6e000c731808d001a025c6b1802b00fa036400d809b0bc603744158835105e42c487380f51daa0a343c78ec71e2207e40288b7902be4eb4411839d012216141f7801101ce03940a085cd020201fa06ed2b70c5a3c1c4ba8ec6811b36dc04680031cc5023620a8db71e42043400d8551011a181c02a82e2811b36dc79080d9081a3c442c2810d01ba006c04d85e31e3a11dc08e85a70d56023441592b70c5a3c1c3968ec6811b12ec6db801b21621fc461983f119563b540468ee704720b549ab411d906e20e43f8872b1776325a086c0dd01b2006c6db809b0bc63c9c2068f110d6216142d388390e5614443388f1e81bb36dc06e8d63020f0f8478f40dd81ba0f3c5ad40dd9b6e3c1c1eb8f1e81b336dc00d8f250036413c08380971b4e037400685430bc6535441a878301b23022083c01b209e032c0779007020e07841238b80820f006c8278667082a537c67240ef862a19dc99381e081b3006c006825501b20376043900681b3006c6db838b003636dc04b80590006003412a8ea50bc6026c36b877b0e56535482740d58036066482d819b0aa231bc09e40d18036178c75280f51cf103269c38444812f021c04b409b8a8608f204bc097079e10d204bc01b1b6e01f42f1800d012e026c1c580170f1e0a3405781f90aba000c0648f251e2214fc1ce85850c5a20ac40f85f90036032c002827b03fe08e402a83a121a1032600d85e30a86095421c8ea4815f2f34763409b8036178c04d8f2320b21b142c2878f206d026e04d854300664c1c3be877b21ce1cac31685770a2e155c2d5919d1edd026e792853f013620e439592b7071a3c1a04dcf2521d61e3c78840979b6e01f400d85e3001a098c04d80331e46025c76a409b81363b547d38fa50a864c1c4cd86c48137025c791829f20b1025e04b8f2518f6155c2ae919d1d8d025e2a18c090efa)))) (q (q (ReplayFast.packedGroup 6 0x40048a8f07aa2d9a027c0090111013600d93aa805f01342268275009a0e4487e802f003600141b2835b025a1afc0278331049a023c02b8245012201445f8404f8036032c1c883670e2609d402686bf06b60d94017800503e6006c1848307044e1744642804e80a721f41da8cfc80a310b440e847516d9013600d835b000a0e4c1b3808f009a1e341c9808f000a0d6c1b384eb0099013e1ee8d2b0165013655d8057030204e2017c415005d00ee1e98092805f1c4c00d9177003600140f993ab1792438c01d83b3005e032c03d827b0ba2524c83f92372816270c5058969024e10140ae403b8e26006c8bb8b80805f006c08793ab2941008e2f485110a7e302a00bc001000a05f2000c0590722008c0048db700b20004119817a800336dc13d825b0002008c01d8ec7005e0f3c02c80a11e4a005c05f8005042e03cc0a284150176440c2608894807700040048db71ac6005c33380590142038c791809b00a63c1c843832f013100be00080091ac6038c028802e804700245b981e9001236dc0068023232600046b180170cce016405080e304f63c8c78f809b00a60f84783803b1d8e099484390f1065e1d2a01dc001001236dc6b1805104b6003401180e3005f01d439e909125f23c8a00bc059002e0e44017401780b20e4405f805901420004792801700761694027402f8456016200bc38700b208ac00b83870002016405080bf1e4a00ec02f891a802f0e1c0008059014202fc004822b03c20cec19e803b1ac63c9417882b30b4a16842d18017113a226416f90a905963c9c7318ee718ce087445b856f13e5005e1c3802a8003016418a80bf01c601bc05480a70a8e02bc159804d079e005c017820f0f021d1440b800100e6169412880c903c203343ae81e5019e18a407940cd8172029c0398273017e16944f8880313d5032605c82731a5227ac0268d29015e016403780a9079e005c15980a70a8e00bc107807304a202fc2d280e30f021d140008817062a07945a380cf01e501ce05c82730075013605c8273007602e413980a7017e1694026804f93e246a44f5404d80b202e406480af0566029c2a380bf0b4a09cc18a80e306ee4cf43e180cd00e62484026804f06be0da48d4890d11fa4d240a440cd814e016418a80bf267a01bc05480c9005e02bc1598547041e09442d28781102e03340f280cf01e604dc2f8821703c1033e3dd87b50f861db41af8369019e467c068896709d225a2068c16922ba062409184de819f46a44ed40cd819202e413980af0566029c2a38059062a02fc00280e313c22684488872706ee07945a38777009a013c3e1836903760d7c4b140c9802e00246d280b904b602bc159806f040e016405080cf019224c411982df059603340bd8d4d0862360c6d08a790efd033e05f80091b4a1a7c04e40b997020162057c06f015e0266078820100b20e445c08c7901324294136837507120daa057c06f20fe081c02c80f101f202bc05c927b072231e410283ff01320daa05cc0a7017e08bc8d489c2815f02bc7b680091b4a0144037907f1d46029c2a3805901c603c407c80b900e6055482640b9840e033c0cc40af80de02bc84c8016815f01bc103800900b2029c07c80f120fe05ec2a380e3017239cc05780d1041e1e043a2800102aa3da2068c2bb1e9e033e304834b022902e6037909900a201bc103800920fe05ec02c80e301a201d41788747106a2eac1c8926e815f426403740a780b202840048da720b2029c7b780af0171029e02c80a1014e01bc159907f1d4a0b1c82e82bb1fae18248c7822102220e0a05cc0590142029c03782b320fe3a9415d8fd7058e417482c80091b4e00bc07180d101e20bc407c8114814f01bc02c80a1014e1d8475240a780b202840048da7005e41642a1820f0f021d14071904f02aa0f84000406f840e01640508009001a01bc0f3838b04aa029c057c3e1209d029e004800d040e0164050806f03ce098c14680af00a20e2c2a182550722008c07180b901a2534415982f10e8e0cdc41a810880df002402c8b810c82269a02fc5a52352248202cc009012500fe15981470ee500ee4d3802b8786007613d8009082a1902004cb43003a00241a0401d8056016401f8009003a00ec0d583c5017e50fc04e904c80770e34910401d80b20072015c02b10c600ea02cc1f1005600ec01e8009002a4e1443188ef0dce16c2015d0fd04e6007601f8009003a02fc04e84a92099007601e808100ba0e3400a803f01ee00ec14781ab069a0b84089801d00564e3a01fc03b007a00240378017282207bc00a8e01071a0204330813900ba00fc0d5834d003a03b201fd23709ce06b201dc0f700de00ec01f80bf200a027400b403b81f600f4040830b0012380400a828f007609ec91b87c50826029c695885d035a02ca01dc38d000a016401d80cf03290166139806f00b100fe1c6803f244206aa01fc03d010201741c68015051e00240d5834d05c2044c37b803e80b30024141805f122207844f0850f13ee25dc4e686ff08b1005e02c8009168603dc07d803d051e005470093850102268409c801701aa0bd408b828b03c20d3c1c2405981260e4402c80031a99016613d825b0b52034c02c8da916a60b7c16c87a680b302846d38db71ac602fc1638b150efe20a406c85a500b210546d184810a2a112c3338cc31b05) (ReplayFast.packedGroup 6 0x1054801847d027a3f043b9929c80ef401429f8ef700ce01dc80484092006000c03c8099011602863bd872b200a088c4568fea8133380c206800c811705742a88ef70cce022c09e87728117199c23e8551253a04f47e04079881a04ca03bd00500ce19c420490030d6211ec00186171dee05744a1862680e71ac4163807680c7024c01880731ffa019c1c6828300ba1024052948b00c501ce0498031200e0e347f9901b00ce0f6c780807304c23d82039c41f0ab6150c22986530f92096c41580730aed01de2408078806f1c1434884db0d6a21b4433885b05d2179433c401980de2a048ed880306e9003e007809307220264037400f801e2d0c504400f801e1afc1c7400f907618dc31886cf0c722e9c045865b074e44540078019007a106c03b91430171003e31c80190c6e022c0078037242601d464d40998c6218dc02a883a80f7006c98940798a8e43d410c918a806302b4003c0b30036001c018814f039e02842a6911b0b8202e404940318142024c03c83e3006101e6059801b000e01ec00c80a100f2125490092d302da44a465880b680f7006c00c836300dd001e00c8db70166006c1b78099006202bc232807b0166006c0508689082e104c0038363001a2ab419080d114b90266059801b00624f84057846500f602842a5863f0132446c1b184f725ae0ec400d93e10f9605b489783cf1292105c00381a706462692059c01900360d9403740af803601bc0578365003102be209801b06de102c2a693b127bd006605080932252073405080af00320702057c0af01660ab4154801b06de0d6c03740cba1fa01ba059c0a10166024a057c03100f6028404980150196036c29a852b074602ba06dc0a101260e4c8c781388197028404980b306060e5418240b997d2017a05bc1c500dd02460bf893919cd020624f8b8920f219d4835407b803601ba039c5e300bd01461e7804e808f0a1c0ae4041a0d611fc83c401f827601040154013803e006c5cf83cb29ba032c2e9807b191a36dc023803d00c20f8c1ba80b9016e0b440108091002628ec2d740478126007e00d83cb00d20f94646822b062a53745cf85d3008e007c00883cf067a0cec159807320fa0ea400d85e30592020400ec1e102760074020c0e91aca36cc0b78db4803b0074020842100a10206164801b088625e2039c01b0196174c6668043004e01cc14d8313081a2552023c5d3003e011c040809300da1c7c00d8c8d0f4903660e7826b198d001601a800480030004249401980020062003c001000d0126000804880ef00040ba4017802e01da06bc01709350356000844081a7005c1e340d1800223a2067c001109d01ae00b806a819b000418840c98002035a061c001286d030600b89fa817f000460640bb8002038205cc01714ad02de00080b6816b000421d40b380022aea057c017157902a600083a4814f000456a409d80022fba04dc00111bd026600b81ec8117005ca5e4089802e500a042c001163501d6000808a80e7005c844406f80020a1202fc00104fd016600081f4804f005c013405180022322020c001118500ae00088ca803b000445a4017800207ca004d09706e609ea000c00900021dbc06980b8800b09440c98490800301641c88001000a0584054801d00b20c5400b891b12d209ec12d85a91416048c4f5825d0f861db40c784d500560b645a9402b803a246c4b480171416048c000841d134e016402080bb0142452c015871109821a6c15183cc8057000400b801d12d2282c13d825b0b5202ec06080a900b20cf419d909706be331c1c1818b044a05e41514017803a289400e86ab12b201641c8801d2692005c118800502c200040548059062a1aac4f589a701e6096442b4017802e09cc05c40178d560004054801d00b20c549a489eb12d2215c3e1876d211e06344ed816702d6286c3538d06800301641c8801705be00041ba4017802e00ac02c800107222e0412d801d062a10f406f8890802f002402c801717020074028839116e600041b88b9323262bb46838241047e457c16586db0186113c4504051802e0144146805905b60e44000801d014242344d392d709ee10da028c0590012005c1c8833b059600048af801d000a0be418986f700a200ac252806f02c22fec64a809d08124b5c835405180120f9402c801705f20e4400e83150752078450a89eb0842246a00bc059228a000602c8001051a2e0400b82a500e60be41c8911f00a2135400e82c900be25a2039c017000201641c88737223e01441d6865909aa00744b4844f00bd014602c80a10835000602c8b81002e0a9416f82dd01a6096c1c887371b6e09c4000833b05fe0eb421e80590142014421b82530902014a028c01d134d000602c8b8101a6005c1c8873704e20a946db801d065e09f4843800100120f92000c05901420004002802b00a206ca00bc00923260164050869d00e60d6c13d8b7318ca2e4ca5080b506be177c13485dd0bb20a8429d8db7003a01640508001000a4b8c1d0801704a606ca039c69d0012464c02c812d06aa0d6c042401da35201641c881f1003a00245b9401d83e200745e9805906ea0b2c19d8b8104b616a40788009018210041c1873118ea32b2015c059072200ac4fc406f8242000202fc00502c227ac387891b1806270c5058123146226fc5b581e080af3fec2f48ffc80a3)) (q (ReplayFast.packedGroup 6 0x2c003836300260e44001801906321f2c4ea4005802a00ac00289a68003002c1b38803005625a400089a6800f005448d40058002077c004800d144900060058001003602ac0c1808f072200141b28013051e005c01c87dd0849000622680110016000400386cf001e0d6c211881d003a0782000c6bf025a060c01d839105be00041b5401f86c60e440e48012801b003401580ab03221d6450d918314050076018844916d9006e005804f011d00662538012802f41fc1b18752802b43f400540139386004c87e801880270e1c0054005851e00141258214800b000c01883cf03860854234801307c6128400a801b20e60014048876b00e640ec204906a800b000c01880fd08d212841e783e30036005c839841501021ac40028faf01aa511c00583671645006e33985e9096640b200bc01720e61dac56784151c9100560018215006211a42508013038619dc00d80c5002a01043b584151271006e00182150cee0a3c01883e30cea40c4009803501fa070c106843101fe0414081877920d200a4848861304c23de49908ae904b60bc415681c504f5005e839903b08122b3a00ac6750cee0314820840920f1004e0ae804b008e19d4758400980120582008c00901090036004805e801701bc004c0090e2600bc016400980160e440498003001643f400d8db7134e00540438009003620740778b6c801701f401383a1011a005c00684f70812002c1cd81c72522021c4a880270742023400b800d09ee1024005839b038e45d404392e5061e122a005c017001a002c1ba801305ba0acc6db84f7001201a483e8011051a111a008c08d0676009c0348011079e002400d85e311ba0b2400f4013802e009c006800b06ea13dc20483a3009a042c041400b804e0e8c86180171b6e004c1658b51011a003426a8009003623d4695800a8027005c1ba400d801a007400988f50005004e006801d002e016401383a3010e005c009833b164e02eca39827704d6030200ec0270746005c009802500b202ea006c08d11ea36dc004802700360084011907d001a004400983cf0bc60f9416283a922ce0b2419e82b30039008e00b8003065a0dd2006c021001a0e34900400d8126008401383e5004e0efc0a79149219a002400d841b07420e8c02680170026016400688dd0de6008c03581e30411008619d84b0802f005c0308092802f0e4400b82df004e01a4026803307c9005e0268017012e008200bc2b3002e476c03493830036002403d82dd20fa00dc1468978806f009c03483e50752021c18a8011079e002400d85e3214e0072019c021066a066c11688e2802f009c03483e5010e0e84009801716a60a5c16f821b004a035c4258a9b12ea128a00bc0872706476c00d800900f60b2419e90a9214e24c44d3825300a62db423f80171641009e05f803703ae00f401380cd00e200dc00882db001200cc01f8409008623740438313016a071c0df81cf02960fe41fa80d304ee2d4c022404380e200dc254809b0012006c4cb881c807f01c4008803f12aa02d201fc03311ba01c400880b50ba6056c0324033859600f2013c03d065a0b6c01f82f10566002400d85e305ce009c6a08d651b6a010c01983b90532447c6bd40438012006c2f182e7004e35046b28db51b0a43d401987e507721de428f8d7b0f3a08d4148403f806e01c4254403d817e429401bc71700e201b405a8010802b005411c40278012006c2f18db51a82366c6b2858503a9008e04f80a30151008619e871716be0cf2004c009004201841e940219686002601b808f0126002402180bd010e009c011802d04f608940a58717198d00261c8808d0042010c19d8009032e021c06c827a806f010c03a80930186027404a808f005a032438b871d0151008e046833a802f014c338881c801b006c08c86131246009c02a8a13002d002e534895b14822964518892a8007024c147809300c6000c005866700ce013c141805d00b6003406582c9101e0122006c071010e00da005c06700c6024c0058023001a3bd47fd8e1907b605ba006c00d010e4c9c0388067006f0e3401e801501120b22006c037014e00340f04037871a033a011c40d071a002c01880571dea05840338ffb07b6151c01880571fd2156c2b9882f21ce00f40308075053a3e0a006c4092915002e03380310b0a00340588eff0a7e0e341ed83e716f63bcc2ad81770ae61f5c41583ef0f92002c406400d80ce00c40068255004619ec69583db018e0a344158def0f92114c1c68e16804700341288067007a085420a91b900463e2c80b876100ea0574a23847d1415008e1e785850bd2008c06386ab106a1e0c01b864305660bac399803502b900de504807f02c10036033800d006e387c20a90170ec2057423e8a5d2916296201bc547034500362f483db056243b2001c07700063fd42c28ef7200a31f4033803102ba00d401f8183001a4c1c3bc80510cce19c43358aad00f23ffc239926d079e0f8c7f580370de901e61e086ab043d00de3f880350b0a04142428457006e087a028d0051dee057401a80311fea00fc0c1800d260e1dec395853f00ce088c1c68fea801b3bdc12a81b92426003201fc06700f23bdc0ae9005007e40240288396807f3bdc0b8800d02ba00d4802853f006202840b2820f007e1a5a03ccef702e200340ae90050a7e019c3338aad0aa2) (q (ReplayFast.packedGroup 1 0x6006801500120004079800512d2000c383800b000e0d8c00987cb0c4604944e788a306b2276c68782890f521aca006c0151415000e000800512de) (ReplayFast.packedGroup 0 0xa0054005800712d200040f08ce5003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33968 : (runProg 6 (evenMask 217) (s33968,get4 s33968 0) p33968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h48 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R (R Z7668 u104 104) u108 108),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6219,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z6939 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4190 u20 20) u84 84) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5538 u48 48),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2155,(R Z6468 u104 104),Z2155,Z2155⟩,⟨Z3110,Z7081,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4917 u48 48) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1377,(R Z5828 u48 48),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6674 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z7236,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z5165 u106 106),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6036,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),Z6806,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,Z7425,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R Z7778 u104 104),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5307 u20 20) u48 48) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1980,Z6262,Z1980,Z1980⟩,⟨Z2981,Z6980,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4246 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R (R Z5634 u48 48) u106 106),Z1268,Z1268⟩,⟨Z2246,(R Z6583 u108 108),Z2246,Z2246⟩,⟨(R u127 Z3163 127),(R (R Z7153 u104 104) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,(R (R (R Z4936 u20 20) u76 76) u84 84),Z471,Z471⟩,⟨Z1404,(R (R Z5848 u48 48) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2521 49),Z6700,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3300 127),(R Z7274 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z6084 u108 108),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨Z2757,(R (R Z6864 u104 104) u108 108),Z2757,Z2757⟩,⟨Z3557,(R (R Z7469 u104 104) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R Z7816 u116 116),(R u65 Z67 65)⟩,⟨Z1064,(R (R Z5369 u48 48) u86 86),Z1064,Z1064⟩,⟨(R (R Z2051 u38 38) u48 48),Z6302,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z3013,(R Z7021 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1302,Z5731,Z1302,Z1302⟩,⟨Z2318,Z6615,Z2318,Z2318⟩,⟨(R u94 Z3212 94),Z7176,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5009 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1468 u30 30),(R Z5869 u48 48),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6726 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,Z7292,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1801,Z6136,Z1801,Z1801⟩,⟨(R Z2801 u86 86),Z6889,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3617,(R Z7571 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7835 u108 108),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z5406 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,(R Z6424 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z7045,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4879 u48 48),Z349,Z349⟩,⟨Z1328,(R Z5779 u48 48),Z1328,Z1328⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6643 u104 104) u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3244 63),Z7215,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z589,(R (R Z5062 u20 20) u84 84),Z589,Z589⟩,⟨(R u94 Z1536 94),(R Z6003 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2610 49),Z6756,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7341,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5258 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1838,Z6168,Z1838,Z1838⟩,⟨Z2855,Z6911,Z2855,Z2855⟩,⟨Z3680,(R Z7626 u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R Z7672 u104 104),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5293 u20 20) u84 84) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6227,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u113 Z2947 113),Z6945,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4202 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1236,(R Z5566 u106 106),Z1236,Z1236⟩,⟨Z2212,(R Z6482 u116 116),Z2212,Z2212⟩,⟨(R (R Z3121 u108 108) u116 116),Z7109,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R Z5832 u48 48),Z1387,Z1387⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6680 u108 108) u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3268 63),(R Z7260 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5174 u48 48) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6051,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,Z7430,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R Z7788 u108 108) u116 116),Z35⟩,⟨(R Z964 u84 84),(R (R Z5311 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,Z6272,Z2015,Z2015⟩,⟨Z2988,(R Z7006 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z247,(R Z4634 u48 48),Z247,Z247⟩,⟨Z1282,(R Z5659 u48 48),Z1282,Z1282⟩,⟨Z2256,(R Z6591 u116 116),Z2256,Z2256⟩,⟨Z3175,(R Z7158 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z480,(R (R (R Z4945 u76 76) u86 86) u106 106),Z480,Z480⟩,⟨Z1413,(R Z5853 u48 48),Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R Z6708 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R Z7278 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z719,(R (R (R Z5205 u20 20) u84 84) u86 86),Z719,Z719⟩,⟨Z1765,(R Z6092 u116 116),Z1765,Z1765⟩,⟨Z2775,(R Z6868 u104 104),Z2775,Z2775⟩,⟨Z3570,(R Z7473 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3830,(R Z7822 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1072 u86 86),(R (R Z5375 u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6324 u104 104),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R Z3017 u106 106),(R (R Z7028 u108 108) u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4778 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1311 u30 30),(R Z5743 u48 48),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2329,Z6623,Z2329,Z2329⟩,⟨(R u94 Z3218 94),(R Z7185 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5038 u48 48) u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1479 94),Z5955,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2550 49),Z6731,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,(R Z7304 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5234 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u97 97),Z6148,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2814 63),Z6895,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7576,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R Z7841 u116 116),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R (R Z5413 u48 48) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6432 u108 108),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3074,Z7049,Z3074,Z3074⟩⟩,⟨⟨Z366,(R Z4887 u106 106),Z366,Z366⟩,⟨(R u94 Z1332 94),(R Z5783 u48 48),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2377,(R Z6651 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z7222 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5069 u20 20) u48 48) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1545 94),(R Z6012 u108 108),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2635 113),Z6762,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,(R (R Z7378 u104 104) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5263 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,Z6184,Z1886,Z1886⟩,⟨Z2871,Z6915,Z2871,Z2871⟩,⟨Z3691,Z7652,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R (R Z7679 u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z889,(R (R (R Z5297 u20 20) u84 84) u106 106),Z889,Z889⟩,⟨(R u102 Z1960 102),Z6234,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2956 113),(R Z6964 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4214 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1257,(R Z5581 u48 48),Z1257,Z1257⟩,⟨Z2235,Z6491,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z7113 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5839 u48 48) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z6686 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7265 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z5183 u48 48),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6068,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2733 113),Z6827,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,Z7453,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R Z7795 u116 116),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5333 u86 86) u106 106),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z6280,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,(R Z7011 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z270 u38 38),(R Z4678 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1287,(R Z5698 u48 48),Z1287,Z1287⟩,⟨(R Z2263 u48 48),Z6599,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3194,(R (R Z7164 u108 108) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z502,(R (R Z4972 u76 76) u106 106),Z502,Z502⟩,⟨Z1427,(R Z5858 u48 48),Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z6714,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R Z7283 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5211 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,Z6100,Z1787,Z1787⟩,⟨(R Z2779 u38 38),(R Z6874 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3579,(R Z7481 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R (R Z7826 u104 104) u108 108),(R u1 Z91 1)⟩,⟨Z1083,(R Z5380 u86 86),Z1083,Z1083⟩,⟨Z2095,(R Z6339 u116 116),Z2095,Z2095⟩,⟨(R u63 Z3030 63),Z7033,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4797 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1319 94),Z5751,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2345,(R Z6631 u104 104),Z2345,Z2345⟩,⟨(R u94 Z3223 94),Z7193,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5047 u48 48) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,Z5966,Z1490,Z1490⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6744,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3380,Z7331,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5244 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1823,Z6155,Z1823,Z1823⟩,⟨(R u127 Z2837 127),Z6900,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,Z7611,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z3879,(R (R Z7846 u108 108) u116 116),Z159⟩,⟨Z1181,Z5418,Z1181,Z1181⟩,⟨Z2139,Z6444,Z2139,Z2139⟩,⟨Z3085,Z7056,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),(R Z4894 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,(R Z5818 u106 106),Z1341,Z1341⟩,⟨(R u102 Z2389 102),(R Z6656 u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),Z7226,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5074 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z6020 u116 116),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2664,Z6777,Z2664,Z2664⟩,⟨Z3460,(R Z7382 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5267 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),Z6203,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2884 u24 24),Z6923,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3697,(R Z7657 u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,Z7684,(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R (R Z5301 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u102 Z1970 102),Z6246,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2966,Z6974,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4237 u20 20) u48 48) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,Z5605,Z1262,Z1262⟩,⟨(R Z2240 u108 108),(R Z6575 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z7117,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R Z5844 u106 106),Z1397,Z1397⟩,⟨(R u49 Z2515 49),(R Z6692 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7270,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u88 Z1650 88),(R Z6076 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2744 113),(R Z6856 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z7459,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R Z7808 u108 108),(R u65 Z63 65)⟩,⟨Z1037,(R (R Z5348 u48 48) u86 86),Z1037,Z1037⟩,⟨Z2036,Z6287,Z2036,Z2036⟩,⟨Z3004,(R (R Z7017 u104 104) u108 108),Z3004,Z3004⟩⟩,⟨⟨Z275,(R Z4746 u76 76),Z275,Z275⟩,⟨Z1292,(R Z5710 u106 106),Z1292,Z1292⟩,⟨Z2295,Z6608,Z2295,Z2295⟩,⟨(R Z3202 u30 30),(R Z7170 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4988 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5864 u48 48),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),Z6719,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z7288,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5222 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1797,Z6112,Z1797,Z1797⟩,⟨Z2790,(R Z6881 u116 116),Z2790,Z2790⟩,⟨Z3613,(R Z7486 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R (R Z7830 u104 104) u116 116),(R u1 Z104 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5399 u48 48) u86 86) u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2107,Z6404,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7038,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4855 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R Z5769 u106 106),Z1324,Z1324⟩,⟨Z2355,(R (R Z6636 u104 104) u108 108),Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z7198,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z585,(R (R Z5053 u48 48) u76 76),Z585,Z585⟩,⟨(R u94 Z1529 94),Z5995,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2596 49),Z6749,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,Z7337,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5248 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,Z6163,Z1828,Z1828⟩,⟨(R u127 Z2847 127),Z6905,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,(R Z7617 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3885,(R Z7850 u116 116),(R Z166 u20 20)⟩,⟨(R u88 Z1228 88),(R (R Z5490 u48 48) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2146,Z6460,Z2146,Z2146⟩,⟨Z3093,(R Z7075 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z393 88),(R Z4899 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R Z5824 u48 48),Z1369,Z1369⟩,⟨Z2401,Z6667,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7232,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5144 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6028,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6786 u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3488,(R Z7396 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5273 u20 20) u48 48) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),Z6212,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2912,Z6930,Z2912,Z2912⟩,⟨Z3704,Z7663,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R Z7669 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5288 u20 20) u48 48) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z6220,Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R Z6941 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5539,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),Z7095,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4919 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5829,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6675 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z7237,Z3264,Z3264⟩⟩,⟨⟨Z671,Z5167,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6038,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6811 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,Z7426,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R Z7780 u104 104),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5308 u20 20) u48 48) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1984,Z6264,Z1984,Z1984⟩,⟨Z2984,Z6981,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4250 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1271,(R Z5639 u48 48),Z1271,Z1271⟩,⟨Z2250,(R Z6584 u108 108),Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R (R Z4938 u76 76) u86 86),Z472,Z472⟩,⟨Z1406,(R (R Z5849 u48 48) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2522 49),(R Z6703 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3316,(R (R Z7275 u104 104) u116 116),Z3316,Z3316⟩⟩,⟨⟨Z715,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z715,Z715⟩,⟨(R u102 (R u98 Z1751 98) 102),Z6087,(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2766,(R Z6865 u104 104),Z2766,Z2766⟩,⟨Z3559,(R Z7470 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3823,(R (R Z7818 u104 104) u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1065,(R Z5370 u86 86),Z1065,Z1065⟩,⟨(R (R Z2052 u38 38) u48 48),Z6316,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3014 u106 106),Z7023,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4773 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1303,(R (R Z5734 u48 48) u106 106),Z1303,Z1303⟩,⟨Z2319,Z6616,Z2319,Z2319⟩,⟨(R u94 Z3213 94),Z7179,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5017 u48 48) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),(R Z5870 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2545 49),(R Z6728 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,Z7295,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5231 u20 20) u48 48) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6140,Z1808,Z1808⟩,⟨Z2806,Z6892,Z2806,Z2806⟩,⟨Z3618,(R Z7573 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7836 u108 108),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R Z5408 u48 48) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,Z6428,Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z7046 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4884 u106 106),Z353,Z353⟩,⟨Z1329,Z5780,Z1329,Z1329⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6644 u104 104) u116 116),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3247 63),Z7218,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,(R (R Z5063 u20 20) u84 84),Z590,Z590⟩,⟨(R u94 Z1538 94),(R Z6004 u104 104),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2632 113),(R Z6757 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,Z7342,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5260 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u98 Z1848 98),Z6170,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2859,(R Z6912 u108 108),Z2859,Z2859⟩,⟨Z3686,(R Z7630 u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7673 u108 108),(R u1 Z8 1)⟩,⟨(R Z886 u20 20),(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6228,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u113 Z2952 113),Z6959,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4209 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1238,(R (R Z5568 u48 48) u106 106),Z1238,Z1238⟩,⟨Z2214,Z6486,Z2214,Z2214⟩,⟨(R (R Z3122 u108 108) u116 116),Z7110,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z5833 u48 48),Z1388,Z1388⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6682 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z7262 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z5176 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6054,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2727 113),(R Z6822 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R Z7431 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R Z7789 u108 108),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R (R Z5312 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R Z6274 u108 108),Z2016,Z2016⟩,⟨Z2989,Z7007,Z2989,Z2989⟩⟩,⟨⟨Z261,Z4637,Z261,Z261⟩,⟨Z1283,Z5661,Z1283,Z1283⟩,⟨Z2257,(R Z6592 u116 116),Z2257,Z2257⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨Z483,(R (R (R Z4948 u48 48) u76 76) u86 86),Z483,Z483⟩,⟨(R Z1420 u20 20),Z5855,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2527 113),Z6711,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z7279,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,Z6095,Z1782,Z1782⟩,⟨(R Z2776 u38 38),(R Z6869 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3572,(R Z7474 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R (R Z7823 u104 104) u108 108),Z88⟩,⟨(R Z1074 u86 86),(R Z5376 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,(R Z6330 u108 108),Z2084,Z2084⟩,⟨Z3018,(R Z7029 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4780 u20 20) u48 48) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1315 94),(R Z5747 u48 48),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2342,Z6624,Z2342,Z2342⟩,⟨(R u94 Z3219 94),Z7186,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5040 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1480 94),Z5956,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2572 113),Z6736,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,Z7305,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5236 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u97 97),(R Z6150 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u63 Z2815 63),(R Z6896 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R (R Z7843 u108 108) u116 116),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R (R Z5414 u48 48) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6436,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3079,(R Z7050 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z374 u24 24),Z4889,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1333 94),(R Z5784 u48 48),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u102 Z2382 102),(R Z6652 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3251 127),Z7223,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5070 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6015,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2636 113),Z6763,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R Z7379 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5264 u20 20) u48 48) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z6186,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2876,Z6916,Z2876,Z2876⟩,⟨Z3692,(R Z7653 u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R Z7680 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5298 u20 20) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z6236,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u113 Z2958 113),Z6969,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R Z5583 u48 48),Z1259,Z1259⟩,⟨(R Z2236 u108 108),Z6492,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z7114,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5840 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R Z6687 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z7266,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,(R Z5187 u48 48),Z702,Z702⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6071,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2738 113),Z6828,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R Z7454 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7796,(R u1 Z41 1)⟩,⟨Z1025,(R (R Z5336 u48 48) u86 86),Z1025,Z1025⟩,⟨(R Z2027 u104 104),(R Z6282 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,(R Z7013 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R Z271 u38 38),(R Z4694 u48 48),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1288,Z5699,Z1288,Z1288⟩,⟨(R Z2264 u48 48),Z6600,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3199 u30 30),(R Z7165 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4975 u48 48) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1433,(R Z5859 u48 48),Z1433,Z1433⟩,⟨(R u113 Z2533 113),Z6715,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R Z7284 u108 108) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5212 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨Z2781,(R (R Z6875 u108 108) u116 116),Z2781,Z2781⟩,⟨Z3582,(R Z7483 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R (R Z7827 u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z1086,(R (R Z5393 u48 48) u86 86),Z1086,Z1086⟩,⟨Z2102,Z6343,Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R Z7034 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4798 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1320 94),(R Z5761 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2347,(R Z6632 u104 104),Z2347,Z2347⟩,⟨Z3224,Z7194,Z3224,Z3224⟩⟩,⟨⟨Z579,(R Z5048 u76 76),Z579,Z579⟩,⟨Z1492,Z5968,Z1492,Z1492⟩,⟨(R u113 Z2576 113),Z6746,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,Z7334,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5245 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1824,Z6156,Z1824,Z1824⟩,⟨(R u127 Z2840 127),Z6901,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,(R (R Z7613 u104 104) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R (R Z7847 u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R u88 Z1216 88),(R Z5460 u48 48),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2140,Z6446,Z2140,Z2140⟩,⟨Z3086,(R Z7061 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z385 88),Z4895,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1343,(R (R Z5819 u48 48) u106 106),Z1343,Z1343⟩,⟨Z2390,Z6660,Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z7229,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5081 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6023,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2668,Z6781,Z2668,Z2668⟩,⟨Z3462,(R Z7388 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5269 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z6204,Z1897,Z1897⟩,⟨(R u88 Z2889 88),(R Z6925 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3699,Z7658,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7685 u116 116),(R u65 Z24 65)⟩,⟨(R Z915 u86 86),(R (R (R Z5303 u20 20) u48 48) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6248,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2968,(R Z6975 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4238 u20 20) u48 48) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,Z5607,Z1264,Z1264⟩,⟨Z2241,(R Z6576 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7143,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),Z455,Z455⟩,⟨Z1398,(R Z5845 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2516 49),Z6695,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3297 127),Z7271,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,(R (R (R Z5195 u20 20) u84 84) u86 86),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6858 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z7461 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R (R Z7809 u108 108) u116 116),(R u65 Z64 65)⟩,⟨Z1046,(R Z5350 u86 86),Z1046,Z1046⟩,⟨Z2037,Z6288,Z2037,Z2037⟩,⟨Z3006,(R Z7018 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4747 u48 48) u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1296,(R Z5713 u48 48),Z1296,Z1296⟩,⟨Z2300,(R Z6610 u108 108),Z2300,Z2300⟩,⟨(R Z3203 u30 30),(R Z7171 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4998 u48 48) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5865 u48 48),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6722,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3328,Z7289,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5223 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,Z6120,Z1798,Z1798⟩,⟨(R u102 Z2791 102),Z6883,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3614,(R Z7487 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R (R Z7831 u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z1129,(R (R Z5400 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2108,Z6416,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7040,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1325 94),(R (R Z5770 u48 48) u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2358,(R Z6639 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R Z7199 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z586,(R (R (R Z5057 u20 20) u84 84) u86 86),Z586,Z586⟩,⟨(R u94 Z1530 94),Z5996,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2597 49),Z6751,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7338 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R (R Z5254 u20 20) u48 48) u84 84),Z758,Z758⟩,⟨Z1835,Z6164,Z1835,Z1835⟩,⟨(R u127 Z2849 127),Z6908,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,Z7622,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7852 u116 116),(R Z167 u20 20)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5509,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2148,Z6464,Z2148,Z2148⟩,⟨Z3094,(R Z7077 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z396 88),(R Z4900 u48 48),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1370,Z5825,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6668,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7233 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5149,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6031,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2672 u20 20),(R Z6788 u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3489,(R Z7416 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5274 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z6214 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2914 49),Z6931,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3718,(R Z7664 u116 116),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R (R Z7670 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5290 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,(R Z6223 u116 116),Z1917,Z1917⟩,⟨(R u113 Z2943 113),Z6942,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4194 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5547 u48 48),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2191,(R Z6474 u108 108),Z2191,Z2191⟩,⟨(R Z3119 u116 116),(R Z7100 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,Z5830,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6676 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z7257,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,(R Z5168 u48 48),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6040,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6813 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R Z7427 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R Z7781 u104 104),(R u65 Z31 65)⟩,⟨Z960,(R (R (R Z5309 u20 20) u48 48) u84 84),Z960,Z960⟩,⟨Z2001,(R Z6266 u104 104),Z2001,Z2001⟩,⟨Z2986,(R Z7002 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z239 65),(R Z4574 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R Z5647 u48 48),Z1273,Z1273⟩,⟨Z2251,Z6587,Z2251,Z2251⟩,⟨(R u127 Z3165 127),(R Z7156 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z475,(R (R Z4939 u76 76) u86 86),Z475,Z475⟩,⟨Z1407,(R Z5850 u106 106),Z1407,Z1407⟩,⟨(R u49 Z2524 49),(R Z6704 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7276 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 (R u98 Z1757 98) 102),Z6088,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2768,(R (R Z6866 u104 104) u116 116),Z2768,Z2768⟩,⟨Z3560,(R (R Z7471 u104 104) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R Z7819 u104 104),(R u65 Z69 65)⟩,⟨(R Z1070 u86 86),(R Z5371 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2053 u38 38),Z6320,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3015 u106 106),Z7026,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4774 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1304,Z5738,Z1304,Z1304⟩,⟨Z2321,(R Z6619 u116 116),Z2321,Z2321⟩,⟨Z3215,Z7180,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z531 15),(R Z5031 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R Z5871 u48 48),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2546 49),Z6729,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7298,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5232 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u97 97),(R Z6143 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2808 63),Z6893,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,Z7574,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7839,(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z5410 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6430 u108 108),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),Z7047,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R (R Z4885 u48 48) u106 106),Z354,Z354⟩,⟨Z1330,Z5781,Z1330,Z1330⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6647 u104 104),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3248 127),Z7219,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z591,(R (R (R Z5066 u20 20) u84 84) u106 106),Z591,Z591⟩,⟨(R u94 Z1539 94),Z6008,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2633 113),(R Z6759 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z7368,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6172,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2860,Z6913,Z2860,Z2860⟩,⟨Z3689,(R Z7631 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7675 u116 116),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6231,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u113 Z2953 113),Z6962,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R (R Z4210 u20 20) u84 84),Z194,Z194⟩,⟨Z1241,(R Z5573 u48 48),Z1241,Z1241⟩,⟨Z2229,Z6487,Z2229,Z2229⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7111 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5834 u48 48),Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R Z6683 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),Z7263,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z695 u30 30),Z5178,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1629 u30 30),Z6056,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2731 113),(R Z6824 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z7432,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7790 u108 108),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5327 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2022,(R Z6276 u108 108),Z2022,Z2022⟩,⟨Z2990,Z7008,Z2990,Z2990⟩⟩,⟨⟨Z268,(R Z4654 u106 106),Z268,Z268⟩,⟨Z1285,(R Z5683 u48 48),Z1285,Z1285⟩,⟨Z2258,Z6595,Z2258,Z2258⟩,⟨Z3182,Z7162,Z3182,Z3182⟩⟩,⟨⟨Z484,(R (R Z4950 u76 76) u86 86),Z484,Z484⟩,⟨Z1421,Z5856,Z1421,Z1421⟩,⟨(R u113 Z2529 113),Z6712,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z7281,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z6096,Z1783,Z1783⟩,⟨(R Z2777 u38 38),Z6870,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3575,(R Z7479 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u1 Z89 1)⟩,⟨Z1075,(R (R Z5378 u48 48) u86 86),Z1075,Z1075⟩,⟨Z2086,(R Z6331 u108 108),Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R Z7030 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4782 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1317,(R Z5748 u48 48),Z1317,Z1317⟩,⟨Z2343,Z6627,Z2343,Z2343⟩,⟨(R u94 Z3221 94),Z7189,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5042 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1481 94),Z5960,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6741 u104 104),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3375,Z7320,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5237 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1817 u97 97),(R Z6151 u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2826 63),Z6897,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7603,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z3876,(R Z7844 u108 108),Z139⟩,⟨(R u88 Z1162 88),(R Z5416 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2135 u97 97),(R Z6439 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3080,Z7051,Z3080,Z3080⟩⟩,⟨⟨(R Z377 u24 24),(R Z4890 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1334,(R Z5785 u48 48),Z1334,Z1334⟩,⟨(R u102 Z2383 102),(R Z6654 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3252 127),(R Z7224 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5071 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6016,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2645 u116 116),Z6764,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3456,(R (R Z7380 u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5265 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z6188,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),Z6917,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3694,(R Z7655 u108 108),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R Z7681 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5299 u20 20) u48 48) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u102 (R u98 Z1968 98) 102),Z6242,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨Z2961,Z6970,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4230 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R Z5601 u106 106),Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z6571,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7115 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z5841 u106 106),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z6688 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z7267 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z5188 u48 48),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6072,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2739 113),(R Z6851 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7457,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7798 u104 104) u108 108),(R u1 Z43 1)⟩,⟨Z1026,(R Z5337 u86 86),Z1026,Z1026⟩,⟨(R Z2028 u104 104),(R Z6283 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2998,Z7014,Z2998,Z2998⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1290,(R Z5702 u48 48),Z1290,Z1290⟩,⟨(R Z2265 u48 48),(R Z6603 u104 104),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R Z3200 u30 30),(R Z7166 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4976 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5860,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),Z6716,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7285 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R u102 Z2782 102),(R Z6876 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3589,Z7484,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,(R Z7828 u104 104),(R u1 Z101 1)⟩,⟨Z1095,(R Z5394 u86 86),Z1095,Z1095⟩,⟨Z2104,Z6344,Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R Z7035 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4822 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1321 94),(R Z5764 u48 48),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2348,(R (R Z6634 u104 104) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z7195 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z580,(R (R Z5051 u48 48) u76 76),Z580,Z580⟩,⟨Z1499,Z5980,Z1499,Z1499⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6747,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3395,Z7335,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5246 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,(R Z6159 u116 116),Z1825,Z1825⟩,⟨(R u127 Z2841 127),Z6902,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R (R Z7615 u104 104) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z7848 u108 108),(R Z164 u20 20)⟩,⟨(R u88 Z1217 88),Z5462,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2142,Z6448,Z2142,Z2142⟩,⟨Z3087,Z7067,Z3087,Z3087⟩⟩,⟨⟨Z390,Z4896,Z390,Z390⟩,⟨Z1364,(R Z5820 u106 106),Z1364,Z1364⟩,⟨(R u102 Z2394 102),(R Z6663 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z7230,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5084 u48 48) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6024,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2669 u20 20),Z6784,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3464,(R Z7390 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1899 102),(R Z6207 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u88 Z2900 88),(R Z6927 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3701,(R Z7660 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7687,(R u65 Z25 65)⟩,⟨Z917,(R (R Z5304 u20 20) u84 84),Z917,Z917⟩,⟨Z1977,Z6258,Z1977,Z1977⟩,⟨Z2977,(R Z6977 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4239 u20 20) u48 48) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R Z5613 u48 48),Z1265,Z1265⟩,⟨Z2244,Z6579,Z2244,Z2244⟩,⟨(R u127 Z3154 127),Z7144,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R (R (R Z4934 u20 20) u76 76) u84 84),Z459,Z459⟩,⟨Z1400,(R Z5846 u106 106),Z1400,Z1400⟩,⟨(R u49 Z2517 49),Z6696,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3298 127),(R Z7272 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6082 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6861,Z2750,Z2750⟩,⟨Z3553,(R Z7465 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3814,(R Z7810 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1048,(R (R Z5359 u48 48) u86 86),Z1048,Z1048⟩,⟨Z2040,Z6290,Z2040,Z2040⟩,⟨Z3009,(R (R Z7019 u104 104) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u102 Z282 102),Z4763,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1297,Z5727,Z1297,Z1297⟩,⟨Z2303,(R Z6611 u108 108),Z2303,Z2303⟩,⟨Z3208,Z7172,Z3208,Z3208⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5004 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5866,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2541,Z6723,Z2541,Z2541⟩,⟨Z3351,(R Z7290 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5224 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,Z6124,Z1799,Z1799⟩,⟨(R u102 Z2793 102),Z6884,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3615,Z7488,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R Z7832 u104 104),(R u65 Z116 65)⟩,⟨Z1142,(R (R Z5401 u86 86) u106 106),Z1142,Z1142⟩,⟨Z2109,Z6420,Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z7041,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4864 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1326 94),Z5774,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2367,(R Z6640 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z7200,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z587,(R (R Z5058 u20 20) u84 84),Z587,Z587⟩,⟨(R u94 Z1532 94),Z5999,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2598 49),Z6752,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7339,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5255 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1836,Z6166,Z1836,Z1836⟩,⟨(R u127 Z2850 127),Z6909,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3668,(R (R Z7624 u108 108) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4122 u20 20) u84 84),Z174,Z174⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5517 u48 48),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2149,(R Z6465 u104 104),Z2149,Z2149⟩,⟨Z3096,Z7078,Z3096,Z3096⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6671,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7234,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5152,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6032,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2673 u20 20),(R Z6790 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3491,Z7421,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5275 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),(R Z6215 u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2920 49),Z6934,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,Z7665,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3730,(R Z7671 u104 104),(R u1 Z6 1)⟩,⟨Z864,(R (R (R Z5292 u20 20) u84 84) u106 106),Z864,Z864⟩,⟨(R Z1923 u97 97),Z6226,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2946 113),(R Z6943 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4198 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R Z5562 u48 48),Z1235,Z1235⟩,⟨Z2210,(R Z6476 u108 108),Z2210,Z2210⟩,⟨(R Z3120 u108 108),Z7106,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1383,Z5831,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6679 u108 108) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7258 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z5172 u106 106),Z689,Z689⟩,⟨Z1606,Z6044,Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6816,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R Z7429 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3773,(R Z7787 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z961,(R (R Z5310 u20 20) u84 84),Z961,Z961⟩,⟨Z2002,Z6270,Z2002,Z2002⟩,⟨Z2987,(R Z7004 u108 108),Z2987,Z2987⟩⟩,⟨⟨Z244,(R Z4622 u106 106),Z244,Z244⟩,⟨Z1274,(R Z5648 u48 48),Z1274,Z1274⟩,⟨Z2252,Z6588,Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R Z7157 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,(R (R Z4942 u76 76) u86 86),Z478,Z478⟩,⟨Z1410,(R Z5852 u106 106),Z1410,Z1410⟩,⟨(R u113 Z2525 113),(R Z6707 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7277 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R (R Z5204 u20 20) u48 48) u84 84) u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z6091 u116 116),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R Z2774 u38 38),(R Z6867 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3561,(R Z7472 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3829,(R (R Z7820 u104 104) u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1071 u86 86),(R Z5374 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6323 u104 104),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R Z3016 u106 106),(R Z7027 u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1308,(R Z5739 u48 48),Z1308,Z1308⟩,⟨Z2326,(R Z6620 u116 116),Z2326,Z2326⟩,⟨(R u94 Z3216 94),(R Z7181 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5032 u48 48) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),Z5938,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2548 49),Z6730,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z7302 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5233 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u97 97),(R Z6144 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2811 63),(R Z6894 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R Z7575 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7840 u116 116),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R (R Z5412 u48 48) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6431 u108 108),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3071,(R Z7048 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z364,(R Z4886 u106 106),Z364,Z364⟩,⟨(R u94 Z1331 94),Z5782,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u102 Z2376 102),(R Z6648 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),(R Z7220 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R (R Z5068 u20 20) u84 84),Z618,Z618⟩,⟨(R u94 Z1542 94),(R Z6011 u108 108),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2634 113),(R Z6761 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7377 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5262 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z6176,Z1871,Z1871⟩,⟨Z2870,(R Z6914 u116 116),Z2870,Z2870⟩,⟨Z3690,Z7632,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R Z7678 u108 108),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1958 102),Z6232,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),Z6963,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4211 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1242,(R Z5577 u48 48),Z1242,Z1242⟩,⟨Z2230,Z6488,Z2230,Z2230⟩,⟨Z3124,Z7112,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R Z5838 u106 106),Z1390,Z1390⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6684 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),Z7264,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z5179 u48 48),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6067,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2732 113),(R Z6826 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,Z7433,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z7794 u116 116),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5329 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),Z6278,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2991,(R Z7009 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4658 u48 48) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1286,(R (R Z5689 u48 48) u106 106),Z1286,Z1286⟩,⟨Z2262,Z6596,Z2262,Z2262⟩,⟨Z3188,(R Z7163 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z491,(R (R Z4962 u48 48) u76 76),Z491,Z491⟩,⟨Z1424,(R Z5857 u48 48),Z1424,Z1424⟩,⟨(R u113 Z2530 113),Z6713,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,Z7282,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5208 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,Z6099,Z1786,Z1786⟩,⟨(R Z2778 u38 38),Z6873,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3578,(R (R Z7480 u108 108) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R (R Z7825 u104 104) u108 108),(R u1 Z90 1)⟩,⟨Z1082,(R Z5379 u86 86),Z1082,Z1082⟩,⟨Z2093,Z6336,Z2093,Z2093⟩,⟨(R u63 Z3025 63),Z7032,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4795 u48 48) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1318,(R Z5749 u48 48),Z1318,Z1318⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨(R u94 Z3222 94),Z7190,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5043 u48 48) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),Z5964,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2574 113),Z6742,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,(R Z7325 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5243 u20 20) u48 48) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R Z6152 u108 108),Z1818,Z1818⟩,⟨(R u127 Z2834 127),Z6899,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,Z7604,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7845 u108 108),Z141⟩,⟨Z1171,(R Z5417 u86 86),Z1171,Z1171⟩,⟨Z2137,Z6443,Z2137,Z2137⟩,⟨Z3083,Z7052,Z3083,Z3083⟩⟩,⟨⟨Z380,Z4891,Z380,Z380⟩,⟨Z1338,(R Z5817 u106 106),Z1338,Z1338⟩,⟨(R u102 Z2388 102),(R Z6655 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),Z7225,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5072 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1549 94),(R Z6019 u116 116),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2652,(R Z6772 u104 104),Z2652,Z2652⟩,⟨Z3458,(R Z7381 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5266 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z6200,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2883 u24 24),Z6920,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3696,Z7656,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R Z7682 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5300 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6244,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2965,Z6973,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4234 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1261,(R Z5604 u48 48),Z1261,Z1261⟩,⟨(R Z2238 u108 108),Z6572,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z7116,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5843 u48 48) u106 106),Z1395,Z1395⟩,⟨(R u49 Z2514 49),(R Z6691 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7269 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z5189 u48 48),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u88 Z1649 88),(R Z6075 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2743 113),Z6854,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R Z7458 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R (R Z7800 u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z1032,(R Z5341 u86 86),Z1032,Z1032⟩,⟨Z2029,Z6286,Z2029,Z2029⟩,⟨Z3002,(R Z7016 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z273 u38 38),(R Z4737 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1291,(R Z5704 u48 48),Z1291,Z1291⟩,⟨(R Z2267 u48 48),(R Z6604 u104 104),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3201 u30 30),Z7168,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4987 u48 48) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),(R Z5863 u48 48),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2536 113),Z6718,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7286 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5218 u20 20) u48 48) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨(R u102 Z2787 102),Z6880,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3591,Z7485,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7829 u104 104),(R u1 Z103 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5397 u86 86) u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2105,Z6347,Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z7036,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4854,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1323,Z5765,Z1323,Z1323⟩,⟨Z2354,(R (R Z6635 u104 104) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R Z7197 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z581,(R (R Z5052 u48 48) u76 76),Z581,Z581⟩,⟨(R u94 Z1527 94),Z5984,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2594,Z6748,Z2594,Z2594⟩,⟨Z3397,(R Z7336 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5247 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,(R Z6160 u116 116),Z1826,Z1826⟩,⟨(R u127 Z2846 127),Z6904,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,(R Z7616 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3882,(R Z7849 u116 116),(R Z165 u20 20)⟩,⟨(R u88 Z1218 88),(R Z5469 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2143,Z6458,Z2143,Z2143⟩,⟨Z3091,Z7070,Z3091,Z3091⟩⟩,⟨⟨(R u88 Z391 88),Z4897,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,(R Z5821 u106 106),Z1366,Z1366⟩,⟨(R Z2397 u106 106),(R Z6664 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R Z7231 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5098 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6027,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2670 u20 20),Z6785,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3465,(R Z7395 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5271 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z6208 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6929 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3703,(R Z7662 u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R Z7777 u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z937,(R (R Z5305 u20 20) u84 84),Z937,Z937⟩,⟨Z1978,Z6260,Z1978,Z1978⟩,⟨Z2978,(R Z6979 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4242 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5628 u48 48),Z1267,Z1267⟩,⟨Z2245,Z6580,Z2245,Z2245⟩,⟨(R u127 Z3162 127),Z7151,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z469,(R (R (R Z4935 u20 20) u76 76) u84 84),Z469,Z469⟩,⟨Z1401,(R (R Z5847 u48 48) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6699,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R (R Z7273 u104 104) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6083 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R Z6863 u104 104),Z2753,Z2753⟩,⟨Z3555,(R Z7468 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R Z7815 u116 116),(R u65 Z66 65)⟩,⟨Z1063,(R Z5363 u86 86),Z1063,Z1063⟩,⟨Z2049,Z6292,Z2049,Z2049⟩,⟨(R Z3012 u106 106),(R Z7020 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z284,(R Z4764 u48 48),Z284,Z284⟩,⟨Z1298,(R Z5728 u48 48),Z1298,Z1298⟩,⟨Z2304,(R Z6612 u108 108),Z2304,Z2304⟩,⟨(R u94 Z3210 94),Z7173,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z512,(R (R Z5008 u48 48) u76 76),Z512,Z512⟩,⟨Z1447,Z5867,Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6724 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z7291 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5225 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,Z6135,Z1800,Z1800⟩,⟨(R u102 Z2796 102),Z6886,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3616,Z7569,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7833 u108 108),(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R (R Z5404 u48 48) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,(R Z6423 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z7044,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1327 94),(R Z5775 u48 48),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6641 u104 104) u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3242 63),Z7201,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z588,(R (R Z5059 u20 20) u84 84),Z588,Z588⟩,⟨(R u94 Z1533 94),Z6000,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2609 49),Z6755,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R Z7340 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5256 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1837,Z6167,Z1837,Z1837⟩,⟨(R u127 Z2852 127),(R Z6910 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3670,(R Z7625 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z180,(R Z4174 u48 48),Z180,Z180⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5518,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2152,(R Z6467 u104 104),Z2152,Z2152⟩,⟨Z3101,Z7080,Z3101,Z3101⟩⟩,⟨⟨Z406,(R (R Z4905 u76 76) u86 86),Z406,Z406⟩,⟨Z1376,Z5827,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6672,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7235 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5153 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6035,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z6791,Z2700,Z2700⟩,⟨Z3493,Z7422,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5276 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1907 102),(R Z6216 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2921 49),Z6937,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R Z7667 u104 104),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33968 ok33968)
