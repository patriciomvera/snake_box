import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 8117414160427787976742) (lf 57349)) (node (lf 1008911880453062800) (lf 864786790262095896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532684431) (lf 1080987069696442446) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 7305541231908302716936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885787659) (lf 131952335257616) (lf 1044953867785797680) (lf 2885787659)) (node (lf 15772115115) (lf 6863008536317934354460) (lf 15772115115) (lf 15772115115)) (node (lf 53332287332377) (lf 1044957718224109576) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 1062924286098341896) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1204243) (lf 131954281570368) (lf 972892974139195472) (lf 1204243)) (node (lf 1107989974220161174) (lf 8265123222106065813544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 860280998456541222) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1098955282677628940) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 819734302656217104) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 8265123229802647207990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 1098987168514957382) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 846767993437601828) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335431) (lf 3375457) (lf 972870983906426922) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 963875879145439256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222074355730) (lf 1135030259721961556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 666607517010395144) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930116) (lf 819744752848519196) (lf 972875381953134642) (lf 1206980094371930116)) (node (lf 91276186993368266130636814) (lf 8265069172313467502620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1794139) (lf 990868890211549196) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1044909887320621064) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190509587) (lf 1008923975214694486) (lf 9002984000946279481426) (lf 46731190509587)) (node (lf 33539064487979) (lf 837765193840148526) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 1004423674591936554) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 8560054943508725055508) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 9150449830861283524624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 8043744288718243676218) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 122610042732624) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 129749620228132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3244397) (lf 118753161838640) (lf 1220741)) (node (lf 57727112241189) (lf 16106815512) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327403610133) (lf 1135039062526099552) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250566740) (lf 972852292208590856) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154255887) (lf 1134999476013858856) (lf 115454224498744) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 1117024659453181980) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555817045) (lf 81370236452884) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 7969660049559096819724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659591) (lf 819734300642705424) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311931) (lf 1008901980485746734) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 120952655151152) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 81369229623316) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1080981567977472016) (lf 1319067) (lf 1319067)) (node (lf 12101532535098593296392) (lf 1008911876090396736) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 200119438647402) (lf 990907373118521426) (lf 200119438647402) (lf 200119438647402)) (node (lf 3506491) (lf 1098987168514752548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 945866977925742640) (lf 22541666230281)) (node (lf 57728185999369) (lf 6862945485923151052828) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798002144061571222) (lf 801715506838388744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 909801896485978120) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175837705) (lf 864791188308672547) (lf 1044938474622943292) (lf 26939175837705)) (node (lf 16376103090) (lf 8043645199630836695080) (lf 16376103090) (lf 16376103090)) (node (lf 16980353243) (lf 12818251812) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 990868890009862156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252200188107210760) (lf 1080949682139791376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548445) (lf 7600923349557583544374) (lf 1548445) (lf 1548445)) (node (lf 6912794663) (lf 105015977574460) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 972858889278717972) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 981870486713761816) (lf 2214830105) (lf 2214830105)) (node (lf 1663117) (lf 9298276011418640646208) (lf 1663117) (lf 1663117)) (node (lf 16980484325) (lf 1062970465587028060) (lf 16980484325) (lf 16980484325)) (node (lf 3260747) (lf 1098999263142838308) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 909818389563260966) (lf 548869)) (node (lf 417827) (lf 131953072652312) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 1135039061318139982) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124990184) (lf 7969624018563054534664) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11476770955) (lf 95662008287256) (lf 1062970465587003440) (lf 11476770955)) (node (lf 15906201741) (lf 7084387479601361141788) (lf 15906201741) (lf 15906201741)) (node (lf 8120967257) (lf 860278797688422412) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456473) (lf 8117414143935113560072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570207763) (lf 1135012670153392192) (lf 1098993765584617552) (lf 5570207763)) (node (lf 35737953558553) (lf 9150593959243499175976) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537184) (lf 860290894061338662) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056383) (lf 8560262104693537964044) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 9297978747454954586128) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441922748) (lf 1117024661198012470) (lf 140750441922748) (lf 140750441922748)) (node (lf 132506789388457) (lf 972888583004946506) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 93461709930532) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3490145) (lf 8560280135584721895466) (lf 1089541)) (node (lf 100616656707719) (lf 1116998268757737496) (lf 100616656707719) (lf 100616656707719)) (node (lf 133055538446547) (lf 1080983771698380886) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315699) (lf 8559955857719852957704) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 981874339434151964) (lf 1098976173398556722) (lf 10537246859)) (node (lf 855780147877691534) (lf 1008892084881096732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 1044957718492545036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 9002956938666584981512) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187346) (lf 131956025802787) (lf 9003002018643323879512) (lf 10182981046451145187346)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 12818251824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 891794094777827348) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615890572) (lf 8043708236831480463376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126458200121478) (lf 1080987068354265146) (lf 126458200121478) (lf 126458200121478)) (node (lf 16846266603) (lf 127556167467088) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 103358120001572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 134148203675696) (lf 9597689991)) (node (lf 31338833174537) (lf 131955757334552) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426781003799) (lf 115461539487826) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028069) (lf 1098953083654012936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 864786796906020910) (lf 129749620490296) (lf 9731956871)) (node (lf 12550856883) (lf 9150368779262130241576) (lf 12550856883) (lf 12550856883)) (node (lf 51133398294557) (lf 972882532805312532) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 891789696731217932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 79170474541072) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 1080981569990737966) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 891817741525762098) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 1062930883168108564) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 9150566924451595370512) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 1080981571198697536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 1062964968028889170) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 118753162035236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 1062960569982206000) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 1080956280014962716) (lf 127554691580040) (lf 127554691580040)) (node (lf 53332287348821) (lf 909832137216704520) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 990866690986606600) (lf 16577880279) (lf 16577880279))) (node (node (lf 82208726765350394861289480) (lf 131953610481718) (lf 972886377069412422) (lf 82208726765350394861289480)) (node (lf 16376103060) (lf 9298023796645367906344) (lf 16376103060) (lf 16376103060)) (node (lf 139103322218653) (lf 111057050353700) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 801717704855011340) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 7084306408210998558736) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8265006136212335362102) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 909835982755938374) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 1098959680724140052) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 783718697226534936) (lf 2214797329) (lf 2214797329)) (node (lf 1941725) (lf 131955220447310) (lf 1941725) (lf 1941725)) (node (lf 7449927727) (lf 1062977062656868447) (lf 7449927727) (lf 7449927727)) (node (lf 3440975) (lf 91263223595046) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 1044926379995037734) (lf 286739)) (node (lf 1315073083908046852) (lf 927841584031383576) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 6510223377) (lf 131955757334612) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 666607514057605128) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 113260637044760) (lf 1099008059235991600) (lf 13624500363)) (node (lf 15839084684) (lf 864776895999770652) (lf 15839084684) (lf 15839084684)) (node (lf 103972048137830297584173080) (lf 891789698409218060) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 141303956185305) (lf 8707754990291166740488) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 131955221094478) (lf 1098997064119550032) (lf 12013707411)) (node (lf 66524279136281) (lf 9298275998224501112872) (lf 66524279136281) (lf 66524279136281)) (node (lf 141302345474209) (lf 990896932522786854) (lf 141302345474209) (lf 141302345474209)) (node (lf 1958111) (lf 846758097832935444) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 1080966174814453776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 8265006138411358617658) (lf 614467) (lf 614467)) (node (lf 9150666052579048063144) (lf 1044946171204460618) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211559) (lf 103358119936036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 97861903990832) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 981897974504865816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133264076883) (lf 9150593984532266614870) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329415253) (lf 74770012209160) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940485) (lf 837761900606865448) (lf 1062952873400696888) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 8043744272225569259548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 81370236092436) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 8560280116893024223240) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 1135026963804553306) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 9298023799943902789678) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 111063492804656) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 990873288056373268) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 9298086833846011674640) (lf 778273) (lf 778273)) (node (lf 7047159879) (lf 927847081992372288) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 129749620613200) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 120952453529636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 909835981346619440) (lf 11208351879)) (node (lf 26940786647049) (lf 1117012562409111576) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311441748167) (lf 666607518017028104) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863588) (lf 747672310303211528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 981880387217866798) (lf 990910671452045368) (lf 13892706443)) (node (lf 16308986035) (lf 1080963977401778216) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 1044916484390510612) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 765688905688498188) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48929945346069) (lf 1134986279256260624) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091067) (lf 9150593962542034059310) (lf 16980091067) (lf 16980091067)) (node (lf 16443580645) (lf 1044932977064927282) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 846758099175309332) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 9298167898639304491024) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 1080983770221985856) (lf 15772278987) (lf 15772278987)) (node (lf 1941739) (lf 1044953867785855064) (lf 1941739) (lf 1941739)) (node (lf 3506497) (lf 134148203872292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 127550328799280) (lf 79174032212100)) (node (lf 1400875) (lf 6862972507520915324956) (lf 1400875) (lf 1400875)) (node (lf 6510288983) (lf 122604673957896) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 9002812823478508863496) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724190736521) (lf 981886984287633466) (lf 8560262136579375169606) (lf 79724190736521)) (node (lf 65424633258007) (lf 963862685006069800) (lf 65424633258007) (lf 65424633258007)) (node (lf 794719) (lf 118760074313764) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 846753701128798220) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 1080956279209656336) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 7896134305132256542774) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 972886377539240006) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 8117540251321749930004) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 92364614205464) (lf 6509830161) (lf 6509830161)) (node (lf 129757137682572) (lf 8265105228598277226574) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194319) (lf 1099008059235991647) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 1044926379994775590) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 8707854085975643488294) (lf 1204357)) (node (lf 1315106069256880132) (lf 864793387331960856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020456222141603906) (lf 1117012562409111636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 666607515399782408) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 16107462680) (lf 9002902918560800620594) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 9150449837458353291292) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354476007638) (lf 76972189941772) (lf 136354476007638) (lf 136354476007638)) (node (lf 1121531563521933528) (lf 9002920909869565952008) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013756563) (lf 123156241842260) (lf 1062977062656868432) (lf 12013756563)) (node (lf 66524279021593) (lf 1080963977804431406) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564941984) (lf 891817740988891178) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 1098959680723779604) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 864770298930003984) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 927843783457488954) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 115461539381328) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309867) (lf 115454224236580) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 108856349229104) (lf 10000343173)) (node (lf 1384489) (lf 1135020364117164056) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 9298167939321234718810) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 891787497707962376) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 131952670957608) (lf 1062958370958917688) (lf 10537246853)) (node (lf 35737416572945) (lf 9150566931048665137180) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224371956933029675162) (lf 891794096455729172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 666609714423037964) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 138554572562556) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 9150512897748741242926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 6375997488) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9002812830075578630164) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 1116971880478834704) (lf 188431) (lf 188431)) (node (lf 5973352457) (lf 1080977173152120896) (lf 5973352457) (lf 5973352457)) (node (lf 1941613) (lf 134155384815696) (lf 1941613) (lf 1941613)) (node (lf 3211577) (lf 1044938474622779428) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 990900775847247920) (lf 13356032135)) (node (lf 57727112224777) (lf 1135030259721961496) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116164807) (lf 860278797419986952) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 801715503818473480) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1116988376039227438) (lf 1044956066809086008) (lf 1187857)) (node (lf 16443220147) (lf 1080966176425066536) (lf 16443220147) (lf 16443220147)) (node (lf 12839492374438441861148) (lf 1098959680724262932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 909804095509233676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48932092846089) (lf 7600761199080276983824) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 9298276001523035996206) (lf 12953559197) (lf 12953559197)) (node (lf 2007269) (lf 122610042732600) (lf 2007269) (lf 2007269)) (node (lf 3457297) (lf 9002902902068126203924) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 783712100156669976) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 9150593972437638709312) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 1098997069152944216) (lf 16980517101) (lf 16980517101)) (node (lf 3457353) (lf 1044953867785797668) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92368641532036) (lf 89619861536784) (lf 1044950569250865200) (lf 92368641532036)) (node (lf 12550791339) (lf 8264925057125391384604) (lf 12550791339) (lf 12550791339)) (node (lf 5973401625) (lf 1004421473286946824) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077753) (lf 74772159856648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 927847087293972544) (lf 1062960569982255178) (lf 79724123619464)) (node (lf 100617327796375) (lf 1134999473396285480) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 127556167467044) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 972854491232206860) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 8264925050528321617936) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 131953609834550) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274537) (lf 1044943972181205062) (lf 7047274537) (lf 7047274537)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))) (node (node (lf 15100813469) (lf 1116985074618007576) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 8265123242996786741326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 630578717843881992) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 1044926379994841126) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 8560136018197622521894) (lf 90117)) (node (lf 303139) (lf 927837185984806936) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 9150593980134220103758) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419347177) (lf 7453115184498247565320) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5033271307) (lf 1116982327450206224) (lf 1062968266563715120) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 7084369465202851627036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8120901717) (lf 1062924286098661384) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 1098953083654176776) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1543675923) (lf 1116998268757737507) (lf 990907372917112912) (lf 1543675923)) (node (lf 1107989974220062870) (lf 1080983768611373096) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332555800657) (lf 105014500917286) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056439) (lf 8117513225325939146764) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 8264961079325340647440) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268288176160) (lf 9150566945342316298294) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789404841) (lf 111063492853834) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 91264834125860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3408225) (lf 8117414162626811232298) (lf 1204363)) (node (lf 100617059377319) (lf 981890277923356696) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 136355548954708) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 7748299118475156291592) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 837759151358033948) (lf 990889780731052082) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 1080977170736201756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398278219) (lf 1004423672578670604) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1062924286098538504) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496389) (lf 131955757965398) (lf 9003002015344788996178) (lf 15944596496389)) (node (lf 32439015923739) (lf 8264979110216524578862) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 9002776801278559600660) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615939732) (lf 9298023783451228373008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 126458200178887) (lf 8265105217603160948794) (lf 126458200178887) (lf 126458200178887)) (node (lf 7315742763) (lf 120959097602128) (lf 7315742763) (lf 7315742763)) (node (lf 3309873) (lf 134148203610148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3260781) (lf 120952453529648) (lf 2617319431)) (node (lf 31339370061863) (lf 136347495596056) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045589) (lf 1135043461646352504) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 990866690986508296) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 118753162035256) (lf 5301739535)) (node (lf 11289920815357227327522) (lf 1135039057962696732) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057755) (lf 122605479264276) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 8117234002149041668108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 837748699420622864) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 131953072963630) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 127556167467056) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 972858889278521364) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 9150548910053085855760) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 131954280923200) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 1044950569250971730) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522875) (lf 111056043720740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 972888576092618800) (lf 1677860873)) (node (lf 128104447402121) (lf 7084306414808068325404) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061472918) (lf 891817738707189768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 74772159791112) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 864791194952532022) (lf 1062952873400860732) (lf 44531361882121)) (node (lf 134153036513428) (lf 8265006128515753967656) (lf 134153036513428) (lf 134153036513428)) (node (lf 14832853149) (lf 103360468844580) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 1044912086343614476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107194376) (lf 9150287701274697891856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2072765) (lf 864791189650931766) (lf 2072765) (lf 2072765)) (node (lf 16040927463) (lf 972882535489667132) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 990873288056635412) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 1008892084880637976) (lf 2214830097) (lf 2214830097)) (node (lf 15906611403) (lf 963883575726997582) (lf 15906611403) (lf 15906611403)) (node (lf 1941733) (lf 1062972122370768988) (lf 1941733) (lf 1941733)) (node (lf 3293515) (lf 765703199339659302) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 90119) (lf 3211609) (lf 945847186716491814) (lf 90119)) (node (lf 1368227) (lf 1116988373152940056) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 9298276019115222040654) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541484) (lf 8117197971152999383048) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624254603) (lf 105557411520536) (lf 1098999263142838320) (lf 13624254603)) (node (lf 15906349197) (lf 8264979100320919928860) (lf 15906349197) (lf 15906349197)) (node (lf 6510288921) (lf 860280996711710732) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283625) (lf 8560136001704948105224) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 963883580894396494) (lf 990910671452045392) (lf 5570453523)) (node (lf 66524816023607) (lf 9298167911833444024360) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 909832139229970470) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 8707836057283482812428) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 7084387473004291375120) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 1135039059707527222) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 972888576562495562) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 846770192460890148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3514795) (lf 9003056036550084984874) (lf 872488965)) (node (lf 127005875314855) (lf 1135012667535654936) (lf 127005875314855) (lf 127005875314855)) (node (lf 119861130453138) (lf 9150566962934502342742) (lf 119861130453138) (lf 119861130453138)) (node (lf 16309182643) (lf 8707529810309797806088) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155211) (lf 1134996726765027356) (lf 9003056040948131495986) (lf 1155211)) (node (lf 1071961176664260774) (lf 131951865004060) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 1062954524816015372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 8117540244724680163336) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 131956026400858) (lf 8707908156658962727000) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 864786791604420654) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 105015977410608) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 81369229557780) (lf 17249050817) (lf 17249050817))) (node (node (lf 270363) (lf 8265069165716397735952) (lf 270363) (lf 270363)) (node (lf 5973352519) (lf 9298167921729048674362) (lf 5973352519) (lf 5973352519)) (node (lf 15906726059) (lf 127550328922192) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 108856349229092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 909830483788398640) (lf 10134560903)) (node (lf 57728185999399) (lf 1117010363385823256) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426780905495) (lf 118760074371160) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980582645) (lf 747672308155727880) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745239183) (lf 864786790463569966) (lf 134148203872312) (lf 11745239183)) (node (lf 12282388627) (lf 6863008542915004121128) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605853) (lf 972858889748545556) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 76971182948364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 1008885487810838544) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 9150548926545760272430) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 105015306485810) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 1098959680723943444) (lf 3195149) (lf 3195149))) (node (node (lf 1269911) (lf 9298140877041540218896) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 9150548936441364922432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 1098993765584724050) (lf 16175177963) (lf 16175177963)) (node (lf 3408193) (lf 120952453726244) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 115454224498736) (lf 92918464454791)) (node (lf 127554691580040) (lf 9150341751067296202780) (lf 127554691580040) (lf 127554691580040)) (node (lf 5973401685) (lf 909801897895477256) (lf 5973401685) (lf 5973401685)) (node (lf 16577880247) (lf 1044909887320358920) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907356971112272592904) (lf 1135007172595253302) (lf 1044943972181082182) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 8265069178910537269288) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 12818448420) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 9002812825677532119052) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 7600815242275805528080) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 1080969475899523126) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 108864469598278) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 7969939277134040809492) (lf 3473689) (lf 3473689))) (node (node (lf 4362346521) (lf 819747494782369816) (lf 4362346521) (lf 4362346521)) (node (lf 1810573) (lf 1117005965339295822) (lf 1810573) (lf 1810573)) (node (lf 7449731119) (lf 1062977070374420584) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 846767993437683750) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 1062940778772955174) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 981884780365135896) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1513262256791076880) (lf 1117010363385823316) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986913395) (lf 6124985639985762959368) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 117658683621400) (lf 97861904039986) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 8043645193033766928412) (lf 129754989936780) (lf 129754989936780)) (node (lf 136904298930391) (lf 909832137485139980) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360920) (lf 909801896888844296) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161191059) (lf 1117005968225271886) (lf 1044956066809086032) (lf 14161191059)) (node (lf 35737953443865) (lf 7084369475098456277038) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564942040) (lf 1044940128051331110) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958079) (lf 81369229459476) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 9150422809263519252496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1080969476167958586) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 1044957722653294666) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162411) (lf 108856349163556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 990889780730806320) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1008919572671741976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327403610195) (lf 9298167937122211463254) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 801715503818375176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279629) (lf 864783498371137576) (lf 108857020432440) (lf 10537279629)) (node (lf 35737416622121) (lf 8265105201110486532124) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003407855771) (lf 860278798225293332) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 9003001974662858768392) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 131956429054048) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 927837186387722286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 111057050353712) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 1044916484390125588) (lf 17248952545) (lf 17248952545))) (node (node (lf 221207) (lf 981863889644453904) (lf 221207) (lf 221207)) (node (lf 5973270537) (lf 7896134310629814681664) (lf 5973270537) (lf 5973270537)) (node (lf 16846250155) (lf 134148203872319) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 127550328602660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 108857020432432) (lf 13355835527)) (node (lf 57727649128485) (lf 1135026961187029016) (lf 57727649128485) (lf 57727649128485)) (node (lf 135804250415315) (lf 1004384089891045384) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 1008901984982138926) (lf 1044953867785797688) (lf 11745222791)) (node (lf 133602945163411) (lf 9150404808059149271080) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718556701) (lf 1044957719029415956) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 765688907835981836) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31337759285257) (lf 6715317483540607893520) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 9298167915131978907694) (lf 12685107357) (lf 12685107357)) (node (lf 1908965) (lf 6375997496) (lf 1908965) (lf 1908965)) (node (lf 3326221) (lf 7969840197942238478356) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 1117024658647875600) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 9150566950839874437184) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 1044957723592818776) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 990907372917112868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756683911430455428) (lf 3359103) (lf 129749620490288) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 7084333436405832597532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526963769431) (lf 945830694914506760) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 846751500763332616) (lf 2039929) (lf 2039929))) (node (node (lf 88520417976457) (lf 1008908582051905594) (lf 8707836089169320017990) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 1008898681950863400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 118753631862820) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 891789697402585100) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 9150341744470226436112) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 8265069186607118663734) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 8560262109091584475156) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 963862685005709336) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 1080981572138221646) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287)) (node (lf 3260753) (lf 801731998506172454) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 846770192460939306) (lf 1335429)) (node (lf 1368103) (lf 131953878056984) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 1135026961187029076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 6936642379230459625480) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206973497100812292) (lf 136350381572120) (lf 909824986633027634) (lf 1206973497100812292)) (node (lf 26941189349391) (lf 9298023790048298139676) (lf 26941189349391) (lf 26941189349391)) (node (lf 16644776150) (lf 945832893937762316) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315186392) (lf 945830694042075144) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161240211) (lf 16106815523) (lf 1099005860212703312) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 9150404811357684154414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1153045214564909216) (lf 105014769614890) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 6936723450620822208532) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386137229) (lf 8043645186436697161744) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839118407) (lf 7896134307331279798330) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 115455096930384) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 118753161773092) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122437) (lf 3211625) (lf 111055640920112) (lf 1122437)) (node (lf 26940786663461) (lf 117653516222488) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135158293) (lf 1117024663613931610) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 909801896485879816) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1155205) (lf 1116985074618007587) (lf 1098987168514752568) (lf 1155205)) (node (lf 1369121227842846736) (lf 9298140883638609985564) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029609626) (lf 1004411578487455764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 6936642381429482881036) (lf 2072701) (lf 2072701))) (node (node (lf 1677910023) (lf 702640708586242064) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 9298086850338686091310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 115461539381296) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 846758097833099284) (lf 3187075) (lf 3187075))) (node (node (lf 516119) (lf 1134986279256752144) (lf 516119) (lf 516119)) (node (lf 7047094281) (lf 9150512907644345892928) (lf 7047094281) (lf 7047094281)) (node (lf 1639378441399517284) (lf 972892981051457618) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277113) (lf 108857020432420) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 1062958370958917680) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 136355548954648) (lf 31339370061833) (lf 31339370061833)) (node (lf 118211661586583) (lf 860280996443275272) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 74770549178376) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 1116988373153112110) (lf 1098999263142838328) (lf 9346855575561)) (node (lf 16443138197) (lf 9150422822457658785832) (lf 16443138197) (lf 16443138197)) (node (lf 15101305051) (lf 1099000914557960212) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 76971183046668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84628054144109948558278664) (lf 702640712344371216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980123837) (lf 7084387493895012302902) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 120952655151160) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 909808493958610964) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 864776894657298456) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212746) (lf 9298167925027583557696) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980517101) (lf 1098997064119607384) (lf 16980517101) (lf 16980517101)) (node (lf 3162443) (lf 1062968266563715108) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 756694357259911184) (lf 1062964968028782640) (lf 1138699)) (node (lf 11745452171) (lf 1080959578549895196) (lf 11745452171) (lf 11745452171)) (node (lf 66526426882073) (lf 990866691188293640) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 972852292208754696) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170764) (lf 105564055699520) (lf 1098989367538090058) (lf 87970662170764)) (node (lf 135801968418983) (lf 8265105207707556298792) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 127550328922148) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 990868890010124300) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 1080959577744588816) (lf 14698373275) (lf 14698373275)) (node (lf 70922862534705) (lf 1116992771199762486) (lf 70922862534705) (lf 70922862534705)) (node (lf 8121032805) (lf 1044957722384859206) (lf 8121032805) (lf 8121032805)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007))) (node (node (lf 12953329809) (lf 1134999473395925016) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644899552838074382) (lf 1080983771161509966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 6567671468958578475016) (lf 16040911023) (lf 16040911023)) (node (lf 3227987) (lf 7305757421183091310630) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8707709970787567370278) (lf 155653)) (node (lf 319523) (lf 95663149137944) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 9298167932724164952142) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837160) (lf 630578719991365640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033517067) (lf 92369915805720) (lf 1098997064119550000) (lf 5033517067)) (node (lf 12684976269) (lf 1080963976596471836) (lf 12684976269) (lf 12684976269)) (node (lf 5973385241) (lf 1098953083654496264) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 846751502105542664) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1812111379) (lf 1116998271643877440) (lf 1044950569250865232) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 9150566937645734903848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537232) (lf 860285396503117862) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056431) (lf 9002956940865608237068) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 1080963975791165456) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268019740704) (lf 1080987068085829686) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915945) (lf 111057050402890) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 972868784883023908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3440993) (lf 990885382684540970) (lf 1335443)) (node (lf 96218610196615) (lf 1008911876090232856) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953375891) (lf 138554572243028) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 7969660047360073564168) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940491) (lf 864780749122306076) (lf 1044932977064804402) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 9150512887853136592924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626206978123) (lf 1044940126306500620) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 1098953083654373384) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1117010366271782998) (lf 8560280160873489334360) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 1080966176827719726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 1044928579018416170) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 81367618945044) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 927820693713305616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117661570228358) (lf 8265123232001670463546) (lf 117661570228358) (lf 117661570228358)) (node (lf 7181262891) (lf 120952655151184) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 97861903990820) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 127550328602672) (lf 4764803079)) (node (lf 26940786663433) (lf 981902372551442456) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544200349672429731860) (lf 105015306608690) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712114419) (lf 1044909887320260616) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 837765199141748782) (lf 120952453726264) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 783718699776720936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 945837291984273428) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 9002677717688710758412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 864770297587499024) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 1116988373153251374) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 129749620613168) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 990873288056438804) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 8043744292016778559552) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 200119438647396) (lf 1044957723190165586) (lf 200119438647396) (lf 200119438647396)) (node (lf 3277117) (lf 972888576092618788) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 990902974870536240) (lf 2751602697)) (node (lf 11342758024) (lf 756690504942682140) (lf 11342758024) (lf 11342758024)) (node (lf 9076798001593970114710) (lf 891787499385962504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 945830694041813000) (lf 16712130775) (lf 16712130775))) (node (node (lf 44533509398541) (lf 864791188510081078) (lf 1098981670956695612) (lf 44533509398541)) (node (lf 16376021140) (lf 1080969474959999016) (lf 16376021140) (lf 16376021140)) (node (lf 16980386013) (lf 108864469516324) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 1062926485121531916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 7896071254737473241142) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 990895278490615868) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 1044916484390387732) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 131951864545304) (lf 4362346525) (lf 4362346525)) (node (lf 14832722061) (lf 981897974504915022) (lf 14832722061) (lf 14832722061)) (node (lf 2072813) (lf 1098999263142862940) (lf 2072813) (lf 2072813)) (node (lf 3342667) (lf 6936741474914936373286) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 972868784883367974) (lf 155655)) (node (lf 1400995) (lf 1135002771930857496) (lf 1400995) (lf 1400995)) (node (lf 5436465169) (lf 981902372551442516) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541480) (lf 8559919828922833928200) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 105564055535640) (lf 1062977062656868400) (lf 11476787339)) (node (lf 12617859212) (lf 1080966175619760156) (lf 12617859212) (lf 12617859212)) (node (lf 66526963769369) (lf 105012756086796) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283609) (lf 7969885227341442498568) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 981897979403911246) (lf 1044953867785797712) (lf 10134659219)) (node (lf 31339772715033) (lf 1117024660258488360) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471083827036192) (lf 105014501179430) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023647) (lf 9003001976861882023948) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 837748701165731856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922720) (lf 7600923351756606799930) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803241) (lf 990902975072010314) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 97859890708516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 97860293378096) (lf 1409359877)) (node (lf 100617059360903) (lf 113255335444504) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055269986450) (lf 9298140915524447191126) (lf 133055269986450) (lf 133055269986450)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 783718705078321192) (lf 9003074055346641010738) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 1116978477548601372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825607806998102042) (lf 1062926485121916940) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 8560262102494514708488) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 131956025802819) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 1080969475362652206) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 103360468844592) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 945837291111579668) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 1080977169930895376) (lf 270359) (lf 270359)) (node (lf 7047094343) (lf 1117024661466447930) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 127558314950736) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 5369167908) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 103359462211632) (lf 11208302727)) (node (lf 57727112241161) (lf 1008926169741606936) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151126) (lf 120959097626716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 747672308692598792) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892722831) (lf 927837191689322542) (lf 972892974139195448) (lf 13892722831)) (node (lf 16308953267) (lf 7084369471799921393704) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057749) (lf 1004421474092253204) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 972854491231846412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 131951059206160) (lf 14429905047) (lf 14429905047)) (node (lf 1548475) (lf 8265123225404600696878) (lf 1548475) (lf 1548475)) (node (lf 7852564517) (lf 972882534818578482) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 7305757411287486660628) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 1080987065535692816) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 9298122889031309770816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 990910678095855704) (lf 16980484331) (lf 16980484331)) (node (lf 3440961) (lf 127550328799268) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 118753162035248) (lf 92918464454789)) (node (lf 127554691580040) (lf 9297915703657241051164) (lf 127554691580040) (lf 127554691580040)) (node (lf 66526426882133) (lf 105012487913480) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849072140) (lf 864793393975787578) (lf 1098987168514834502) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 1080977171541508136) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 6375997476) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 76971183112204) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 756683907872915472) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 9150449851752004452406) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 108858027147334) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 8117513229723985657876) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 837761893560287256) (lf 6509830169) (lf 6509830169)) (node (lf 1941645) (lf 1135020364117213262) (lf 1941645) (lf 1941645)) (node (lf 16175194347) (lf 1099005860212703327) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 91264834207782) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1098969576328790054) (lf 1106053)) (node (lf 10773348921001831055364) (lf 131953609588760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 1008926169741606996) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 6272559592575707807752) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 119857706909720) (lf 972875381952938034) (lf 1155085)) (node (lf 15839232140) (lf 8265006121918684200988) (lf 15839232140) (lf 15839232140)) (node (lf 136354476007638) (lf 909804096918732812) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410315284712) (lf 7969903241739952013320) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013723795) (lf 1135020366734786638) (lf 1062970465587003472) (lf 12013723795)) (node (lf 66524816023593) (lf 819750795330633774) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976714764448) (lf 1062954526560845862) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445859000902036996286) (lf 945837291111481364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 9297996761853464100880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1876101) (lf 9150449853951027707962) (lf 1876101) (lf 1876101)) (node (lf 1117020816129425576) (lf 1062960569982378058) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195179) (lf 111055640854564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 1098976173398310960) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 131955220398104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972369429) (lf 1080987070501748826) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329300565) (lf 74770549080072) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10537279629) (lf 981877088682983464) (lf 972886377069330488) (lf 10537279629)) (node (lf 26941189333009) (lf 8265123215508996046876) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029675210) (lf 105013292957716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 9003074032256896827400) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 1117015863829921888) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 8265069182209072152622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 5369225264) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 1062930883168043028) (lf 17248952513) (lf 17248952513))) (node (node (lf 221199) (lf 1008885487811330064) (lf 221199) (lf 221199)) (node (lf 7047012361) (lf 8043708263219759530048) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 134153237332048) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 103359462211620) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3342709) (lf 945864778902454320) (lf 11208417415)) (node (lf 31338833158153) (lf 131956428505112) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804250415303) (lf 105012487553032) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147507) (lf 8560036922513145774088) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706439) (lf 131953073610798) (lf 1062968266563715128) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 9297978760649094119464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861204) (lf 1062954525352886292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 76969572433932) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 48929945329673) (lf 6862891436130552741904) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091067) (lf 1117024660661141550) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 115455096930360) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 8560136008302017871892) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 1135039057157390352) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 9298140903429819285568) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 1062968272133914712) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 1098993765584617508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368171745412) (lf 3383707) (lf 134148203872304) (lf 92368171745412)) (node (lf 10994736881380117200906) (lf 7600842270470639566876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332287348761) (lf 972852292208812040) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393785) (lf 891787497708126216) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 720655664502898824) (lf 131953878917178) (lf 990902974870585418) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 131952670310440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 120952655151140) (lf 778327) (lf 778327)) (node (lf 974943) (lf 909804095912099852) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 7084333429808762830864) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1080977172481032246) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 9002983966861419020308) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 1008898681950502936) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 9150548944137946316878) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 630578717038575624) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 91264834273318) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 93463857463338) (lf 1138823)) (node (lf 30239724216359) (lf 927847081589604376) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438002440724053245970) (lf 131956428505172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 7305577260705321746440) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930122) (lf 756694358065217564) (lf 9002920932959310135346) (lf 1206980094371930122)) (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354476007638) (lf 972882532268441612) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410180968664) (lf 972852292208951304) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14161436819) (lf 16107462740) (lf 1099008059235991632) (lf 14161436819)) (node (lf 11511308769138242289688) (lf 9297978763947629002798) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 843877) (lf 972882534281707562) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 9002758786880050085908) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730837) (lf 8265006115321614434320) (lf 121508719730837) (lf 121508719730837)) (node (lf 6912925767) (lf 8265069188806141919290) (lf 6912925767) (lf 6912925767)) (node (lf 7449976939) (lf 122609640030288) (lf 7449976939) (lf 7449976939)) (node (lf 3178801) (lf 120952453464100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 5369167920) (lf 10000375941)) (node (lf 31338833174565) (lf 119852807913496) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672078421) (lf 1135039062123446362) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724918087124272316500) (lf 74772159692808) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1286285) (lf 1116985077504344104) (lf 111056043720760) (lf 1286285)) (node (lf 1369129474381381648) (lf 1080987066340999196) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9224371956382669815962) (lf 909808494965243924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 666609716033650700) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 756683904919994384) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 963865983540953134) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 118760074313776) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 891794094777892884) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 8043744265628499492880) (lf 778263) (lf 778263)) (node (lf 7047159817) (lf 9298086860234290741312) (lf 7047159817) (lf 7047159817)) (node (lf 1639378441399517284) (lf 972892974609006674) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 972886377069330468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1098987168514752560) (lf 1122313)) (node (lf 57728186064937) (lf 138554572242968) (lf 57728186064937) (lf 57728186064937)) (node (lf 9076798002144061571270) (lf 105012487651336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 846751500763267080) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854093) (lf 1135002774548742190) (lf 909830484191166524) (lf 26939175854093)) (node (lf 16443220117) (lf 9297996775047603634216) (lf 16443220117) (lf 16443220117)) (node (lf 139103322218715) (lf 105014500835364) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 945832893065068556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84628054252200188107210772) (lf 8043483056850111528976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559197) (lf 1080966177364590646) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 127558314950712) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 9002920916466635718676) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 927827290380009496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810635) (lf 1117024661869101120) (lf 1810635) (lf 1810635)) (node (lf 1974509) (lf 1044956066809110620) (lf 1974509) (lf 1974509)) (node (lf 3195211) (lf 1044956066809085988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006739467) (lf 783715955024183312) (lf 1098993765584617520) (lf 1006739467)) (node (lf 15772016811) (lf 9150368772665060474908) (lf 15772016811) (lf 15772016811)) (node (lf 6510288981) (lf 1044940126038065160) (lf 6510288981) (lf 6510288981)) (node (lf 66527500640313) (lf 990866690986672136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87970662170760) (lf 981890282822516800) (lf 8560262138778398425162) (lf 87970662170760)) (node (lf 855784546461073558) (lf 1080981569588084776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827031) (lf 129749620613156) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1044912086343876620) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 9150368766067990708240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96716463925156082222497824) (lf 8043744286519220420662) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121032745) (lf 1062958376529264710) (lf 8121032745) (lf 8121032745)) (node (lf 3440927) (lf 91262686642212) (lf 3440927) (lf 3440927))) (node (node (lf 15100813457) (lf 819750793317302296) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 9150566958536455831630) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 630578718380752904) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 7453331373773036159014) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7969885243834116915238) (lf 286725)) (node (lf 352291) (lf 1008901980485435416) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 1117024662808625230) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 7748263089678137262088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9597722763) (lf 95660598911000) (lf 1044956066809086000) (lf 9597722763)) (node (lf 15906349227) (lf 9150404801462079504412) (lf 15906349227) (lf 15906349227)) (node (lf 66526426865689) (lf 666609717040283660) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775554793) (lf 7969840191345168711688) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 1116998268757762112) (lf 1062964968028782672) (lf 3422724115)) (node (lf 35737953558569) (lf 1080987067146305576) (lf 35737953558569) (lf 35737953558569)) (node (lf 106389051217826615441096736) (lf 105014500982822) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056415) (lf 8117540246923703418892) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115624304800) (lf 9150593966940080570422) (lf 106115624304800) (lf 106115624304800)) (node (lf 136905372803301) (lf 945866978798223434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 1044926379994693668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 729663413244969092) (lf 3473761) (lf 1098971775352045610) (lf 729663413244969092)) (node (lf 127005338443943) (lf 131954280759320) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092909203) (lf 8265123247394833252438) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 8117233999950018412552) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 89620667334684) (lf 1062947375842721842) (lf 9731940491)) (node (lf 131403384971431) (lf 981870486714220572) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398212635) (lf 1044912086343999500) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 8117513223126915891208) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 1008926174237950042) (lf 8707854113463434182744) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 9150422825756193669166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 105015306240048) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 846758097833033748) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414155484147122316) (lf 7896134284241535614992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126457663250566) (lf 1080983769819332666) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040960235) (lf 122610311200848) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 1098976173398310948) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 129749620293680) (lf 4765048839)) (node (lf 57727649128487) (lf 1008923970718318616) (lf 57727649128487) (lf 57727649128487)) (node (lf 1761367) (lf 12818571320) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 1062924286098178056) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 864786790262095907) (lf 127550328799288) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 1080959579355201576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605909) (lf 1004418175557320724) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 76969035464716) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 927820693310210064) (lf 14429642899) (lf 14429642899)) (node (lf 1423172670715281436) (lf 1135002771931168814) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7047258149) (lf 134153237332016) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1044916484390191124) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 1080983767000760336) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 8265105220901695832128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 1062964973599031378) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 115454224498724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668233) (lf 3219847) (lf 1044946171204288560) (lf 2751668233)) (node (lf 15570641062) (lf 8264898035527627112476) (lf 15570641062) (lf 15570641062)) (node (lf 1777753) (lf 1004411577682149384) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 972852292208689160) (lf 16712130743) (lf 16712130743))) (node (node (lf 44533509398537) (lf 981884785264377910) (lf 7969903275824812474438) (lf 44533509398537)) (node (lf 134153036513428) (lf 9150449844055423057960) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101304989) (lf 108858027065380) (lf 15101304989) (lf 15101304989)) (node (lf 9335178535360133824700) (lf 1098955282677366796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 6715371526736136437776) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 8043645207327418089526) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 909835989198389318) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 1062930883168305172) (lf 3408153) (lf 3408153))) (node (node (lf 6509830173) (lf 1134992876326060056) (lf 6509830173) (lf 6509830173)) (node (lf 15906463885) (lf 1008919572671791182) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 1062977068226936936) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 801731996492890150) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 990883183661285414) (lf 155659)) (node (lf 1466531) (lf 864791188308672536) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 1008923970718318676) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663525096) (lf 9002641686692668473352) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11476885643) (lf 105557613084696) (lf 1099005860212703280) (lf 11476885643)) (node (lf 15839232170) (lf 7600923335263932383260) (lf 15839232170) (lf 15839232170)) (node (lf 8120901657) (lf 891817738975625228) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 8560181037701221892104) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403094675) (lf 1008919577168183374) (lf 1062968266563715152) (lf 10403094675)) (node (lf 66524279136297) (lf 1135039058768003112) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890961569) (lf 945860936248999974) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023615) (lf 81367618846740) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 8264979093723850162192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 864793388674187322) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 1044946177043005514) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 3758489636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 846774590507466800) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 963883575726948376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133055538421906) (lf 1080987070233313366) (lf 133055538421906) (lf 133055538421906)) (node (lf 2007157) (lf 747672307484622856) (lf 2007157) (lf 2007157))) (node (node (lf 9731940485) (lf 819747502097350696) (lf 972880879511109688) (lf 9731940485)) (node (lf 1071961176664227982) (lf 1134992876326518812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 1098955282677751820) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 8707836055084459556872) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187332) (lf 1117012565295038554) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 9150449847353957941294) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 108864469516336) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 972858889278455828) (lf 17249018081) (lf 17249018081))) (node (node (lf 270351) (lf 9150512881256066826256) (lf 270351) (lf 270351)) (node (lf 5436399625) (lf 1135039059975962682) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 129755190755408) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 118753161838628) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3228021) (lf 990895278289027120) (lf 13355786375)) (node (lf 31339370061861) (lf 131956025802776) (lf 31339370061861) (lf 31339370061861)) (node (lf 103367511432038939215052822) (lf 630578720997998600) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 6936723444023752441864) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 95663149137955) (lf 990907372917112888) (lf 11745222795)) (node (lf 12550824083) (lf 8264961092519480180776) (lf 12550824083) (lf 12550824083)) (node (lf 53332555767837) (lf 990873288258060308) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 747674509326467084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870385950048390) (lf 1116971880478343184) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685107357) (lf 1080987067548958766) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 972875382422962226) (lf 15906709733) (lf 15906709733)) (node (lf 3260685) (lf 7453331363877431509012) (lf 3260685) (lf 3260685))) (node (node (lf 1564827) (lf 9150593946049359642640) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 8265123235300205346880) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 990910671653404760) (lf 16980484331) (lf 16980484331)) (node (lf 3473729) (lf 129749620490276) (lf 3473729) (lf 3473729)))) (node (node (node (lf 756683911430455428) (lf 3506557) (lf 120952453726256) (lf 756683911430455428)) (node (lf 15570641032) (lf 6715398554930970476572) (lf 15570641032) (lf 15570641032)) (node (lf 48934106603545) (lf 74773166686216) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 1098953083654111240) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429036952849072136) (lf 102265520816186) (lf 8117540278809540624454) (lf 82209907429036952849072136)) (node (lf 65424767508531) (lf 9150512894450206359592) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826911) (lf 115455096930340) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 972854491232010252) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 8264898028930557345808) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 9298023804341949300790) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 122608834707526) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 9002956945263654748180) (lf 3522841) (lf 3522841))) (node (node (lf 4362346513) (lf 864783491727163416) (lf 4362346513) (lf 4362346513)) (node (lf 15906611341) (lf 8043744299713359953998) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 1099005867393450088) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 990883183661023270) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 8560262118987189125158) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1116992771199516696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033618231379) (lf 131956025802836) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 666607514862911496) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559947) (lf 123156241842200) (lf 1098976173398360114) (lf 15944059559947)) (node (lf 1433647) (lf 1080969474154692636) (lf 1433647) (lf 1433647)) (node (lf 15034163414) (lf 105012756348940) (lf 15034163414) (lf 15034163414)) (node (lf 1153058410315284696) (lf 8117477194329896861704) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161207443) (lf 119857706909780) (lf 1098999263142838352) (lf 14161207443)) (node (lf 66524816023577) (lf 8264961095818015064110) (lf 66524816023577) (lf 66524816023577)) (node (lf 9445746397716005191840) (lf 1098983323579875366) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105473) (lf 990873288056274964) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 7600923328666862616592) (lf 121506572230805) (lf 121506572230805)) (node (lf 1867908) (lf 9298023806540972556346) (lf 1867908) (lf 1867908)) (node (lf 1117024664621465768) (lf 1098989367538212938) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3244331) (lf 5369102372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 103358120001584) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1117005965339246616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 9150593986731289870426) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 846751500763168776) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187981) (lf 1008898686447255592) (lf 990900775847247928) (lf 1187981)) (node (lf 35737416622097) (lf 1080983767806066716) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191345281055680184474) (lf 846758100181942292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 666609713080860684) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1080977171944161326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 12818448432) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 1098959680723877908) (lf 17248821441) (lf 17248821441))) (node (node (lf 778267) (lf 131951059697680) (lf 778267) (lf 778267)) (node (lf 7047159889) (lf 8265069192104676802624) (lf 7047159889) (lf 7047159889)) (node (lf 9224444023324234301610) (lf 134148203995216) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 990895278289027108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 972886377069330480) (lf 13355901063)) (node (lf 57728185999397) (lf 1117015860944044056) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441649815) (lf 74773166325768) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 765686706665242632) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892968591) (lf 1116988373152940067) (lf 1098997064119550008) (lf 13892968591)) (node (lf 12685041813) (lf 7084387486198430908456) (lf 12685041813) (lf 12685041813)) (node (lf 12839366271999406669852) (lf 1098983322371915796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 891789696731316236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 48932092846101) (lf 7084252365015470014480) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581245) (lf 1135039059170656302) (lf 1581245) (lf 1581245)) (node (lf 1941733) (lf 118760074313784) (lf 1941733) (lf 1941733)) (node (lf 3440913) (lf 8707709960891962720276) (lf 3440913) (lf 3440913))) (node (node (lf 1826967) (lf 9298275985030361579536) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 1080987068756918336) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 1062968266563772504) (lf 16175177957) (lf 16175177957)) (node (lf 3424585) (lf 990910671452045348) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92368641532038) (lf 3506559) (lf 990907372917112880) (lf 92368641532038)) (node (lf 90068884532267569981440010) (lf 783712102706954268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120901719) (lf 972852292678778888) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 909801896486043656) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 720655664502898824) (lf 1135009371618508858) (lf 1044946171204337738) (lf 720655664502898824)) (node (lf 93696104730988573316399126) (lf 1116985074618368040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778319) (lf 122610311200804) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 945832893065330700) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 783705505637187600) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 9150512902146787754038) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 1044943978019749958) (lf 8121032807) (lf 8121032807)) (node (lf 3490077) (lf 9003001981259928535060) (lf 3490077) (lf 3490077))) (node (node (lf 12953329821) (lf 131952669949976) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 9298122896727891165262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 6272523563778688778248) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 972868784883171366) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 990885382684278826) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 105558753935384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 1117015860944044116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 7453151213295266594824) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094170578948) (lf 783715955829489692) (lf 945853783786258482) (lf 1206980094170578948)) (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644833497) (lf 972854491702034444) (lf 16644833497) (lf 16644833497)) (node (lf 2056315) (lf 990866690986868744) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 16106815555) (lf 8117540285406610391122) (lf 1220629)) (node (lf 1531963) (lf 7084387489496965791790) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 972870984376451114) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 765693304271880212) (lf 8658034785) (lf 8658034785))) (node (node (lf 6936696433977169445004) (lf 1080969473349386256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 131953878270010) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 118753631862864) (lf 8255283307) (lf 8255283307)) (node (lf 3211569) (lf 127550328537124) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3195245) (lf 115454224302128) (lf 1155205)) (node (lf 22542605918217) (lf 123151745450008) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076821) (lf 1117024664016584800) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936101522781798484) (lf 945830694041714696) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1171471) (lf 1116985074618228776) (lf 972888576092618808) (lf 1171471)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 105013293219860) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 7748299120674179547148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 783705503086870544) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 981880382318870574) (lf 35738222026781) (lf 35738222026781)) (node (lf 1089999768121016482) (lf 120959097602096) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3252619) (lf 909808493555810324) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237858288320520) (lf 981890277923520576) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 200118431989860) (lf 1004421478253002834) (lf 200118431989860) (lf 200118431989860)) (node (lf 3391803) (lf 1044943972181000228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924421) (lf 3449251) (lf 111056043720752) (lf 1140924421)) (node (lf 57727649128457) (lf 6715371533333206204444) (lf 57727649128457) (lf 57727649128457)) (node (lf 8191327264458147414166) (lf 860285394489851912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 891787497708060680) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082815497) (lf 837769597188259894) (lf 990895278289190972) (lf 18143082815497)) (node (lf 12617924756) (lf 864783493069537320) (lf 12617924756) (lf 12617924756)) (node (lf 123709890977949) (lf 12818186276) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 972854491231944716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 84628054252196339615170568) (lf 8264843985735028801552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980123837) (lf 9297996782744185028662) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 129749620613176) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 945837291111841812) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 85767544340504) (lf 1318945) (lf 1318945)) (node (lf 1941707) (lf 1135039060378615872) (lf 1941707) (lf 1941707)) (node (lf 16980484325) (lf 1044957723861254236) (lf 16980484325) (lf 16980484325)) (node (lf 3244363) (lf 1062970465587003428) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1812045835) (lf 864780748316999696) (lf 990910671452045360) (lf 1812045835)) (node (lf 12550758539) (lf 9297942725255005323292) (lf 12550758539) (lf 12550758539)) (node (lf 66526963769429) (lf 1044909887320743944) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 1044909887320424456) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87970662154376) (lf 1008911880586788928) (lf 8707836091368343273546) (lf 87970662154376)) (node (lf 1107989974220161190) (lf 9150548923247225389096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827023) (lf 134148203995172) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 1062926485121794060) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 7084369458605781860368) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 8265105215404137693238) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196222757368004648) (lf 1062958370959122502) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 91263223513124) (lf 3490079) (lf 3490079))) (node (node (lf 15101075617) (lf 837765192095219736) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 9298140911126400680014) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 6936606350433440595976) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293523) (lf 846767994779959334) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p28588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146627c8518a2df13f48b7518386e6460a8ffc5f30c1947f6426863ca3f720943b4c85f0ed11ece42f87b2a3f309e419945d38ec2214a2b8c5710ad21a522e3c5c70ba614fa067c0d3019e009a89bc4f10e4614220bbc177226d47de3918481099e04948f0919d23eb079419f91f382ce063a8f8c179018e07728f7c71f08fe133c8f081e7105a063c3bcc7d50ef1476e0f991daa3db05ac3528417095147ae35683348a1b13c428651e980760e5a8f3c5690b2911b6243847f08da291a8f2c5ef0bda14fa8f1c82510bb217c42e51e189e2079c2678508959b478456689ef061627aa566c31706222b328f0c319061e0c545074dff9bfe47840c4818b1be5478671381851c1547762b485909bff386c6ff81871d11475e31591dc942f475c50b51df8e4e176c37151dd823a10b28edc4f10e4614244208382a3b316d429f433786e20cda8ebd1d706260c2456951d795ce0c345b64a17942e27e41838a28a26344ec898841718614756089842ea3a700e409a801f00dd474627d84fd0851473e2b8856d0e29473613c8334858b082416251cb822610b28e4c6ad066d1d1e40f8746a38f00e403a51c58ace0e9a8e1c20b0ad208c219cc371067147061b886ad067146fe0b881a4a37b07d405980fa855f0dd415751bb855617ee2fd85f70a7d46e6103808104e93b06760815902aa3ae2760ceef02a63b021c6c737071946de8db8e5b01c63b528dbc0e501ce37f28dacf251cb6055482051b38e061be434d4799872216943cc8207010a09d28d8c109006a10ec8b891afa2d204aa3b0c81f0ec146b618c863c8ec71f1c3b14ea9a35a110c21c8ea8a35b3a9c21d8eb2a35711fc284440789f2033420351a98e6e14628d3c73703fe0e2a8d2c0cb01f5468e38e8380a29715248a551a1a3361c9438a451b8e6e146a3d2c08504e503fe43287a481f303fc0e280f88a3713e40ff851aa33f033407b42f386d60bca3a2c3670e890b4e013914505a60c023cdc8750f354676411877390da1dca8cdc6a90d4e14fa8ccc5ad0bfd08ce1058232a32f0dbc398838ca3270dbc1c6517d82d212aa374c4ff01ae1ba2420c7d1105320ac414474583e60e1239fc4fb06e21adc38a41a983fe0e320d3c1a7038206a210bc547042d1cee3c288670e891a762f9860a8b7b16f42a990d28b7b1cec73d8faf04b2465c8c990bf0a82155c86a85a1042a1e1c39f88410b7a1cec73d8faf04b2465c2a0855721aa08543c3873f0e9a464c85f855921ae1b048689199010645f404d46998d3a1bec34c5197805e3eba8cac7270dc1464e39d8e7b0ab2435c2a085571f5e435412c83dd21a246463609189842a17048c3d18b0f0d46062dd85270c7d45ee40288750ec945de36085c2a12b00ac071809a8e771cec2ab90d49e87094c10a473b9f5e1cec84a8f42a19b14a441e8865105d42562d091769e871cec85f808b1dde024481085a3040615048bd8741a3021e1a39dc55921ae46242988faf0076009c3a091870e751d0630a8617219a047484a473b9f5e1cec7a180350ab2435c1018541042e1e243a088510f0e1cfc420855721aa464439ec6c1088618fa39dd1890a62156486b8faf0076009c08082030a8214b408890950c2e465410987830f0a1cec39e87a50f3e0b1c18f91932042465c141519987d63bba8cbc2970076410415d80d900e1464e7d7855921ae4624298803b004e044484a86170a82155c86a91950426044c8669193086e434413883eb0521084e1018212a32b461c7d75179840645e28c9c7870f121cfc3a0884110a218fc3609191a1a20f7485f918f8b4216fa8c6c5a30b7d462e42b8840a313013c85a83ad2185461e1299040a30b1d04428863ea30719c40a683008433080c10c51818e7e21042df517f9cf645f60709040a2f73ebc8bcc033043145de2ab90d50a8214ac03d8391218645dc2df87e3079145de00e83f307ea0e9c85a5175803a005c03847db8fb621943c146038c06180438a51738876042409651718a9a08628b7c671029a11828b6c1e7037e14243bd8875104145ae09691698f121d7e424875ea2cf1f6c4328748a2cb1a1c3458714a2c7061c0505161827e19648afc16122bb1a0c8adc76d105621828acc5f10c15455e2f982aea2ab0dac09e865b05ea1a0c3d8887510b101e635584b880ef01e400a80768c1f13e428d45c58d121a4438a45c18b8a147c2e046098c121bf430751538b42170a003c007000a454a086c10f021a0772374c5fd080d0ab61ba82ac8dcf1b9c37c86e88f4f002400187a6a2a7185c162515189fe101a8a7c8650fb545361f68fce8f2721943c9514b8d86170a3fec7410ff920ee39e883a8f571d043d547a78b420f223c8c79110ce1e9a3ccc3c90e861e623f1c7db10ca20f2154c37505511d0e3a187e28f2b1e4443387948f1f21943c747a98f521e5e42b8796a293209c3acc84b0eb102b60fa80ad0341451e0a3814b004d45160a48145004d0e2e1b7838aa287030415b80eea283182c2a7860ca27f13ec1e7840687070d9c1c1513d80d601b4013513b890211fc2348a4aa273070c0e581a4842b080c10a51378e021be413f8338a26b1c0437c8171066d44ce028805503b944c6898847f08da309a898cc3708d230aa75bd12f226200ac0178eb6a26344bc70880331be544be0168031006a37d2896c1f30701) (q (ReplayFast.packedGroup 6 0x4af60e684baa573088c15582a90e164ae295dc223055e4ae60e98302a56f15cc02c83a8a4930d2c92452b584f2482606b9208a567017410d857504d94ac60fc9272a33f02d48cf52afa3da1422956c1cd01f94aae3b487cd070948b6355922ca553176c305529b83ce1204092929b23c14a9e0b984df034948560f99214a54b05ec19b4e519d4238f41208e50a5470e0c0c8927f8eee1f42274c72909d149e63999162a49349fc13c838b0382071493c416f8e0a49220b6c16d02de44f293ac16724e94a860b6816f004d49d61a19274a53f04f40b0529d8a1a4a6e8fd8162a5331d4c42340ed8e3a0d0407652978cd21c5294ac6250e294a4e41d8784a5231f44947c8290a1949ee0b8927aa51b1d0c3bf528b809e01c2944c6ab09ba1b92943c0130f0608628e0c279249207348e05285868a1c741c1528383c64a042f4c3430bd14a06268871b0a1549fe13c86f90dfa0ce40e69248a4fb1394372527b84f249e69248705067149de0b392758d460ca2939c7330a3149c62ac8396a4df1ccc8e6526d8e3a49ae1c192698d9e20dc3e552679012113a90ec0bf036a4872932c1732459498e0f880630916498628691fb02c1497e02e821b04d1497639484e5241d496e3b48756815f01b405780f8a4b30e049068160a4af45141815255818a0fe2929c6b7097949462eb853ea49f050c227465d8bba18222f4c6a302ce0da4268871b03ce13c441088230f7a1dcc41b8329064e063c0c886cf0d9a450c04085a30c2e041c2df883d0f2603fc4178273058a19742f4883281db0e0c90c80eca49b13dc0628738a497032c924c2790559491e36792458ef221c2921c1fd019a03f2920c283052148fe1388290a47b032c8de51f1a3e2142a91dc569046548e609f816089d307e42748518a46f139428c51cd83f2473291ac56708051d9e3b3815aa46705cc25d406580ca03ba918c169099648be35084aaa45b0f3c25d522b8a9648a69019227a30e170a912c3d30125488e0bd86b709754886092818ea43f1c2c231521d865209c4156521b819a03ea90cc75b0fa13cce0c38f32a33b46740c852178bb2456290ac7230706484e420850aa42315442ca520f83fa14623b3c7730ecd48363b687d0a4170e6c1e052098bfa0ab2903c5eb054548162a985670b2947f63fb91fca3f314248f8c6cf23db20dc411438d86de0e328e6c4e70a3146ee4198820a3631ce441051ab83ee464a8d4c1bf0ded468e2f88604a2fb1a844245177818603ba8b8c71b22db134428451638bba1a728b0c5f305551f0e3e1882ca2ab025407c51438d9a152436742d386e60b4a898c4f122d944b623691309e870dd48dd4acd88f6458250bc71f235521de018916290eb0c448aa473d8a921cf2439c54922ed21b61b891f890d713ec8f8486789e647b23ccc0850f3121961ba91cc90bf2b3450b485789f246a2428c3672345212e10191b08f4b16943d2484989e645f20d4c733035120ae01a9170842f080c10b481f8a8e3d0a160c209058108461018210870b0d9c1c24275840e09d213bc20704ed09ce1038272879b0e441e6481183de450a285c4f10a150bd61b582f484430814110421f840a087a151c36d05450a861b682a087930e441e442f786d60bda192c36906490a961b682a4858f082416342c384120b0a3eac36722590e061b3838086ff0d9c1bf437d86ce0df220ec393083910661c9841888430e4c210441b8726106a255c4f309550fde27b83f68efb1f543be47d38faa1f4a3e1c7d50f851ede3ea87b68edf1f543b741bf905606fa3bbc82b0eed1fb641587ec8f8f20ac408475b90561d6a3b6c82b0ed91e363e3878c8ea71f1c3a947af8f8e1eba40dc81f10351fd640f87f48ea3207c3a847ff903e1ffa3f5c84b0fd51f6642587d89013217c40447d790be1f5a41bc86d10d5203e436880e8f7f21b43df483390ea20ca39cc8750e71203643a880c900b21d440247e790ea1f9a3dec8750f791ec643a87b0906b21244284819909220623e2c8490f891eee42487ba902f215c40b47df90ae1f7a3d0c8570f411d3642b874c9017219c40547f190ce1fc23dcc8670f711e7e433879e905f2194417401390ca004a3fbc8650fed1bde43b86f6906721cc37b4529906614a2418c8310a5120be41785288f0320dc294477f906a14a20dfc77f037d1df63c081be8ef71df40df47398ef606fa009c73900250c9e1b4832686530da419444ad89e612b2254c4f30951113627a844c889f13d422743fb89ee0fea1fcc4f707f10f1e1c883c687970e441e543c587220f1220fc393083d142627885088a0b13c4282450789e2141a89bc1f3226d47ae1b891ea80f313ec03c438d83fe0e328ecc20d23b147261b891c88e8b1c8c3a251a583f64692901c54b22f1455e1ba9156a403154c1cb42ab86ea0aaa158c375056112d627d84b4880b13fc202440389fe100a204c4ff08110bfe1b982fe86070dcc181430586e60c1219dc37106750cd61b8833486670dc41994235841608d2118c20b046108de1058236845f082c117446589fa1192231c4fd08c5118627e846085fb0dcc17e430186e60c0216ac20f05a90a0e106828288bb13f422e445f89fa117a1c4c36f07110e1e1b783868a2f13e428b44bd89f612f225cc4fb097112de27d84b6897713ec25d451589f21452289c4f90a25) (ReplayFast.packedGroup 6 0x151c9b980350e820862135ccdd26d2344c2a39373006a08643c58751023e0dc40e381cf06ea0dbc19e826b1a0a0d1c644819f030a2a241908d010f8a16ac141807b013d1f1619e8295068f09ac6828cdd26d2344c2a39373006a08643c3918b06e20dd41a383211a020a2404482831a2a166c2df4347a6e633749b48d130a8e00d410c87890f8a0dc41b78347171e049450c426ba706343c9c98cdd26d2344c6838257067a151c9b9803504321e2c3b09385023e071c0e7837306de32240cf818514c62a0c093831104d62a629c9ccdd26d2344c2a39373006a08643c58761270a4e54096843927254e569b9818927270fac6885373a6e632ca9c8c78b271b1d4404f53878f1220d431c537386e60dbc68393730ce64e3442f5373a6e633749b48d131a0e095c1b8836f271a2b5a9b9d38705b634146838cdd26d2344c12b854704260b74684878510761c4c380836f0642340410693730c8a19349c68ae50afe181c2e5855b0a7d4e369b48266a6e733749b48d131a0e095c1b79372a70f33749b48d131a0e095c380870f06de345c34a867926e7099c5735369a6e6337408f836f26d2152c68a9387271a4e4454881c7039e4e4a9c8c1c7039e0dbc1f58a9106c2067a9c6ccdd271a4da29c3d369270e33749c6c54b1a2a4dcc9c683e91a214e3666e854b26f334540c39378a70f33749b4854b1a2a4dcc08f81c7039e4e1c9c6939127270fb40d0539199ba4da49c7c54b07d234529c6ccdd0a9634541b78a9b07d21c040e3836f1a22133428c8a94a70f33749b4854b0bca34529b4d3871a2e15441cb803f26d14e2e9b28d00a713187c32853698aa247a49b4538799ba4dcc01a82190f1220d43c58761270a4dec9c38d1108861cf431f812d1a2a1b140c38d09051632229c3ccdd26e600d410c878b0ea24e1a9bdc61726f634129c3c3eb07ba32246868d0b2686020c84a8c58a70b04240838d0f1a0a4e0e1b883732703047431582d4a6f70dc41b986110c2a0b5408e8d0ea6e73374659937305ba345c2a6937b1a2a4dfe66e8d071a06093c109878723164d8c2df537d812a48fa9bdd37305164da401c9200a6d3340c683826526d14de61f68c88a6ef010490053638b464d8c68053739a0633749b98d150a96341c12782130f0e462c14793630b7d4dce66e837106ea4db414485ab1912340c141803300f64dd43c5875126e54dd666e8211049e341a9b9ccdd0066026c0728d0ca6e308449b7d36101354db61f6828c8f53000c00282750f520b1a9b5cbdd06222daa8d6c617020e4dac16287ad01fe1d8442691ad02554dae186830f0ba704ac2e9863ca6d332240ec81c706de316407a80e104b625a29b3c5430b7d4d96040809ea6c70dc41ba859b0b420a0c0488d0aa373168c8dc53618e9a1e1a9afc04124e14d763c2883b0f0e462c2a39358a6b704ac8b48216a6b316fc291857ea6af00d40959169042909ae380870f0d2a4d24135535588a2472a9a9c45126a3159c1d4534f843218f49a6c8350f114d2e0208396a69315648f453478c2e18f29a2c2511a054d0e2a991e8a683187c8ea422f86e60dd4026822ea67f0da43518832a67b1ec43e4533b8a6a0e9c2135339841a082c1554427884e119299bc72d0b1a181a94ac62925294cd65b4841112fd4cce35186cea663187c17252bf804e033c95f532f806a0842996c733241d4cae15682af04fa089c29f5329839612f2993c6fb0e16181a96bc1f101864b5c2865325816a07d40d2473b8e760852967c71b259d4c8e3978696a53b07b403184112539032606380c9004d48de3949236a43348641c2532182ce1a8c193485783fe215a98fc723263b07c4208850ca637197c0a182f4a63313440c853178f1a1e0298ac62f05cd2be62688af8a62709547cf531189a2491e1a19246a61f4c3c9888fb304a24112988c25f04b23e3a987ce5b1cfe094c71a527789a249dc3e185088f6f1edc41642cba28a009c1658300a61b196c188867ea617132c2648c20a61307ec1ab8386a60f102c551519d83ce05a4262919d0a11046e188811aa60b0c4409e865b05e94c0e23b8a46a60311e42478c3088fb122c244847d148549860a6846493cf130c4f3411b827a498208bc11b022e077297fc03b00e94bf600b801d00e9498638f81ed091a498297dc6a30d422e9a97cc73523254bde1ad8388a5eb0dc40b881dca5e7137c28c52f193a6103460352ef82e60f5425d52ed80c64a7a975c4cd0902476a974c22305614b9e2058c06a5cb17f406b8408a44b034491252678286499a3dfc7bf0f951666208840b135d165e2cb852b0b31209e069822d055d05460f884f101de1d543ac8739104e054428651b189e211d409f91b10a194b2e2fe92caa5c70aa40e98304a5c3018c0b052df8d421b3a96ec16125b71db43da52c5a58a063a96cc03900e14b5e1fb87eb8fd6209a8dfc0bd06a646fa96ac0bd033d4b4626681ed25a14b4e0a68462a5a31204967c50923da1b32966c0c301822ce28f8c71b23e14b2e06b82aea4cf197c179417987ae05e425d47ef879e4b2a3f4d2670fd11df63be87eea5971be437e84bb259307348a852c7a48a0642962c7770f81491e0b386a3248e064292dd25b01d51dee3b4877aa587491436652bf84f60ab2255c329257e12aa960c3690f7a1ce41938137057e0c0295fc7c70f81))) (q (q (ReplayFast.packedGroup 6 0x2cda631c535046d317e63e8093045e0eb46728c7d0a8e09ac644837306ea35f4109878b0ea2322c62f8c63009a08dc29591e898bf09ac64483ed191e038c9a2422f98fa08bc1dd8b3798fa09ac64483b51ad508be004826b06e20dcc1ba8c5f191a2cdc6a58c6d045e346a646cc5f001209ac644837106e60dd46a48c63045e346262fc00904d60dc41b983750a6614e411b801f009a0b5462f4b37875a31f2117c283009a008c684409398fa09ac6448c5b045e366459b80930b460eb468c4c698f1a084a59bcc5b045e366468d85a3012508be6728c7d0a8e09ac644822f1ace16846bb422f98fa0eb46c185a1012731f467285471aed00266728c7d0a8e0024049803f07c20fac1178c5b042a1e1c8c58b37075a360c6d191530d8249c46da4b3798fa08bc04983ed194908be04983e107da00246728c7d0a8e09ac6448d7d1ace16842df88470f1a085411c8259045e318a049c00919ca31f42a3826b1912024c62d8215166e1e1c8c593670b46168468c8d991acd316e63e8ce504d608e4129825919d52cde63e8093001233942a382150f0e462c1d693670b46168468d8d991b05024e66a939304d6322438981d90e02071c1ba836f07be102407d860d0126323c64b8c9319ba32341fa8bb9056e2cda049c1d907be0fa40048ce518fa151c1358c8906e60dd410581cf18b608bc026803b047208dc10a85330f061e2c8a7875118d2024c0138cf901024d149b28cab1ad6360c65f85a502260f2c68683c8995702041358c8901ca34bc6558d3099f331f41358c891a320eb468d4c6987d200241b88375050e0a0c03d809b013e33e40728d3f031634aa62dc71327261c0430681d9038e03ec1ef800919ca31f42a3826b19120dc41ba8c6904b2342c10a878b0ea24d1404d8c5b00f64dea67ccda30316358262dcc7d04d6322468c83b518b533ae1178c5c995716941fa83c880130024645c26b18fa33940198c8907da323c1d68c96801309ac63e8ce50a8e322c11782390012084a645cce5005e31f41358c8919d50026672803318fa1e1c8c58009191632aa004cc7d19ca09ac0178c890e12073c1f083eb09760024675cceb18c5002666a8c7d04d632241b98375009a08dc29a80090b42359c1d68d8299ab09ac63e8c891afa32961d68dae80131e1c8c5878304d631f4672802f251e00d40048547040620bc30c85bf19aa47546e34c7d99ca4e4c1358c7d045e08e46528de70a9633e46bbc7410425348e0ab812a994b348c672939300663292691c26b18fa08bc11c939319ca08446918ca587da3292691d3931b1e348c0408ce5006635dc6a14d8f84d60dcc1ba8c7d009a08dc2999393045e350c11c8ce506e20a0c144807b194a00cc1088d778f161d4404d80e51b5131f69c98c7d272609ac64493991aed33e62d185a11a4636646c74c8ba6ce168c2d08c8a99d70ed41d68c6c9917322c6cc8c9299cb4e4c67c826b191233941d68ceaa737013496c4cb38e92453c1e44c6983b21c4c2048c6318ba31b463480e519654e661d78da8a72f187c21653958aa20e5a9c9c26b06e60dd42b48237002a48025bdc6c716f54e3e29c8282a7171a3c2c753858ce6163a9bfc295051a4dee2d58282a6f3067409a5375907615fa9b9c37106e64da608882d4a6c7456c0ae46db8aaa1b6c3285293a52615fa9adc08905054d16040809aa51f32241b983750ab6157411b804d18c536661b883751a6f16d404882829a2f00bc10b4d15a69a1cf2689c5a50791344694787b49a1b0fd46d184a31b3132fe6d18187197d342e07080e31a6d342611b853505a926fe23d848d137d270e4e1894f08ea273a681c4f7018a06fa680c9410616251266ec7130e0218340ec8409191e324c659c3f5135932261b9837518b315cc02c8236971f00d40a9935a84d73374135803319120fb468a854b26fd09ae686826b1a2a0fb41ef8c891a16020c5c7878b0ea2026c0728d02971f4dd4681426b99ba316464483e11a1609ac5bdc54b0432461c8a9426b96f634441358cb30d822e3a62cd36319ba152c5bd8d1104d632cc90187872316170c4398b8f8d8e342416e8d1696f733741f483eb1a2a32242a593630f8b1d04901434781064e42135c26b068e345c3e285571a2a4d8c2218d111a021e1c8c58cdd0a9a16fa3e2c26b068e345c8f48c59088634441f58c891a021e2c3a88b7a868f09ac9c28cdd006a1c2438081c7039e1f145c78d110ab247a41a3878b0ec2049c0c384cf099232241f084bb0a322932687c4511a0f013c1d44d05810a16941e54b8f9a021e2c3a883eb0ab232248f48c5916f70f746858d0d010642523e2cd0702a64d2462c426ba70a337401a826b06e62e3c6888d010f161e243b08835025634146878d171a0e0c2418b8b7b0c9a1f12687c26b26f618f418b8d068f8b1f148f48c588f8b337401a9385171e34443e28d009a0b33745c7938f1a21340666e8035271e08625c7ccdd04062e3c68b882b171e345c9bd8cdd270a00d43c587890ec220d4096873d26f12e3e9c28cdd006a4d2462c83470f8b1e2c3b0812b02a6341a1a3cc5919ba4d14997426b84d634241a393691a263374389870106de341c12b828b0c0e099c5724347868e0fa41a38c8904d6342466e93691a26151c9b9803504321e2c3a88d11030e0a1c9c543479a2a4d8c66e93691a26) (ReplayFast.packedGroup 6 0xe5a715c4fd09fe35f2610d34b19a52abe27c84fb155e306c2628c209c5313ec27f80910b6a0f6a24cc4991bff374c524c4f909fa125a24cca491bfe1c3423386ff0d361262524c4670dfe1c34715869319a612646d48dc48933292427c84fd09f612646e9912d1c5138ae6f78a490dfe13e43868dd30d261104714ca4308e628fa4efc4f909f6277a70ec30106060b3452cc22b0a7d21264248a59149a13445294a59898a132c52c49df947a28fc26289de9c2b125c6e94e138bb2181a6ffcdaf1b89379e2058bf29b8f17743034a498e221bfc30684fd149136d602680749b5313f427d8da89b5f187c8e84da9822610aa6bec04f07491b4638d86d09ad7196409f8721062e0e143e68769101221740b08d0d889e0ed43414ce5955e2a9e2618aa6942f1adc0bd833893cf1c74350926a93c3082c13349c389e213343198a1723c61a024dfc351239121264f089e713c51ffe396869a8f8b1cbc907474f937e270a37bc7610ffe04ac23d841c873b011c10f41838a4e107a014c03b082a0e740c18e4900523aa41f483dd1d6a31d474c46378b421d02014c03b030639241ce810900521bdc31b8e988def060c01d839d1c921bdc29085270e9e061c75983e90f8a3ad23a7c08300520e74084809f025a1d7c3a746f78076060c37b8e9901060e74084802919ca3acc0c384a31092027a672c03b1d3239241f48eb518eb152c425c5a10f89212620f87f70e911bde01d81831c920e7408480290c6f0f7c1ee8eb51d66061c8b5920283070e7401d80290c2a10ec0c183df07d218dc10186f7030e45cc3af8d0c8def153421d861502121bdc4008855083a18f44258673088e11ec24d8eaa8def080c3c6882a8c6f042471e8e3b1c86020c0c384a3083e20043fd87530fbe205c04c83c7081e135a0c1c39d08761854084803b0726060c2ad86371c8e152437b841d0ff61ff43fb87df109a1cf472183dd1c7a38ec2d08d190a520fd41028e390ae638ba37bc43b0c2a042401d8029002a111c37b884d10a6453c3b09173030e390c1ee88488def111c2a4803b0052005439e86f71c861d741ee914f109338f471d8d1907e60fd41d28e388def111c31e812b0ce611ec6b546378ab610ec30a8109007600a41c982030a9a18dc684920319ca1e0c3c587890fee20bc3b08835083a107c2ce85a10b3e45cc39e863f0c7a13d442486bf08f619643e38c750ded18de2a68203007600a431b4183873a00ec01481831c8e080c2a686378c6e34363c4882a8c6f10ec30a8109106a1d7c3fe863d02561074339847b088e126c7574183873a10ec30a8109007600a42a481831a12480c67287830f121e1c3fb88352316107439e863d08f63aac1ee918f1d29060e01d8e3d0076060c7228549073a005468683dd1c861b0431b88430b8118de21d8615021220d43fe8637083a19cc33b84471ad7126c7204d0d8a9238ec686884f9a32453c41e918e830715241ce803b002a060c4278d6b1c860f7471e8e3b1a1a366468c4d6b90e6210c41a86150e7934361f983f5074e38e2427c029073a00ec0c185a11c760f7472186c10b82061c6868844830715d42a4843b0c2a04241ca803b00523424427920319ca1afc36087830f161e243fb8761106a10748b9863d030611ec5668eab06320f746bb85a11d290e7601d8041002a0e4c7088e2d0406153430a8d7d1c520e741f483dd1c4238ac70f85a11ad6366468c83f307ea0e9c70e4d99a29e20f42df4d6b8b42156c2b388311c3a1f7c1fa8d18873b010401d8d7d1c5238b430a8e11072a00fc0148e27086e0e7471586c1109e15a47098e211c2e03e4072823b12da160c4db484f8a9a35ac3398637109e462c2e04d6b8b2a08e48c4439d8076010471384370c2a38442a68203007e00a400a839307be387c04184a31ad636641e587e10e861ff43bf84190ab6111c1d4839d1c3935f601d80411c5a1854708854d040600fc0148015072635f471583df07d2387c7138083094610dc6b58d9907961f7c3fd88310832156c2ae8447075238726ccc5a5050e38523d6c7ff0f5935ae6ff8d6a9afb00ec0208e2d0076010470886150a9a080c1c98d991afa168470f83dd1c4e368e3608d8f9b1e17026ccc54d0a461f126c7c8471b071e349014d7da19a16fa6b5c54d272208626b3c3650529358607180a09a970a5c6a4c291052a0d341414d3f8106026a698c49f1a361cb438a4d2f82e612f268dc49f0cca125a68cc0830b420f22686c76122e5342e38e87bf0701342630a8109040620ac3c187890fee20d467cc41d0c7a111c675c673093533968d7920299bb1c0c37d87ab8c9e1b8a3d4c67124c10b0608582c7197e086213ac2c10a42084c3c1879301fe09d2160c2c30f521eac3c4821084eb0b0c1608527001e09d266ac381191e1a0265fc0ff0f0532ae94287390f9132969138214992f07949514c938216186420f4c8f8fa6218a646c7af0f01322e3908384991316e41474c7d822604d25afc52d0a721942540c37106e60dbc5ad8b5f068a2a022e1c5a30b8503b60f780ec98db054c4f54c5f80261d7262dc84d0c712cde3c7821e84d701c4132422f8cf218f2049c08309460f2a004cc5b012600246728c7d0a8e09ac1b98375045e317c6d78d4b04261e2c3a88c8b166e31b402682370a6a4dcc1f683e9192e32fc9b24b3798be)) (q (ReplayFast.packedGroup 6 0x512e88d82531fa111360a1844ca893497c08d544785aa0b92a22c04f0809510e10d8266a8831db4430809ca87f136c289543d838212e23f4c7e907f1504638f80c3282150ee38586fd0d2950e609e941ca86f123c2428c22a86b122c2478c3e97130c5c1848b88a2f745ec0b0543389a20d144205431828e10baa14c22304cd3a86247813f2851097e750825f04a638f2a17c1cb060950b609e82f282eb12ec25a817508593a867e682511d41484e39192130fa950ae38f8d10a8530e6ca13c659089d216e41b885a9a2307b46885425827a0572a11c4dd09753446982848d1a2150862a7826e8e771cec03440b181624512a0fc65b06221a0aa0ec48b0e4649623cfc29705761e7c3c28212a837123438f915b82c2456c3405419829a0c0aa0bc5a11aed5056249869a966f2cdc3c15413803e01c2342c4830c661a12a08c1f1091214348a480ea873b15841ce4875891e21d29b0c1e5068a214296fc80f0f9518c6318882ea58f00cc0d693448fb700cc00181ada6c208520d5c169258e4b7a0c9c7db0795058e0c981ab0329057e0b181ad02bd503e0d9818ea81b0e9c06982a8a8170cac172540984ba090c7c354078e424962a02c319144d500e4fb8ae506122b42a00c25b048638ba51dc477090628ea92cc1eb24b14ffe4fb8af509022c1a9f8d3f114b6308c2408c3ea7fb016411953fb9772102c5eb53f99c820eec7ec515d8cb64574976533d8e4207ac99e53f783d64fd61c08c8f0d054fce513884114a94fc69f88a5508fe29029f8c48d090e30729f7c65b1385115e02b8457075124d649a8c1ea7c71c1437e93e2a7db196c09e91a8a52307ac245840b25214fae76580e11c791e5638f81ed091a143210fc795043d4fa60f99290a67b4c1499e8380a7cf07f430753e183d64f829f2c39b089d4f8e27286e0a7c3123494853df83a603d2420d13710821f52948c72325221f529eec1fb232544b6244912d0a1902863a88d3e813b196c34140038142000c04e53db809e47129ecc171066d4f5e06582a8a7ab2b94586831713ed4f4e15385fea7a307d407e4c5f98be04b29e7c1f5033d4f3602783a6a797185c08382c6a79304b4007809ea78f041c8bc47ab8e0a1bf43d54d778a9635da160c61905814afe99c92bea65717ec99551b183da46c2117c545045d4ea62a5918e9ad711dc6b549c38e32270a6b0c02b1ac14d76129935c971f09845c7529d89164a7296bc40f25ad4c660f39318a5a31c6c96852ed83d24bb2931c41124c544ee2b193a888db11b489d53c5806608529e1c03504294f062a1918e9a070db4681530b898a4c2a93dc35324f54e8e0a493a2884f19a4213532186864c82979c1f925e54bbe27192eea50b079494252a783f24a9a940c1e7250148b6270922ca4cb138c93247a5840e1e920d4c36f035120ae101882a8fab1c8c3ea48ab8382073407d48a3a782228c47b833f1155228e1a0834511454f064768909068622929dfd30f049e097472253bd87a6034420252d38ce24b4a9ddc5630aca1c529dcc7830421270e23f89c285e7196c17940878112021c15653b782e612e29dac1f90a2943be75583af21dd4ece01d8070a75b1abc9d653b180ae0e929d7c1cb038606829d6c1730846138c25c533b803e051c99d49ad935a4eb42068c00a75b26b44e653ab8b5a0f6a9d4c5a70a9e14fa4d6c411081626b29d3c56b074d4e9602981dca74708a4181531384b6098498953a1881a2eda9ced39d273f4e7c07180e71dbd4e7e70480e51ccd4e7683693999d3a038477c4fbf9f9a0ebc7df5393820e33929bdc55f043d4dce004823f04763172981c4ff019a0772449c8930a7d4c060f281ef03d624ea49ac67326024c0a40bc8170ff524964928475126930c627884f5186144ee89d8a57227611bc61852a38bea14fa947c4db079e49ae3f785190382071425d870522a149863108650a3fb1c9434951d183fa03ea8cfc1f5233d472638886ff0c15471e0f3818ea35f079c0c85189905a1f4c3a251798c2e0b128b5c04d00e1339601a916b0429314e9a58c528307339455440938946060c0494dbf887e10e46df4e47802a0e5a70ad1691bd5348e08484351a4537fe21d863c9bdf4d3410a4deb806a04aa68bc2591a2d377e2d0882e9b5b36b4561418b8316027a6e9c4370c7d371630a863c9b5b30f42628c40903f00cc40f42c381fe0b0a6c9d14f1a3135ee0bf86bb09d9330e30c82ed058932ee6b78e2b18e12ab65568c1898a7314c07b4aad983e13145564c5399860eb465d8e2b0776314a3bec4fd09f6391a386c77d07ed129e21b861523fa1c32252c4a7094a46a26aec04f238d334e0208ca98aae0e5a640c7e50ea60262610c54722f11d3e12b82168e1b128c64944998d8e454a07bc0f70ab2308407b8499269232040a98d5c81ef37fc07b8def0e0e1bfc27c84fd0e1a0fb41f58ca88e1b11e424c40f7893229246e984791bde334c07b8a491ba61c3437f86930e9e364c38384f909fa0f741ef8ca99bbe36b46f586e10a061b04619474f9c5635ec24c84fd09fe36b41fa8beb08f62f8a07bca490dfe1c346e98693190232a424c81db09f213f40e48dad01ee038c3a74cd39bde13e427e8dc519a6110470a4dc59bde13e427e8da91b8a10cc70a512da3c61a0a866c6170c7d3ad618c8acc9c8f10ac8e880190a5e) (ReplayFast.packedGroup 6 0x4fd487487cd0cb621744c0868513112ce64bf89a31332528c4ab47e9a59a2ce415b87e9081a2eea59cd2cd16362ce4a3b8b4aa9b3070428c4905920a0adc46c54d793424f7442089cea9ab1c844cf54d3856e2c625a7cbdf169e2daa9adc361051e08349ad93d90a7d53460fc860ea99f120c5025441890a2d1274ed441056e3a745dd544196723a76031840d1d39493624189489793264c92689c8969f4bb438c944096931804a5949c1969227024e6cb4f13992d265a482b717915336a66894e96a302945a894cd0912281e51282b7140d5336244894a96a3282c4a74a2996a20adc5ec4a0b94520adc50554cb96aa532c2448b4f97ae0adc5a754cb891227325aac9d317ba0adc5aa4a09944e253415b8a08a1df43bc8854c1f891e307a7dece41075e3ef2a64c65b21d13d8674e8f612185531e1d790b4a7334e7c9cc52a5a54a4762a0dd41b0bda531c13782950b120d349208396a98f506c304945d8b1250d601f8396a83752fc236849d18264adc13453f3a56e09929eec9cf13ae13444b152b386c204c40cf52af8e0a1c2ca2e5277a92e2a92052d4b5014a1c2c93b80b70cba514c13183028bab16242ea5277a96a01ac052896f04ce16248f4524d869a4a9291fc71917b5310e01994629797451c959419596da2cbc5ca8bbb06d6059c92640a5a96a0654a5985a700d627845e5826712de029438594531885486e26892ae814b01b438580a51475310ea3585e32545065637e93dd016e06545c5c36105292b060fe921a832b065405b8291052a0d34a6280c723a10dee04794c4854b48fc1524195816e0a4414a833d06c60d34a628d37018e0dec56080fb03be4fc41f884bf032a295450d8a5d14821a8c31992ce832b0c5c5eb8a97032a2f0a560c37b016e0a4414a834d298a031c69b8363067a16bca5b94b500ba179c38593f107e203ec25f81df03864fcc5608b8b28d62f2c9518bad893e16f2560d0f10cb604f4a03816117ae2e4c5ef876509e24cfa525d2c10f910dee05b8295069a0d8c19e829104e230fc52d8ac11486292c5ee8bad188650d41bd927697972f2c2ff856d04cd292e52d943514954fde0f6941aa7eb1c841c0536b952a2e441a18bda97172dac5c58a8528662e12525ca4b17b943c638f872117ad43a639093f4a00f1c141428337298928565c48a5b142a0c2c5134b8997124daa746c72127ed010e0228043200d304e8748c1307760eb47464c139d5a0ebc8784a4b987e2b04a198c42948707cc0f381ed13b528ee9d182ca88d711ac23c848f090a304a235ca3b148611ac52554c58b5e0a0a874ce9d221a0ed48744f6182a63d82a61d2d308d953062a8947ca97f154ca3e5241802e4902a5ec56b07454f7e0e193de94032f7c54b834317251fae5148a01143a276c510871f03ce1faaa5dc3630c8e477a169d3a305a5523e0e1948ea5671c2c95954b985220a541a98282926b28940f08a9488db11b423e8934a96f083414854b5816e03e2a59c54f28f92f2e38987050e221bf49dd947d0a5a17fa3f4cbcb17761fa45b6496f8e261c1438886fd296525ae4b7840b12d52bfe02983a688e32c242388afea967473c11b52ad83824ab24dfc2c9137e52c60e58300983f122c2428c1ea95f008c09a54ad839a0cea8f7c31129454556a4288e2832b123438f81e1024a478426791ef104a208c0d987690ee6056c0ca805d22a9520e09284d30e361204a4154538386514a686c3171a1952ae18b8487292d4f8e2ec93e2a9531d9497654a780ba0582a52c49b0a254d8e9b18682a9471c640f08487024a18cca4954a186220c5c5b5549f869e4f6616893d8a3df04948f751e38622478a971c20d0416083c971545b8e164e8c8c1814d274e51b423252558fda1f423f5c40b07361fac28651fb8ac6164a283c4cf024a12040f480630822141c8fd88230366516a3f5c7eb24a952761f68608a937082c132547983e2103c2864c8f83ca0d144288c8f28f10d661ac91a69a1b04fc32c848f03d61c841a2885124b21f34404885d1a19503e0f0940f070152660a6849aa92f04940f5834509a62144a07c7cd0fa21da43bb940ea92b4e9c2325493827a196ca2a549183861182952c2d12549052618082ff029208caa47c1d301f9514e0e980faa567127c23151e383da514c8f1848d0e3e4acaa46c1c10715522e2ec86e0a8b3134ca2c49c383da270aa44c171069e521e1648336a90b082c10782fea9070784284882510461da43b9940fa81e0572a40d33f0d460d0c43486cca8ff4c841a18167258951f62b1858ea54717e4951547b85a20cdaa3cc7190c661a02a3bc40d0fd147ee26781250a0e47ec0ad54758c8a4c8a171c11f05c551be111946ea8e700f409a54718f220b1aa37c2cd05fd052e230845d02960e9aa36c20f0c5614fa959cd1102364acc04e546b859a0c02a34c30b0139519e26d8518a8cb434c1298faea8c7152c10a53d7841a082c9eb53bfa77e096c987546188ee1fa2a2fc3410d4618cc366543188c650c422e545d897a072c232545b8ee6471a3f4c1430fd151663669245a48a063a957d2af26654f8618b93e08fd30e6c32f87e8a8af515c7e6823b2021515e12982471f054b460f689c30c661bbc968485b90b61a02a2ad3630d01514e246871f0a1917562ea8608a8a30b248c1544f829a0c12a26d2af0da1)))) (q (q (q (ReplayFast.packedGroup 6 0xd8414680a50dfa46ac4e68b551412250443a8d3706f6083453e848d03d21c2c1b588790d7a44e4181946b14551af605286fd01d646ac0458b55141225040f489cd091a29f443a8b8b0b721c7c25f8509104620dc27192fb0d9218cc537436b8e3e1c142f393ef06d6142425f84c30976305a1b5c65b06d61c7c2788825104220b442e8833267e1f4c3408b930d7a1f5243ac0eb06c2022c146820d1716029437e91ab14122d54246894103d21c140b8949f29120cdc89d8879142a0afc09e8849285a039c96e436586ca1c1437e84eb10e92506075808b1716179407580a50dfa46ac5048b55128227345a88b1983f2022c1b0828d0e0a522458c4b518dfa029407591ab16aa28240458941139a0d840fc828d041a2e2c441c88316330dec27381a491071c14a4f913b1105250637e91ab13aa1c144a09489133e264418b834125a226da515c22b0bc614fa4a0c1ed13aa21e495293ef136d03ae37e875501d50a6e2f48b5881d728ac0458941014a282458c8a2b03d202945aa80eb14fa1c645a88a01152e2cb45c9816705361f043bb8bc316cb134c9104b598e3212348b64b51856e29eca558b42963328ac0458b5112831c2c1b18295051a521407585a70bc20a0c00b80231632250489d4b51814a282451589d5014a2c4c5aa94d501d62d3c4cf896112f6264418b88510f7e0a6e0b386a306d2179c385932124ea0afc14d91830602270409b84f50cb246a25a7c95512ae0d0c4c54a2b8dfa1d540528b551412123c0528a2b067a2d54504887916a20d341b181e906222d2c54b8bdf169e2e4ca548b578f621ef4982829924e92d460528a0916aa123c0528a2b067a28245898b5510f22d2c4cf4b4f965a29ec1a28b4b8cb60c448748575027a0c44a03925f267928ae441808b29660a5243cc8791309283650682b71455260e59c899d135627444c1898f03d613dc32d8341267e1f249fa4b398e4248fa58dc0c301822cd2514cb69056e2c5a4e7ca29139d25561a0834512a929be5378bc292a717944a94b1984ce08ac29f8941859a2502589c1eb03c2255a53ecbdf056e2d5a537c2b71685288686386772195283e86191110cf244324fec34d0671250609a82de920b07cc28645998bc214fa045c08b0e161664441c26f04ce01344b74879a9a62daa43ac5e50dc9212638f94491a2100de133803722d51fae54c82b714f91d5e5ac82b717c1195e38294bb0bb61eac8f24655823a10ba02fc05f176e4e843ab8bc680bf1c7c208912d219239e48598fad0caa195c32c805f071e080c2a58bb3042a4b5c6ef87828eaf0e6c859408b8dfa022c3aac357071106561a6944681d71c14385834d01570b24a5883368117022c38587eb0b122c6442487eb0be217b42c486010116158c2ba80950e0a179c9ad80ab0176254c0ca80eb0eaa22345078a1d1456479432d80c3081a1d5ca308a208eaf1c6450e84f713b6179c385933b143e04d431984d3290228641a682d105bd1d562ba82b703de533c4ec89fd141a0d14342c65b061643a2075c1950d0a123c0f485f10bda1c2c3aa8311162645545b080630182479420680eb0eae1f5c90583c116ca0e648a3933b08ca04d4a3693308eab07a42f8870b00c61d5438c8acd22ba45545b08a8316ca4794206933b16c604d40928f408eab018c0f48b6f1662496c5de4685891e0adc3aa831710ea29bc1a286848eab0c5c43a8b1c832b17c43828a0b259a24140f491e510f22eec5978b6d153213dc206806306da04f407587550e7206540b2834d28f521e615b8a7d16362d64184813d00c61c741a2944124b121263f585ed0b12180404585630aea029438288491106251443c935b23ca24ec980924d297625441a289410fd226224a0c9451a0253244a048838fd621242c486010116158c2ba80a50e16220c58cd4850fd247944c4c6fd0e1651ac0e1849b0c1d220e2f68705254a4d6c4a988831671254e38286fd06c649f2441d2a5091e21d44c48953068a2d2a43ac1eb0e4204f443a946904362184132876d294d21262f885ed0b1218042b180a50e0a1c2c4d0894f12fa26bc441836703d647949ad84f7018a52ec4b189d7068a1c744248b190e721f241c085991a012c6609b813d28d6261a424c16902ce2f223f5c5630aea02943858b551412163ca5987ab0fd616645c4848f169e123c15b872122ba2c623f5c5630b1e52cc05285750e1616645aa8a090f564a943f580bd16711fae952848f13aa02f45a5834512c11eae1b187aa81171c2c0458599a90a02ac2cc47e98ac616242f685f128b5166605d8a3a8117127c2b18095014a08e438294770c0216242f685f10b322d4404587e917964d6c3f5830b056e27f23f5c5f10e0a179c385888d143a28943f591e5081a052ca5d84230c3e28ac50f84ed109218cc88b4bcb862e0c445b08b69266a018ca0847e98be2179c50589050fd23a748ba8037279a2f2a5a8cc1f16a11666052856328ee1664680cd771a024a9618b831112fd35de4d0894f0612261a2ccc5f10b1218042b180a504721664045848f16a1022e38290d51f5e35dc2d085a3217e408404593ab1a6e0a149524599929e273c2458599218551de50494cb0b1e2e242de525ba5da0304206925aa25b07c438f841122591a160f78721056e4fd487487cd0cb6217458e868516292d2e59c872103d6) (ReplayFast.packedGroup 6 0x19aca354a718cd651ba52cc3112859292e334933a94871ac4a4f4a3f8ce25062515c57327f9109e0a3842694531acc97749a38a963662252c4f30949250621d8d088e1b13dc38646f782121bda492c64f1281226e7f8823d1f3d1806300893e912f09047f448938ad614fa239c019003e01d2197c32f124a226a197c32f112e11ec490432f891a11cc449417da8ae268a047c08f065e04640be45d78bae17ea50cc01b004201d2506c04f25fd282e02793a68bff158c2ff4a0797822a442628bbe82c30584906837c94071c143858465039612e24ffcb2116560cfc53b4099830e04b4007809893c70acc5a149a39f2e41c41208fec8adb268c1838315170d08c62b6823093b30b248f5446f88de2bea4ebc56d27a5273e092940e93633ab472982411c8126be8618e7b0776434a4d1cbd9061e2da24cbcae3159e0c2c584499580ce05824c9c57d1845263e0f58d6a931702146894989886a10fc8914983888210f42198f6c85cf006c173497d9fa63c5c21d8fe092f30834147497584aa392a4b1c2e90fd60b824afc54d2121255e4af89571c8a38bc1258e3492af255c12b823d1ca9255e4ab8e7e92bf257c130824904aa3e1a4afc95f1efe09347d9495f84b208fc7fc4957848239323d5c5e10f55255673582571c61251e30a863e9287250c7458e370482393a4a1c9431f7209347c04943847e096480149418c96165249fc5631277153c2c9493595b20cfc53442e7804a083c09a82e6920f523c95680fd26062bfa244c47d0b7911de327864723c911c6238847709122bea472c8e51ca1240e4818489091627e2481c9f5091e2c22472c8e5049a09647c148e59f9a08fc80848c78bca231a470d12b221e0eec75748db8a96150c7ec48d7a0da399c1dd908091970ff48cc48c7816e0d9232ac62b0ca9223e04093708fcf16343f3488b88a2125a35ec6bd148624d2444c169098a471a443c783042d220e2a392c688fb11f460f8a3f0906295a43cc1eb02b521265c2830914a91fae08881348fd3055479d47e78dfa1c2c3e1c64b0d2902c63ce948501624f7a377c6ef065102c605380b08f3b521470e4757a90a0534a0c946b14b11b261dd8e088d7b290c0f581e513c50d4e1a98341068a2a2a1a9cbab067e2afa19cc27902e20d4c19c46758d46059c23f45d786c609e416891ea8a17025414644a98d4205a426584a888ff4914367436b816e47421b4d2810f8649d20cad2e7187d03ae0ca82e8811b1c4c38885af05060dec04681dc811718cc23f84cd259d017e07585dd00be022c5c5405f81d6022c02f85db06cb0d8c14a42a5891e4bb214dc48f0ce9029677680e11cf1017e075808b0536022c075805f0baa17bc2f6853f06ca03ac2ee82a501d602942f6834d01160a441419175003a25bc13242a5859a460c4c4429b8bba52da09cc20d0519017e37e875500bd0276023822080bf04e402f8a070272017c3ab80eb0be22c6c3648b39014a022c1b585ed0bce1c2c0f4809d17222a545db836902ce1a8c27b93ed14524e8c14d826f0bba4904038409d83d22c6c1b38317056e29e45918b35068a059c35184f710a21f443e481bf027a4b0458b405f811603ac364813906d617c438f8a4300be283404e82b7143a276c50c888f1116103c941409d93b2221c44489ff140613442f4840f0a15017e52186c90e3e022c075813906d617c4246879d054a017c188809d0cba0a6e38593a301d617b404580a50c0249043f480712835027654185d716b1017e0758a43053612342f8808b014a179c04e865d0e164e8c2f885ed0472179c2ba8601238a49043f4807100bd02761b6848d0e3e13c404e8a8915062a3c351865b237651e204ec48d0e3e2d64412882110ba175c5ab809d171a15d420788488baf239447085e916b50a6e53988c711960a6c58f42a589e217c42f785ed0bce1c2c5de8b9715362cc4061840f28f20da40b391b110422f343cd87e70e720fe409b813d07321af42329183283251b410d85d705491e762468317056e1faca198a7114ea0d043ce47eb94fe2ca459d833f0f3b103c9f0475797b60adc5a946bd96de0adc58e41398d9203ac2f880a50bce1c2c3ab8139133a252c4bc89d112be263c4d59301062e25544c181670d4613dc0628a4b10a104e63ab86c901d617c404580a50e161c7c5218139128a24ec49f894312a2251c4aa80c5299a1a8c0b384d109e21af4a1941398e3e08e424687eb169e21e44ab8975057a265c4c58b5909a20db43ce80c502ce1a8c410913101fe4b3c3de8b57027245e49904879891a0c5c42084bf0bba0fc443acd3705211fae4d1899512ca26c418b833f25211d5e43a80ea8d9303ac05289cf14861b2450587eb0eae1c6c268887510f2122c284487990f20adc46d88d70bd22c9a43cc903120e17a45ca487581160daa364c0a5139e03ac2f8808b0e16253c4be89af018a0dac4c9848b13ae1a8c4b1816713421c8c1a293dd148613c4a6b86bd8a123404960882086d70d341b2c5dd052903ae075836506d519d6031815e86d703ac1b581f901162e2c1b08b19051a0834441436b8dfa03ac8d58941014a022c5aa8a09139a29f424681e90e0a179c5c58361051a16e443a837b1a6e0dac18b8b930cea12fc26184bb17a119d6351871f09e214244108823267e20dc33a86c886d703ac0458b8b0b4e)) (q (ReplayFast.packedGroup 6 0x106436088171032206c421885323011dfe8f48c64883310641f683e907be00443bf91e9021e1f8422183bb0e851f861dd8c7a8eff00448f4877f0776313a3bfd1e90efe1f741dd8c6a8eff47a43f08819077631ec8f484f309e2135c0c38743a696314220cc01123d20eec64143cd8e5e144a1cacc7708823142039c4f709e602142d283cc8023043c29585530aae00446f483ad07760edc6bf8c831bae343c6e4855719fa154c6f480731bc20fac1ee8cad1b2a1f743f2878d103e3512039c615086e10643fb884d045e357a008c553002233ec2a0807307c20f746538da31bb901ce6c887f90fca453c3c6883d00e63774360915280e70fac9018ca68023150427984f5075a0eec1db8c610fc618541ca84d5002231ac6c68ce91ad2362c02783eb192a00cc4a08073197a1ff46ae8421047201c408080d9026a15e60bf87da802318541c984f309ea16843fc85bb0fca1f843a186c30f1a1ff420c84210876004400281010efe15e4a318cf519c64de465847e38a56324450587e30ff2453c41e93a88fc731ac6c58d0f1ad116ee2d087f90fc616ea505cd8714161fe2630c3b707760eb41f08c850a5632442978541072a0f746304c9198ae339c6798d0f19dd31866488cd9079e32bc30b8c611a0e328464d8dbd0caa353a630cc730caa318266cc3a3279a31dc2288c72992332446d18d74995f32bc63b8c7308a210a2657c04f1a0e328464d8c9f1b7a00cc8ea8073199620d439e4c9b8d8211446c78c9a994337042288dce990b0f841dd83ad0a62150429584f309ea18541ca84d507ba328467a8c7b1aea00cc02793cd00e60f4c3fe802702021082603c01f02692ee61ff8afe8fbb13dc27987dc9673041c1769178902f13cc2788b38883313cc27a86150831135627984f50c2a10dc26a88170831135627984f10d8210dc26a4b398d8213523fcc4f709e616841e247f384ae4f0a3eec083078d043e0878cd909ee1f7464283bb075e0ee40168ded1b02376c2a98567072e005401f83a9195e11440718dcb0fe6106c21c8de507d20f746f88bc91b2d1fce27b84f10ff21fc420947dd821e336401d87f3195e1f746ed83970a5615042a98ded19fe0eb401a8d81009e341c2288dcb17721ff403947dd8fe632bc0878cd9007632a46f884f709e613c41d58d8107c2365c2d083c50fca1f743c687f10826036459c823919fe152c9e14bb9883610e41f58de48fe7043c66c803b195237c427b84f309ea00c49a183971bda14ac2a08cff075a0edc6c08ddb009e341c2288dcb021201cc3fe841b084210e42938de526ce0f7441e8d931b2d01ce27b84f10f121fcc10a8413047203640394b6d830e135a20dc4f309ea042420d4aa3878e453c409410f9f0e4d2c0878d9709ee13cc2ab8df10b420f14505d14f107a4f02087c3dd021d0e860898026821f0f7c02083a1079e043c5058ddb072e154c1db8dec941713dc27893771bda300424f872d1f720eb43028c8514163602087cde500824ddc5b6846710ae047c37a84f7036206f4376810f256247345dc8a350e5e301c18b9454821f31f409a810f097201e437c87050c0a2a8c5f484d318112db628993b50a2a1be463e943c87433fc41f0804109ee13cc1d08bfb24de52bc5b643a187be4ddc7f883e109e613d41d08fd318510e869bb8ded00823ee46428ff907422b040384ff9875a36027f8c3df09e613c49bb860918693f8639985129fa71ccc8d14fb987763e1e9bb8dec9edb186416242c38b420f2a13ac23d05da084413a87830a4e0b0a79dc1f324253cce69b91509e2f0dcc33387148b97172c9284eb583d2018475a4e5380b2394a74ec5870b0214fa745c7330be214640e284089cab44cc11b4e538ae60e9a728c66d08c5392e2a6934e9c6f059c96292749c3b189c31187149bbf19a438a862708c936668e2856715fe01648ab4d778ad208d26b5c61d0c361c52032c2b903de10340324d59826204cc0674d578e5a1a72689cc3306822e8a688c0c5240d22261a288889a1335646ab81dc9a03153c2c74c1f8cc6198429f4be1870a06e43e6876917552f6e0f7830925564bb22ccc5cf0b312f6639891aa8b8f1cb42e386610c861a52077c1ef01dd2f3619e91a68cb3196423d86829797074c2044bc99a7e459c68c40efa43203ba5e0c13f08f6509a5d5c1e925c1116e22d805707512e5e3328462972b00fc9004b91958e25c415b8ae4913729bc4db4897912e226c12b824b1ef92e362b7871497134eec2c74b87969e165a5c2c56904c92db65b583db0a5a0e5a5b5cca907e12da695b82af0bfa52f25adc23b049e3fe2158c20b05612d5e00d802100e52d560f7838296a700d410a9169024d2d460298402969f09942b4858e967714d457f4897a08a225c7c740538752014c8a84b39809e01ca59ac5e50dcd2cc60e281cd01664f3c959813301912ca610e8fea964f1be438187c296470d8c3734b1f8e0a1be43054b1d8b0e16048cd4b1b8b0616248cd4b198e5e183a097c72d0c1904a6097800502512c5e2b38592962709446214ae38ac64e2a530c34114c12b3e7998ee295873e7c7cb83ad1f252a6e5478b8d06862ef254aca6315d20d0c56b4a9186822b0a1a9c35326d52a2e38d8bde951330d462084cb1579275e2d789d694ff07a45894a798d56508a53ac6b127b11cae39592f694e7) (ReplayFast.packedGroup 6 0xefc27b84f50acb4a3c5fb430d861a1cbc23f92f302b602c423384f709ea15940e081c3038a143c0ff84bb096e1c0c38291d722a20c045178a9d17662dc418494968acb11fc186872f28cd11fe186872f02b61bcc27981b703621bb427a8c0d148a32b427384bf0a1e13945588c2d024a464c5e2834508fe16e464a8c28877f1ca44d2430d82b6043c18684db09e613d461584e5181a18cc616430d82b632b4058926b0162488c42b815b08ce106437a84f7036213d45fa8b9b176628bc18b90e918c20d040318bf724ba269a0adc0b108ce1064008810f09ee124c3f083bf1416056c42b8ce313921d0c528858f0b2e14cc2b2830d146e302c9788bbb241e1d5c37c8b7724660c2493b4a51821e124c3f080110832119c05883bf1416056c67189c90e8613dc95887330a32070425d84b70d6610541868a37154a049466249c9a2a2100c0e2839f0a321ccc2c7415b9416043c008841908ce02c424987e1077e13cc26d84e70e86101c201839902b618cc53c8a53157604946ae831703522f520adc41909e606c40de8a511572056c4e44a0b821e004420c84670162124c3f083bf09e6282c67184db0e8617c461d8a79821e13cc527c63318791d0e27b84f30e85282e27b84f328fa2d242b185f10be6165402f8d331a8a15242dd86330d822ff426d8d40877f13bc272925d246e215c67181c5077e293c5059150949f13dc27989a917fa28c464d8bb4934b1374a6c8a78925f0afca3f491388064544228839f039a225644884bc90a74abc20147e18fc2143c279885309b64be460b48918d5e1acc29f48538fc2124c20c84db1aa91f86249841909ee215c6aa87e1251e2faa3f0c41908ce124c42b80b11aaa488c37a84f703624a3c5d88a2d17320c5c63090e900c60d044d2925d17d91a162f8915087af153421b86c5128d02c61ee84190022043c27b84f501620f3c1eb868519c62f8a342c4f709ea0f5c05883cf08320f7434287e117ea13c45f888571766119c008810f0dea13bc0d883bf17ee28bc18b90e90d860f7c6f047e189ea13c427b8bf10f8a28bc4d38063195e2fca342c4f509e213dc05883cf07ae2fc448583dd0832004408786850e5e2f8c9798a9d09a62fcc5fb93e316391a1627a84f709e22fc442b8bb308ce1bd427781b117ea0efc5178bf7062e1b148744425862e35721ebc0b1079e004408784f70d0a1f84448849317d6339c34284f701620f3c448849312262fac3f083d707aa0f742338011021e13bc62688951b82328421288531aea1ccc1d7859725e244f463d48918fc21a1405883cf07aa0f74008810f09ee13bc278890f18061a445f38891189a214c483cdc1112b10ec9bb8cce912313dc27880b1079e2f9c67487e090a712c421188528fc31a1405883cf07ba1064008810f0fb213dc2498ce317d51a1605883cf07ba119c20c8011021e13dc3428ddd0fb2215c6718bb1145a33d467e47d989ee13c46718be68d0b1a14339849e8ed71c9c38a46858ce602c41e783d507ba119c20c8011021e1bd427b84ef0362215c1df830d17da2ec4516831718c243a402e83af00c61b144d28c4d1aea07f42b38906861b13bc0088673077e215c20c810f09ee18cc1868bbd062e31846ae83af1ab50efe91b87290d56071ca458b88861b13dc2778a39112248dc39486ab0fc2071c38a93e3171102c61ee84670832004408784f709e606c4656830d19f6215c67f8d55016222545188a5114460f445c186330fc2294c3ab8a130d0a293c19e85d90dcd02c642b801109ee13cc058892f17fa2f4c1e887e115c20efc7458c3a877f13cc27b8bfd0832004408781b1037a0e641cf8d5b0b1e0574996876b13921f6403183be9707165c2ca85671d152b861898309160a1d5c5c140b18832004427b84f3192202c46308311062e2ed45708b6707a2357e338875681631064648810f002213dc279805d075e018c6ad8d5d06220c5c5da8ae116ce266c1e886710161357637a81b1037a1bb49b14d5b888610ec6508d749aab119c2798941183228f45df831718c201740319243136533fe1ee8cad19f6215c18684670832004408784f31bba338c60c8cf5147a2efc67ecdc3062e114463083af1af133ee186849e99eb106408784d507be37a2648c067192132160668408861b0f7465684190022043c27b84f309de13c42498a4d124e2fe460a83d119c61a446428bcf06de33bc2f8858d1d3a2c0470e929523062e041868d55086e356a677c4f109e630d2642c10f002210641ee8cad09e613c42498c1519c613dc5fc83d1149a19946748d5b06260c246428b0099d300440878ce7886e110c662d1e926ee314466283af08a232e2671cddd088633669a58cd0963b1cb42ec86e1163a1812657cddd18f6163403b4cad88ce106427b84f3036206f427a84f117de309c614932d25623a2c4de8ab107322914606815b80c604940ad876b0fb20efa64dc31700c6318264ac4f309ea13dc8ac8bee99230c646304c858eae2e02630c6f5036206f4376915e989f1c2c1fe8464941717c4a3e494189ee13cc5f24853a77614fa40dc01b004a04d23f1c017295d1f862b286690a7d1d0e5fe863317fd10663a18419021e151400891e9072e0f7402083bb18d6314462b863710551d0e3a1801123d21f823a1c3bb0022043c3f1844323d21d0a3f1c10f0a8a))) (q (q (ReplayFast.packedGroup 6 0x43c27b84f50cd2245c31985650a26183c26e81c5227e2fda2b2c10f122e18cc1ff811709ee13d43948564922f13dc27a8be310a70ffc94781168cd30ffc08b80b10dfa50fa1ffc0b100220ffc8f4866907560ee463246699ae20ebc63b44bd884612f21ffc41907fd12f6334814a883302c420c80110ace37441dc84bc87ff0ffc42949079c8e0e9a429c3a7002a00441cb477fa546100c20483d903a61d9e728853e87ff0ffc08b8767084600443bf8397079e006c425d2a308051dfe08b83cf0ece0e7c1ff8117084602c400884f709e647a41cb801b2546224429f91510b36073425d83e910960ee46c58cf30efe375a425c4f709e631ac62b8c830eff268c1e24767822e0f3c3bf80b1083200443b38dd10ace212a3bfc4f509e2269a3b3c01107560ee43bf841900221d9c425ce4707511d9e2b384bda3d231fa1ffc117079e13d427883ff022e02c408788530ece12f40e691510e161bf460786330d2e30c23b3c11709ea13c41ff89210832004408787051122100c2b389c9181d0ffe08b80b1061a0ffc38587438e0a0ff4994846087ff045c1ff81d3227d0ffe058830d022e1184381913f072b07341ff84bc861b117c22e81d30e16102208bc10f002202c408b830d0729101e37e8696872b13cc2788c15149a12146de843b2696332a186c0b109e606dc0d881bd09ea146c203830d178a30b41ca8c2b163207f40fc8a45137a2ac46068485024a018c1a2876716c90e5627a84f3080e0c34616810f0c663032186c407022e02c420c8011021e0e5418684250e860e7c42589c90b1e1ccc2f8876b0a25109658c866529210e562128394911749a41c043958162045c23081c30c1e1bf458c851503a6101c08783950ed70f748a84425816213dc27986fb0e16183c0e2842522a22f92212c66d0cca19a42038011084a043a214d27f070110962798395122e056a203c0b1077f1ca42728512861b146c27b84f3061a070c0e281f908c62e5c385840917ca2ed45fe8a31153e04942438424861b2c6430786fb0dfa1ca42318bcb0729045e18680b1021e045c9f3925d03fa1bf43978515072a0f742034117861a02c408784f3022e144c397876a822f0c3442580b1002213dc27984ef09ce045c30781c7077e10a45188a9f13522f94242812500c6332c63b8511807231f2214c5f108510efe1df830d016213cc27a8c2909d7199499143bf861a02c408b860f038e13944258011021e13cc2778395085217c41df44299c3a10248a88429085e0e7c1e880250a7d045e18684e510961064008810f09e613bc37e87010e5e14443998395022e10248a8842b073e305c2c784ea909702c408784f3038a2c64307876b8e661ca41dfcc17149e30ea1cac4f709e61d0c5f2430d8162004408784f709e613c45fc830d019a27141cb84f309e2010401d8c15072a018c526430d89ee13cc2788bf9077e454427a8c27061a11641cf892701621064008810f09de0f4429f8627182a13ac677876b186e1cb42c687151e2e2c041ba8009170208745a6476b89e613c460a84ef0c66120c61c8c4b0e4e3872275c3dd19c50efe27984f1120d0c3627884f309ee2fe4186888b08110c3627884f3124e13dc5fc84f5184e02c400881d31ca2118c38586690806056e1e8853e816313dc27984f509e202c40ad83bf184e2fe418684511116100a186c0b102b613dc27984f1077e2fe449384f5184e0c3420c8011021e13bc31a8455073e24bc8a881cd038a076461a89c909d6212c8cd876a89d713dc27984f117f24ddc1cb803f034213ac1f48c390c6630dc39691589393370c21d8cd8925f13c41df815b09e6241e27b8bf9111717c461a484b89e613c455a8c3909da134c4838ce28c6b100c202870b03a611921dfc63502b602c400884f509e2212c49789c9111630cc49b83be911718d4058888b09c21f82445c15b111624ba4e4c4f509e2454420181cd08a248b4619492f909618d40ad80b1002213c4429892f22a2244c0e689370d5612f2497c0b10c6a17c40ad884b0fb213c42708c4090a71f6427a84f109c230ca425c15b092e02c400886351096282c489484b8022056c18686350162212c25f89c9134a214c22a87051a5e24ba505c01b072d24be2f88705036213c44998ba9157a4a8c52a862d024a24ba4e4c0110162056c31a84f1092e114421184030be224cc95149a7880617c4617484b8fb2222c3f0c403080a1c1495e47d9896a12dc38292c88c6b0c340ad80b10832004408784f709ea13c45f8890f0fc230143198c030cca18d43ec884b096a12dc44881cb0ace1192425c10f0022106427a84f109ee056c5f8830d0c6a1f64233841523d233142218d5b075e31ea31ac635082a13dc278815b09ea2fc41868a33083200441cb804109c62a840928cc519a118d625f84f709e2056c087830d0fc230145198635016200440d886ed09c62a8409289a5173a0d0c33a83eb072e01046438cbd109632c24d2c17b24a51f860ad80b10832004408784e10d5612d425d81cf09ea13c427b8bf10846114c355890f09de1f6424f86910dc244ec38a475789e611fe2788c14861b056c27984f1182a056c27b84f117ce0044058815b061a13c423f8919122511fe2f8815b09e230721dfc42325450c360ad84f509e2303a0adc0b109ee13d40ad847f077e0c349478be2877f) (ReplayFast.packedGroup 6 0x1cdc233817509e611fc8c18565062e0c2c509456594460c445b3447f80e61064394872f00221164317862103fe1cdc23381750fb21ccc37a84f3036206f4376868110c21db423f8a2328aa456c5d5812500ba266c8cf8a9288ff13cc61e86f50dda18bc34088630fa606c49fa833d09e6323c1a0847f14ea2ada23fc4f3174d05d637a84f303621bb427a8c2d178a30ac2b2817519a9116603984190e6607fc22c847e8acb13cc27a833d068a0d045589135174111fe27a84f31851116603984190022187c37e86fb08c2070c0e9876b0a2910660ff80110c3e14bc03986fd0df613cc27a84f1184e0e5423081d3149a454420c84f309e2305424291e918ed106627984f100ba018c4e283e127bd0e5603980110d1a127a0ffc0110c3e01cc37e86f9079e100c1ca915080e70044278807303fe106422c861d0c3e11fc31a8757072a45442f88c1c88ff07fc03984f309e20f3c60a4459883207fc03984f108fe116448c810f25460f3c4894459821e106423f81ff00e613bc278891908b11556184925888b34a8c2b2877f112214fc1ec915103b2116438a447f83fe13cc039847e883307fc27a84f100e6303a0ffc55503fe01cc00884f309de1064249928f09ca305c3ec836f1001106694781ff0c1e070c039801109e613bc60b85f109ca10643fc87fb0ca11f662798493183228f423380110c5e1bd40d881bd0dda2efc6aa83170776456a0ffc07309e6483c0ff928f136507fe2aa85130926119c42b8073002218bc37a84f3036206f4376928f177e28f460c806303fd155603984f309ea4a3c60641ff862e456a0bac4f309ea2f1418b8a4480e7155403981750ce652940ff84e502e907fe27a81ff00e605d4279928f185907fe0ba928f03fd13861858c8e83ff00442aa8673021e1944930817500e613cc27784f5239a13840ff860f08ce1f646b585f118511f6637a84f309ea0dbc1b98009188a2f145be82ed191d15de5e6857683ff13cc27a81ff178a52ac52244e189e613d49478ab082eb15543398073002205d427087d8912702c4429c61d0c3e4eda400c5f11ad61fe432847d989ea13c42798c27079e1f6430f80b089c300442ac85550ce600440ba807309ea13c461984f3184e18bc37981b703621bb4328861f079e138c4d28ab317460d0c2bb8a4682eb13cc27884f500e6309c00884e109e613c427a8c270d560f3c0ba861f0fb11ebe0bd86b7066d15562aa84f100e613d452380730aaa30c400884f509e22004559892109e6309c31786f309de06dc0d886ed0c9a192c3228bd918664a8c5e387af10a61cfc5d1889310d221c43de87d3064e214415f831306122bec5bf8f1705fe08ac44848938d9a1b2c25f85b9079e50d41f848538e0649923d7c4f509e224842798c27067a1ebc689480189ea13c449084f3184e18bc37981b703621bb4326864b0c8a30cc9518577067a0d0c5d187af942e0a0460f873e8aab4a3c2aa46db8d56137438a81c70a311b4e1a285768cd3159c683455580e613cc27a8c2b148a121433494d127ce2ac44de812500c615546658c2918ee16348e9466980221a3c2aac07309e613d461485f11b8d01ce00884f309de01cc0e281d303b219a436985550c1e124c28c84e5187617c46b586db0f5e19422aac01109e613bc2788927186e199461a85f11ad61c543fd868f0c0a15542d4853f073e0f7c20147fb8cca0044230842f0e87006493846d389e613c433480730da6004461a85f10e861fe62aa87af8aa218123a1c1d909de004427984f1186a17c46b58673242e1942369c67300e6071400885190da615641ee84e5271218d2369c073038a183c28c867303b20044277840108aa35ac38a86d3016111663818459072919a63348073039a48b40ec84ef002235ac0588669079e100c1cf807303b213bc0088d6b0cca1c5435981168cd301cc0e980110e1617e42fa840108ca187c08b40b18ab21942039c073227e02c4334849f0bea0c340088645022d19a694780728af7456c1dd8e8c8aef134c9618b6480e70c3400880730aee45442fa81178ab2045a2bbc073061a056c00843c78aa21942186c5f9073e1022039c0b1002201cc32280110c3e13bc24f830d1ad6313c0e183dd0a310c3630f86210c2213cc27a80091892311408584211002311c3d78cc280e702c48a885f1002214bc571807309e613c461a8929125a124c61d83bb0af615dc1868611269231ac2d0928d0ff10c36008852f15c60c34039c0110c3e18843088072861b0eec186861f0a5e4d241cb83e918e6010463d843918a10c369a48c8280e713cc27a8d911aa2370c08584210ff61f7c3fc80730fba37a46928289194d02c600884f709e613d427880b10cd21c2c2fe87430c22188430f830d08c20ff40e581c30c1e29342428d8b1b7a353c08584210ff61f7c03983c70fba347c03d9007193d1d0e38585f5002250c42ac83970036224a334c01109de45442048419073e056e2ac83970036056a058c0b1227d10666b5861f0c36075423040b1821e0044058861f07ff17d42fc8117941614fa087c559002102c6385874306190046058811707fe50fc058811707fe043c37d885300220e5c26d80150a2a070c2318419074d159629a8537073e1dfa087c3ff022e13dc27a810f0aca1cbc9478bf48acb02c41ff943f022d043e1ff81170162)) (q (ReplayFast.packedGroup 6 0x358c0048289193a34f411d82110f161d440c583e91b99062e041818a85bb0a2c6b1854b16f608646e6878b0f0e1d448c582dd2296376216ec54b07d6327404184e110c23322145ccf10012071c0e781d503b20a2c684823d05da0b746ec854d00820d84109878301fe45e40858c7d1b750a2e6788cc9006a002414582871a3a34f411d829904221e0c3c987a507be3622145c28b1baa2164148428b99e2332401a8009050a34741458d3d1baa08ec14c94630f061e4c3d283e11b1109d613a8d088c3b0c5c30e48618106168490192290f061e2c8a787510796027c250834326820b046dd485986ea0dc469b8d89001207540ec81c7039e33c4684823d282d214e1768a80901f14e4217480789fa4a5a400c5350a5e16523fdc0bd17151fe604a93188fdf4a5416a47d98e661eae2ee860a8eff032c1b545d78f56175a3b5c34d0519174e30a81090ba50e8601c83a08eaf002462a824519bd1d560e583368e8b1c740b484cb192d1cfe39887548d070924126868287131cd41c4435d8eaa1cd452041f783ee0d741c3473785720c543a246f5847a08fc72d46f392ea3fa2376c48b0a191b7e32a87a88db7460c24d415f82be07ac95546d786c24c92369c10b1ed91a360858cbf1ed91a062a38212872b0acc1ca467f8b1a182231ac5850b1614fa30ec31116c618cc5b74605862a50122bdca5b06262f722bbc5370a621642158c20d0561159627393b48a3b199c180451ba3ca181a277c0e1013513860188185013d137e2a5874118850286621803301421e2a26ec72d0c151216347921088ef07ac0f7894a88b316643714395860e08747f4435983b613e40e484ff01f626b210fc21f19ed081e103808100250bce3478494843f0bcc10f84f909fe369c05b89ac86a713f427f81fe85e7087c1f691c8843f087c6d381db03920fc407d84f909fe17744d6421f994638a41ef8d211bc6152c9018787231646320dec54d1bde251a0dbc71b289906c6084843b0347185420f417582ea147c28e821f04e505d610a81750f06148c3c9827282eb2cdc10a410f89a2079c96740b182e607e426f81a2815b131c43340798cca1172039c80f100d004627a86ed037a06c40db84f309ee1bcc37a80110c5e01cc056810f00f22fbc4a0849314622ff40ba8a9f01620c5c5da88570aee469c36f8bfe82eb13dc03c807309e602b40ba8359176905d6056810f09ea13cc03984f700f22fbc249801117fa28c448684670c5e1bd40d881bd0dda0c5c8ad8063077626a4874833d166246f203cc0ad09b6215c0878073002218bc37a84f709de06c40de86ed05e6124c03c8a1d17762ec40ba8a8f016204941888b610ce2460ca2882d905b632dc54d872906a505d605684db021e0bcc2498175002101e6056810f05e6124c26d801100f205d6274889280f302b408782f30926136c42b8073002218bc37a86f309ee06dc0d881bd0dda01e41ca8beb154a05d451b4395815a043c26d846700e6004431786f509ee06c40de86ed072a277418b915b00ba018ca5a8958872b02b4087849310ae119c03980110c5e1bd427b81b1037a1bb41ca8a2d17da0c5c1a2857a872b18bc37a86f309ee06dc0d881bd0dda05d451c834509c2134c5088d6505b2460a0bac6d302e901e6056810f05e613bc3949237038201e4229835392a61b6a179c0ad09b6215c0878073002218bc37984f7036e06c437684f512162f8c5d9849b0e5e1a3c8e68a2f153a1b4c5f98bf708ee384a0ffc567074505d65f68c0b177a0c5c058410f815a00440ff84db02ea156428a851303821cbc9c4810e83ff004405680730de613dc27981b703621bb40ff8be50a362ed431784e509ce2ffc54f86d3146107fe27b807309e602b4289873317f505d639484dd0a25043e25c86f90a2501e626e8078815b043c1cb91e9007e03e403980ad021e0e5c00a83a70a6a47149d38011135a0e546e340ad89e201cc27b8a3309e201cc27b80ad1542043c0088be7024a4d241cb804119720ebc62840b1824a121ca2a40ad80e613dc27984f117f2138c008807309ee13cc2788bf909ea2fc4487810f286a214c514853f0cda05cc37984ef036e06c43768be7072e47a402080ad034226ac4d681c723ca0e5451987150e7e121403186ab173a31dc32880b10d1e1812058c5b90c5e06840d393af03ee0cf436e8a33176e3014365886910e21ef43e9832707020afc184830116e501ce087807303fe02c40ba87010dfa1be400884ef09e21fbc1e792650dae45443288395039a1cc48b28c1d188213c40ff8073157a1be4008862f0de606dc0d886ed05e6047c16d82dd28b20cdc1a942f389e207fc55e8a5505e6049466583b719a10e5639687270ca10bce0ff8394816301cc05884f109e601cc22c82f3149a0c5c30e8bce88ff07ec1c342f388fe01cc27984f105e630e43938c3485e711642b288630fa621643d8847f00e61be427981b1037a13c431a8bcf05e64fd231ac07309e613c430ec73518691596008862f0dea1bb434083b70cfd0bce19e834506822ad45d2913529120afc1798b8088ff01cc058c72908b219cc058445980e6116403984f309e230dc3968c3488b313cc3978733187510660fe851483ff01cc3978729016305d4058801082eb01cc27981ff08321cbc3998c3b08321164008862f00e618840ff872f0e52) (ReplayFast.packedGroup 6 0xcba012c0ed004a05f49eb82b1081e230c440417d81da05f4105820d27ae4584440417d87ee05f4076820b041a4ce415486fd038a0fe48c988b287f3082c06c8ab304c90fde01280ed118a083415888c307ee0cf41a08a2f12710fde06181f10416083499c82a90e16179c38281cd03a64b8c47483f7061222621fbc72306ce1f5479d93e90fa212fc23387ed07f20fdc1cc83c308c612ec491892b0cbe050c25248c581da083c105820d267245841548705295a23d2158c2b1041608348b08910804b009407689331187082c106916082fb03b4105820d22c203b415893d7118605f4440840f122105f629885370472082c2c9817c9187009449948ad818603ba19dc34116a90ac606b85fd056101ce0e28a10804b03b499c86fd041a082c15481c50a3203b499c820b259608348b082a9038a1c2c971820f039a1c1419d81d30dfa14f401280210c1e119c91b84db085e22b449188f511d224ac49c891d0cbe01ca456c70b2929227e208921481db083446a80ed151921f6106828f051a16e404a81aa81db03b41b188dc81db23542ee833d1692227c50e88c9069a23140b380ed11a61344a5b8095118646ba076c34d118a23543998a1d119217748ac94b70fb2233404a80b710fa030c456840d01d922b650e88c9057222b433fc67f10b1230e3bc88c296930d8458e4b3786c60b82596c09502712c7605e8138960302f49534a3d899628f257dc20d145f17941474a1d86ae083414785dd11a923461068a2e9187079c268882d14f21c6c438820f068a230c3e8877715f6047c172862f147a1b3446886a315262312461c345041e230c4628a9311a228f431788d9869a0b82461d361068a083c1058a1d0d4616e436688d50cf6182446c858d05fe22b418388c2952705ec5494afb868a13440f38a4f1112471c46288d102ca2a4a571c20f05c12b86107820d06a247aa55cc1e1264213443e0947f1052055c53c43378e061bec1a4948d066d2ace00d802100e12046408931e95630d841744aa588a24ada126c24d04b23e1254ec70b0dfa1a4a54dc4c909a6133c61c4a93841e083435b833a8d9f1344367490b92162e42548c49f25a52a3e0a981571ccd24163918904951b177414747e78e4a1f9c3034a178e5a285a3e1c7250f851bce37a86f28f731ee43c24811a2922042540c36702d232aa53dc667060529e638d8508815b196c05649c38d5a0d548ef4417935647b489b40ad8622270a039c41700e602b23bdc13d06221dec15249cf8e420c5c4e74a758bca0d9220bc4170899296e39392a8920b4624482428b81960a2a529c34d05920b7a528c2b323b5293e1a191f292eb02f44ba4a4d8cce1a5a523c23f04763962522c1e502d2063a51ec6a10e3a1b323dfc7bf264128e60e88714946f0c7c16342ff8cce0bfa519c171066528c6101803301064a1a10cc2030a96168498b82188e8300bc3a048978b421d062a5874104291d5616482ff05fa1c0c3aa409d8ac20272430c861112d28be05b828c945b12fc9234a27812a09d2511c5e92501287e16482e0943b0d0c9994a178b1a1a52509c5f10805284637e85188a3714ac29a85810a352806319848729251ede0f68b590f6e29624f1c35707112776a0582e893a717746ab44b18e2a12c44de49c98c9a1a624dece1d085d26ae1a09332935313440f391f090c715bc3328d06865b16cc196828290c32184a048862934f07f458c45a78b4e16a438a49a3916621ec15b88ac9337178c2e8853e92f7275415c8bde8ed709e43b5497586c2069a494c92913ed259e5558bc3183a50cc61240a3a54207d40ee80fb014645124acca0112b22a341a28bae92b30cfc5484953a4aa0fea4a0c961056e29ea497c65f027e45ec927492d8e5e5342494c94d0572289a0a3c1471225248630f842e92332c344e982b917b9245e4db8af505722f0a139c2990b464dec005827292271994230490f93c62f0a486c90d056a0acc4cc490d96560ae44bb490b92160ad4159899e921725ec15c8b2c9127498416f48679fee0a64810486390c23dfc1238fb290c3094c5ad48598be6017a429c9690616259a044c29501120a3a1aec35d143d1e9637d870b0c191bde21a86f68e1309741278fd888f711ec09f917b1781187606582ae8a2f033434244e18ce2513a24cc5350a5e163a145c223055d09d60b38343032106ae26581aa834b0c2494f418b817a06920c4c00903aa07640e381cf031635349c18dbb04ea37341458d630312332416d8cf11a12376411e83d70a9a0b766348854831333c40c58d4d270636ec13a8dcd08720a2c6b18189021200240ea81d9038e073c01a812d0ebe1e24684823d265d0a2e0e7818b1a9a4e0c3848275097237340e387010a2e36ec00481d503b20dcc387836f05b20b5c6788dd91992342434b854d006a10dc084823d037a4d5c67286bb0996134430e8c3684eb0fac64e8cf107d20f746ea8c751b11062e678828b031609d41f483eb052509d613a82dd0066327216ec28b1ac6062c68e83210012075438481d90e02071c0e783ed0dca342405e885284eb071c1458d6303163474190800903aa07640e7827483170a2c6b1800906e20dd469b8d89031600cc64e82891baa34f42a5823b04261e1c8c583eb093237320c5c37506e234dc6c4818b1baa168416e418b86ea0dc469b8d890516))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be419746ed8b9a177c60f46d18c9a191429f45db8e4e176c32b860a8d9f28ac96945638ac6154c48346cb82a6174a34fd143109d19fe3a493648ceb199434b46538a62282a306c5dd0cfe1f6202bc057274905ee0bd86b7069a521a06ac0d5004d16661a885990502337429f45e794561ba472942dd8a9a095c16e822e8aef15a410585510d1645946b585b30a7d14f62b58b8c8a771b042e045379f7e39120b0c1eb02c1145e382860c8a17073c51c44178e3a105a152c1e705490cee38e833a8a130d1451e435586aa470225ec1ed0dd912961a2874488ef08ec37a444b8a6a12f2032c0c300c90a6629e8298884b4dcc3ab43fb8a8e1fca0f9c1f308ed0fe6249842487ef1c8c54543ef86a22762008c01119810f9e0088d3887cb00446374395802236aa1bfc0111b490db60088d52866b0044676432380223262190c0111b610c160088d8485e300446cd42e7802236da169c0111ad90ace0088d9e819f0a5c01280ce813300c404c42b1868619d2152c71b24350a8e019888e853f07845b242998cd60b4a149c71d28bd09ae18b9406843b11044c441c183c22d620bec3110549058e330947482731bcc7be8f8f049238c2066c0cd22a103b603080e880df1ca4944401b95f6006c09c820b04ca02dc559401b82fa0094010820d003607040768163116623b409c821d114602cc43f82b504d60a4c1908f89047e01bc72b4293841e008400d8f8d00de291a135c20f041608347f183211fcd08760be88b307860094105821d056a240443f851711f209ac7c082511c9e28347fd83f51ffd09ae012820d053208ec7c5421d827205f445980b707ed058e468816303820094159817d02720fdc05e88a282c707040be802506da0a5c107820b041a230445882930e3a23444d1887b1fd634b480d902f018207bc19d829f06461f443e481bf267e04dc1788653060a22ba076c1c102fa03b410e817d04d605f40b1820d02720a3c1f3904a852723041a088b084d72c74451421d963a22920b1c025052e0acc4d1813901662272076c1c102fa00940bf88a304d60ac417381b502ce23b445888f306fe0acc2688a510fa21f243e587770f3620dc0b186f10546087407688de82c71c74012820f041a14ec36685b90c5e0a4c04a82e302c50b9e0be81c102fe228c13582b1041a0b9c3e8886f06fe22cc47688ff066a1a8c38d81e709a21dcc36788230b7214241498025041603b4471821d1ffa0f94800437f804a083438e81e5250a0acc09c828f116222dc04a85b926210cd610688ed11fe1a8c38d931907f21b3a173c77702fa07040bf88a304d60ac410682e711fe142c98c42e78eee083c1068335250a1f2c41b82e711e6134498c91c7012a047c14985b9262a1b42173c777066a4a143e5883705cd0cd601282b302721fe445b42e78d461c7417384a50d950b9e3178ae2856309ac0be81c102fe228c15882e7117225e41bf833511e90dfe012820b041a40048118299209d0cd648084cb02ce00940f282b3250a1f443e487bd24ea0dfc19a928f12550dfe10583df1ff90cd63f6871d004a083c105821d053e0a74474891109c213dc68183fb1246112c99f42e7841a25e41f7828c856305f40bf88a3004a0ac447688b105664a143e887c705ce0cd48be84db11e10b9e26988ee856305f4158837f165a0b9c26988fa85cf22cc173833486ff05f40f0888c866b082c8008fb7265a08fc5ab8e8885cf059c13a8771101a48bc26d88fc856305f40128297041a1c740f282b10566268c09c828f265a02542dc8a2c85630794399817f04164a143e8875b056212fc9968b57027202542898335128614dc24282e6866b009443d88850182018c07442b1a50a1f2c41b871d02ce08344d583f9192d09ae0be81c102fe228c47b826b118200940be890905660834147904f07c6412a135c16702fa24240f2820f041612fc13588eb09c20cd449b84c512620dfc48a840b05610dfe25f80210a6e0f3c1d487e0866b083c105833503860bf2158c025018a17ac1b6820f04160ac43864335841e009414b85370a321bec0a4426b82fa242446080250566082c59441c18382230413588eb004a05f4484820b07290706107820d066605c4135817d004a082c0e0833506fe15dc1ca88a48aef00940be820f041a0ccc0b881c1066a09ac1bf821d15260d1447e84cb094a0a34012820b0aee0fbc7f782b5016e21fa2bbc20b07d640621bfc8e3068a228219ac8b3068a22720e0c17d004a0cd40e0821d0aed0cd6107820d066605c419a869f04d62a4c01288e311ce22bc45082b303ca132c1bf41c182fa07042bbc20f041a0ccc0b88a93116622d444e871d03ca21f21bfc74507f249b20e0c17d063e2a4c107820d066605c41058fe502ca00940e088a511520acc38e830706fe1f443e487c70f3634442bb8799245d15de26388a68383082c252900503820fa4800453b8566079493641c1841e083419981c1066a1be454984bf09a2132c28c8926894b0834644438b841e082c17f426b841e082c106833506661c0ca17417d88fe05f4010820b003609aa197c1c3071505f65ab84a5065e082c0be857712ad129619788b887f316e404a829287ef0084105801b1f223fac037823f1cb90cbe1068a8c856304dc17e417d97b2083c40d82de81db083c10584e10a7a14c429d853705fe) (ReplayFast.packedGroup 6 0x1bce15f93208cdb19b421442a586860a92122c4771f1e38d41228f7e846317cc11844778de611dc128824f1c9926c6694823b19c122be8208e7b04a23eba126c1310266009a11fc9b1049a405c11f8fd889f300cc27c4663807211cc09a45c78b8e198c3e146cf8bda17bc45744fd801213f210cc3910431138636784e094170ed471e40938872024a503caf914c927d673e90d904b23ec24f9c71b23f11e963d2869a8ecf133c2668a6c87630ec498746518e2219423a2c7450ecd1cee017873a93bf29ac52f830b14c52766790902b088640a2260c4c1157526f69a4869493572a4424e49a38a5614d43284989877638e24c2c3ad075e3912365c02d0d95181e3038fbb1f920ecc71e49819c8e4712484c90921e60ee4748490987562422303cfbd07720eac71c451b8e5a146c99386070d2a17b4368497995aa2ba41858b1092d739b44afd073075e416a4aac62905c10b3e167913c92870c0447486fb0e16450249cc54b12bd24de73383af20ad23a6469830091cf23a4473493380c625ca498c423275524ae30182e4924f15a438349239b5a13442618ab6923b0a9c13244078e16101a358c6b10d6a18d248ac5671ca1244638781d508c524261d78eae920f430c482d0d3075a42d22b8c5710d2a199c11b40a7814e451a480d183256d23fe38a842c8a2f1be428b48fd8a8e2d4a47dc8d3085123e6028823491ef018c4b848f58da22a72479c6d10d2923c623394c2900f26644a48309130119b6403866d0a7d23be4ad8999136a50cc4dd465f8cbe130426189ba91db07b44a248eb8d6a14fa474cec11be6055c70448e79d8237f2471cbc314820c245bc48df875e42da46ec53d074d23567a290db0876433a469c66f0cd614fa2d8c5b1085114663978518919316ac29f46b98c521ae2460c01b23362302462c8c902b22312468c9850612267a466cb271181232670d81571d0d23160a98f528fd339cc3f490ae9187086c004860305f6169c29f48c18c9622e639286e2916f1c0c37c8694916b307c23a48b380764a2a458c1fb01f522be368943a9153044401348a780925112452ce15265d228e8398f9720de3b6c6218187114322343c5489da28e11922dbc2810b6d226644884b4911f1bec385860a911b00c43b08751279122163c58210910304540a7487fa8da0b9243ec031030e020c9c8821090f7102c5ba486f8d8e1b1488e484f8a9a4f0a418c1870a961f6a3efc7f90a3e1f7a3fec54b0a9a3dea3fcc0e5035b00cc0d6875c8fbf03940418cb30eb9117e8a3845e8ebb00cc69f45c98b42137a0c9c5a1032514a62f685c88a1730242058c40896712cc285412d912212ea049c109030e00c4049875d02590d4e0418352834715242d083910946185441885290fbe1ff40d147f387ea2f223f7c5f123f51fb64b5840d08222baa277c02b09dd1f86245841112090cbe1648349065d1f562a78b168f33153401a9347235a21543c693c28efb0a9ca6245778a96084a07bc0f70aed14f607b853c8b4f03dc2d344b181ee12c23abc0f71379028e07b80a28b8b03dc2e2474981ee1fba3a2c0f71bbd1c5607b8e1c8e2303dc6b5470781ee395237fc0f727751a5e07b8d308c0703dc94a456181ee4bd227ec0f7239d11d607b91a088df03dc8b2446981ee180a086c0f7021910a607b871483bb03dc0ee43b1a6264efc4aa435983ca0cfc21491f4843f087c1ac8af308ea2bc21acc48108dd087e4f889f308d227d20e4cc1f0d2d015e07b8057074d001600780050135060608281810259062e1a28f3a81ef062c10f83e90e221bfc305818b043e03dc1f5835881ef29246d081c907624d0c07b44f9a6de30821a9d20300664dba179c5350a5e164a0edc561105d07260ed846709f213f424b81c883b70bcc0e4c1db039203da0edc35303b50bce38382f301ee0edc63842f386a60bcc6334707877a0ecc1dc80f706a635ba2e4c5c90c15024e8a787f701251bd617686d283b7076c6b944ff84a21d0227dc5690b250bce1d982f287630ec41de8cba839336841dd83ad039231e20edc1db18f20bce1d58c7083b70ecc1d78da083470b0c00781a283af153486641d184261e243c38835231618fc293914a831713fc0c586f509f213f43258494839338ac6b9418b89f613e4179818b0dfe07248c98a070e8a076c0eb84f909fa07240e887490e0e11b418b8d088e930bcc0c584f909f62ab23a2c4ff0c961bd2386c015180d1c1e179818b13bd0bce27f84f909fa1c1c21c84310e1a0bcc2ac934b19991c3627f85590e0e10e4629470789fe36bc2ac87072696331a383c4ff1b5e29246df44ff8dfe1c1c25f86f509fe1b8237ac18b0dea1c3455746f589f213ec54d86f50982131c55f46f589f613e454d8abb099a2ad227fc18b09f213ec3a286f509fe1d243ab8a9b099e176461a475789f213ec2058ab48e93130426384c9157e176455e44ff8e92132427c84fb09fe2a7c2678bf88e9313e427d84ff1542130454f46f58e9236746d48db908861bd23a4c4371b711d160c5870d0bca2aba386c18b09f213ec3868aa715511c3627c84fb09a2132c60a46f599b610dc3be8cc683170d8425f81c903a2062a32fc9b3099a272a30cc6630cc21c2c2e59336873b197c9338337089e1864a38839c8de307ac5a5444d8e36498a19bc65f08990cbe19b80ab0602)) (q (ReplayFast.packedGroup 6 0x218676d905f1e562ddc8374245848a096e12d8a4684bb299c12e886094cf41c47cb825720791d9e3b38a6716150ad615a8b2e94433a9478080e120e913f627e823692bb131c4ae49fd98c62aca468cb27116b28845b2489391260ba22e7c5cf116909861308eb104ae390a461c8d1129909ce1c588c283a31b0c0e84247848e09ca08cc5470231265e3298a8a91e71cbc56f48c98d6a27f2454c20f11510e7610688c88287050c1ce405b802a016a051c3730145230e33388f2834710dc0d14599841e230a0e8c54903a115b6570859888b3006c22c44c18ada265a0c1c18309822a1a14cc2990456266a5bfc0bd28e52df67618f0d08763c0a510c0e701ca382a507c15702b238824bfc223147d1c2e413822d0e1628ba3ceca0f0f3a2882469c3b123ba04e23cec67b0cfa446a18ac8d30f39089613d8224861f0c54187897e880b08ac1334073880601cc2024b7b867e2aaa5b0cb61088610dc7af4a99953241ba5bbc09320d52dd682e83af1cdd2dce83a86c520dd2dbe5b78b71806200d47654b6f9e2600cc75e4b699cae3b44071901c92f725ec5874b6796c2440c21d8f6296cb39a40718ee096c741dc798843b21152d867b491090872445a5adcf71225210ec88f4b59964e2d224dace530dd22be232fc65f13692d5e95f8236969b41d4837843720d5117e089845e9697442c888843722010abe00c9412833f0aac1578289033d035606a840896933bec7e582a320491f9e3f18c7d0fcd2cee9c38212966300bc0344b2d95e2316253ec72f2399275653e89d495e3482457843a596d2034c06b83a495e32bc4729852b28192ca607192c6938b0cfc5cf408d9a6e02323b3c767140d26d64e289b4844b089401349d196222c242688a6a938b274426389c4964f41bc77d80e11d3d2c760fc84e7237d175e2eb835495f7065c3864af9a56e45bc62c4af388a2475a578d2091ca626c459d82a8833f07340e2819e957f086c004425f84be3e5c83882591cc5033e06782ac956b10444b840d581a203520ccd34d0a4101460288408832f06640cb81dc92b726644dd834512b51be637c94d8940f281c5794a2b8df628aa543cabf098e2ad2515c7030e1619b2130c25504c23f724efca2b13bd299e2698a66945728ac18a8307150d28a651493ad0a7d2bae9c086b70ca92ba68cd86e295c717048c3857695bf1994a0a4add8cf2151436549b3a2fe3bba4b4c95b1366132c4dd4319863225a256bcb1b232912c622984b095ab0e7c24b4acb8b4213fa46cc2d111b125564aa8ab29593054c79849318ca624c48f24abb817202a45174ab78e220f1a18ccab706260c6255bc945062a253a4fec28113f92ace170936905d127a64f782b713d12aa657382b71591096e127825b1c792a3e2a59190949316843a0405380a607fa457ce7902aa3d023dccdf90052399218ec31d0f720852320d1b50c8222ba2b7ce530add18ee106863a90a7214c4b945e98bd2298a457d041151e3cba23bc8af149222bc12d8aa8848b3e5c7318255207904e609c824508ee5002052d1b7014a40f22b7ca3f07464ec42b78302955f4fe47e446c98d923c224b4c93d12e60c5c4b4464182b2055c70b463b8b5e1b420a4c149238516be2d785b308dd043608694728a431904290863a955b1eec18e4aa99cce09547cd4a4994923902553ce7d0d823a02550c553162d130654d84cd0981222e1a2888a9473061c44641198482084a03ac077016e01d208ac115023128d638787010d2923ee3928694901f1c2c3e2c6fd137916c626d87c48b5b16b42d843db901e0f6a43aca3508162952215c4db0855097612e824f1f991926324847490c328e47d6408d880a100c97281c503a602323a2d21f0e89198e1a6887488e70dcc47d407580ee4d0c4309349007636d403a804b14f611cc97e8a9315422e2c3314aa1a87603ac30e85391a912a0e9c782d495030d8c4664a198cce0b2a430c473143201dc430803b01922a0a430d343139200ec5069343150201dc50c8473116221842bd8906939327248f4460587ba41fa2bdd3d50c0a15ea430c07700764d0c50c84731b6a032443091d1120514ce299852d0b252a7e3688406921f243c57a4a999e56110c83a4a95875a416a349c7030df21a4a4fdc65b027a4fda458c0c9116127b64f6834113f52a4e2ab91e89523151c3ed4a8da60e2af2384c70928c92a2e2fd82ae9507474424f44e1a2de19542704a8194be01da491c50112451b2e21d86ca94c307945304a018e3228020c0c0310301175e57085d694db0d845984a658ca64caa4d8c6531e8508f611e89b094c7079c8b844fd843613f2518c391146129862798a8094030c4450045d38876174a4e7c487139d25b61a18e3685975214165431986322682486c90d12d92046208881092db2b7c4b682b71589297e32e88e9a68652d23d6cc930f5a1b4a17ec8e904160bf2528c291147a0a0a524c24f1ccd291e73c82511f5928f6148832b052928e612990c6945f521492b411982320772198cd3f2532463a121c28d06624dfa11ec009047a090c66f49b193620022516c72d0d290cc619882de94572a641878a82943b28ac50e430b95ae2b2c1858ada94572a541a2833f15b928765368a6114c5222e0f2871d11152846a62801d12dd1f9e8a3846080b7451c228805a8b8f16344f085c70fcd) (ReplayFast.packedGroup 6 0x1c949a486e087fb4fec0f5839e83f707ec6be9343232e12742368904873f43c423d83ad15990e1e6f38c2e858750a4424423f805e00d471041c5870e08fc0e285f90806159c16183b9076e39aa0e2c23f0bf2100c1cf838722a207141fe8b190ace15cc4728269043d08fe161906d0bf2100c2b38387155e0ff41f987fd006a235c11f851f11b6151c4708ead07d20fb489286c9030e020c0718c81079108fe2fc84030ace0e1c46b8aaf006a15cc11f86730586156c10a878b0f0e1e143a8918b107624ac36483ed11c24f04840492b8eba038c2bf8eac91af3a541dd90fc8ffb38941dd8f7287fb17e4201839f08d60e1c2fc82c30806159c46b43878bf2100c2b3857316cd0b0e2fc9151038a100c06686e9070e159c16143878bf2100c2b9856704cd0b0e32e890b06ae0e1c4854253a59615cc9724249843a2d6a120c2e513ba4e0204dc4a10585009e01393431c5a3da45da8f69004e4d0c716824907c23b1407183df04a6335c2a9869104823d644c083fd0ace3d2c04d8f190ffa4b1c791892b23b109267b482491eb910864c5916717450926013855304823d644c083f31e96026c79b8f19172a1f7c7624241804e4d0c1d78e2c8137009c9a18e2d0aa6026c11c82490481094e7b48027268638b42a9809b0b1e159c1d78f58848313ec78e40279ed23de41d68f59004e3b1455f8e2d007602dc9454027957e38b478c803b1ef2009c11c82411b6a3c72013cf69004e3d747bc8f190a8e1fe479b402787be3dec01383dd1eed009e7bc8f1904a63de47b48abf1c5a3c6401d8c43075a137c3c187871eb2149c2d187f72316013c79185c1076e08340488f75004e04048f4852b1a0e343c2238f6f0842131c20e4283847201d204dcb971c5a3cdc5d98ec501c200ac2ee8f7b1e3209443fe8b130f061e2c3c380ff0ea21e8415d829709fe4b1c002809b0a4e166c791807b05060c7c51e82c70e992ed61dc8f7497673c645cb8e2d1e6e09442ee87fd005e08543c3918b1ef60f848c78f5c957f2afc7bc4b97972e2ecc7628f3726863de478c85471ed218243fc83df1eb92ece9a1949c972f4d0c7bc8f1904a7094c79b4abf87763da254ec493172d2a2e7028a8b1df91a5e2f88696825f2a740974a898d42130c4f94923839a07140d048f9a68622d22ccca3f0b32460a36dc1d3060223e2157c923151103ce38987010f5500f601e8135055e4d0c07944ab82d612aa086ca190db503ce07980f1021a2afc5b34531976202d40fa91e90a6200e409880c901f52ec601c8071009a4ddc5b34baf809a2d9a5d6d4c10aa2187c8f24ba78e6647fa3d6c4a30f592e961ee8fd6974700cc9a24a4d80664dbc62148658e6229320b7c16f10c92ba630a8dfe919b2ba44664ba1a4061e2c3a88783229e00cc2d08083079648ac04f84a11af501469728050973b0ebc7334a2b945611720cfc287033d2e6e1d583b91cbd2e662e490629723160c1374b8d963615a409c4a0d8cf24d7238dc5512715095e01982570e36149c915479f8a9a00bc12a82148e9b2e2485590a90f3e1d345c490ab21520eec738826714192e269bb82e48e9b1d345c690ac8e9b2e24855874d21320eb4854474d8e9a42747d39035171242ac12993c1107a2e44423474d8e9a40d485480e507c23baa3a6cb89215642a43a6879f875a42623a6c74d1ce22e248559035009a3e9c12985470ae60ea48c1879f18b12e468a7878d1ca6085c1f987a6971b3e9c81a8b892156094c2a383ed21523bac1ef87f921391d365c4874d21552e2681a8fa717123bac01987971ce20944442903517123bac3cb8e7101c23e9c1288747171a42640228b3126ee3ce40a99096971b1fd43a8903517123bac3cb8e7101c23e9c1288e5307e642a43ef909d07be42b45898d6109fe1e1c209859f07721e848c582bd0b820d140874b8997122e3484c80590ad20ea41709183050a2cb25c6c3af21512e26738879784c601d23a6c3bb2151148e62184df0f0a148c9ba45c381021e5c3a6918b2372027c1a185c293531a8c1a189a8970717eca624ae980361c942c2858b15d107ce0f983849703179405e8d6681d307bc0744b7788fa2eb25b3c26700e91b8645b86e0868f00cc1a393c496cb08e43008b1b847201d41d8471b8a9a4e1c10a46518aa210a458d86508c93086c004820b0c91113613192ca8543086c15042e38cce4aea139c2bf05c506ee358827282a31c6c226929d037206cc0dd815096c31f343b48b3b827e11e45d54995827e11e44ca40ef83d2018c2478721062e2f840774b2f80ea03e2593c07501f9068e2af81a296170dbc1b9885e956f11bc55b47bf8f7e4a1243dc54d1675212652f887527f60c2443d8a5f1091227624b86651139281e3c488350c7a4d1c30a909e8ecf1d9c503495b8b1a11aa028cc5900a208da465c17d25b6296245cc95b056e2d1c1a28a7680533a9c0148e0a8d27006c8fe86930dda22e22b5c56b11952b86752911b076a43b256fcb6116cd2a2e1da8ef28de32de461186f114812a1e7318a67876a414a110c55f044110c6218843d2211031e0638d4886f707341bd8f3293eb475c172499393262bd236fc6df2305098613089f4944b24e47d085431f3d07c60f981f0933b07cc51281e9133928960f981f11449291e0dc80e891db088c96541f183e223b24edd30113b5))) (q (q (ReplayFast.packedGroup 6 0x2c1a0d2c1eb034910965078f6088430784a1243c9857e296217ac7cd0f921ecc3de86ef05e9090e411877310421ef41218274873f1cd43d543758c8e193c29f418b89a2062a103c2070cfd0dce0f4877a84874df493a4037806e09ba055c34d015500de01b917504850dbe1798997121508ee1b78f571e220dcc7aa823b06ea3d3c2d087971c3613fc793437587c20dd211dcf1b1e4e3c4411d837506de3d5c78883e1282e3d3a1bac36f05290dce7a883731ea20e7c1d688b31e990dce1dd8e1a848f1e4c3c7824686df0fb42ab836f06e347a407c436f9ea20dbc70d93b3009e3d349a183ad1ea90dbe1ef8f4f1ea20fb475d85571e4e0eec1d78f551e9a0e5c00a8f11238a0944199c3f30fbd0b3e1fa84208157006c3338755143e02ac115864d0c8a23aa158c71d26660ac4434811f0f7a1bcc1724141a50a1f2c41b87d10f8e1ddc3e4871d03ca0d9c27989e70d42291491884a90a12450c01883910106463c30a8109066220f48a787f71a3210740618a610892050441980130bd6233a11eca5f0c1a243210fc0630eda1d6c5238baa83b310345f440538be2014c50941d59db641bc0ea809920e5075636081d481333e5c795862f0aae0fb465483e923d23b6c1ef8015003241bc54c8e6320be218404180990fca076429386110796128421741d990aa153431782030c7e18f45b98673209a07642d282872039076600487e507221e041e483cb0ab60fcc25083a7085e071c313862308d2126204cc1870ec61d4c3c680990252018442741d58a9a18bc901922b0f12149c2d088350c7e417c1ee8a98839f185421d810919f105be13c8333039a05ba0e3d0710aba414a0c4c3fb0f1220d433c84430d8214820acc789106a2ba207ed34b0a5e4d5204bc097002503ce1678a7f13b500260ac81d9038e0dd41b780f300122c9c48540098012086c13380fd039e154c0ea87010e1e0e5c00a823d06e206242ee847d22b216348e2821e86e303f411e8553072e006400b943526960dc41b98375093e1a3c2ee829115060b9211ec7130fb103f69a181590012086c0ec81c706ea0dbc07e8265121505660ac8d28839f4d0c2124159839e350c37281cf1a8605646a39377196a19cc0048cdf047a153442787830f1203fc41a8ae91a764e0c59c8d2682b3073c6a1800906e20dcc1b786f70d1e062411e8745268631740ac89eb13de192c17689ed1a4e0b646954745839e350c004821b04d91bde0e78d430dcb002410d8b0b04db4d0c13241cf8012086c1b881c7039e0dbc2ba824b04da349c37286f705b2099c69592d5143a192c58546f78aea09b469386e5196a4e0c69d8d470a8a19e457488550f1a0fec66f46e58012086c16d82670dc909b6136935f00120bb4125857504360dcc6a38a350cf2099c569426d80120bb415f826d26920b92136ccb50012092c2ba821b06e609b46368c5c8dcb28d4585421f88c6087a0a4c56902911b8622893968dbf3b9407190728d9f03844b046c981c2039c77f42499442038c0738ee6843b092410e844308724482352c2b912691a4e0f28c8a83b70e3c0ed468392d2259426489ca847f08fc789802d1c7912363ca882510ba123438f942b0cb61a0c08d466d8a920cc22b9d1e90a56343a2b8c53f2336169c372456f84aa4d5a29bd357001a1cea28fc789106a1e2c01a86150dee2ba2010c01d00410da6325836889571a94255450b841a2e0a258c553130107b626681ec89131ccc8ac4481854e28420f8c99d0a0207c20a1c143263511ee11c88d288ab206c3f34445896223fa02dc9110e890086010805a881717c449840538ace014a01bc03704dd0ff62728b34874b0f3c066439f816e0e1e1c38294816702cc5c58361070d0e2e2b792d2870f0324146436986c6233218ac4d1250226a41b488230b7209c43b98a2705210c062c686ce83db07b42408a78859f07840f181e512890b0e29b82c3130a2622161ca0b1f750a265be827f84fe009c21c8f0484ff10dc2218ebe832b10dc71140fb92fa03ec78c84391fa903ee21b84431e29032606480750bc60a242d5820d28a60c549a1828701f62d9c03a80af032908964b78c5919090656026820d05d20b840ca8111044a27f2107c455074907ee9a180f883bf01d4a5a4195841a09fc167418f969e09ba0bcc57104cd03ee9a480c9851203e205ac5df233619b2053c0a728a5028e051807500da01ac05b9453016a4d0c5b38e53269247a4654852b052208dc91e91a5058603242328c7d048103263328d1b0911028e2b78a5f016e514c05a867100ea0c04107806d00d621d49a1805d25a61ea42338415023a0324458913d01f6028c9fd81df151a127c9a488b70dbe32a40bc8295097e0cf40ca8125088a200c3bc876f031e06cc43c4195983a102c5f440b594be21d405a930927f6212418b8195016e07eca298a7a83f7297c05b80b52612212443a93fb062e0654333838b268601d4a29822b060229cc4cd829505b2125c34c40b580ba297c43a838703f64fec1fe839f03ea0cf400d80b514da03ea1fec1eb08f248e43b28805027e507492c86eb27ca30021cfca5f03f64fec1c3805d10ea07ac23c92390ed21f3454693610a160e7c0ca9343067a192c24b8692816b297c02e8875070e07ec05a8a8d07fa06549fd81eb268611e41f683eb24721da43e693610a16) (ReplayFast.packedGroup 6 0x127c84142c58a961e1c8c58b9526861fdc07f8109078e18442a89261047217042df918f0b3a0b1c672841f02fe128426584ed05890b1e5ca9343021210d421c82c507ba127c83142c58a9608e42a8862f116a40cc77087db06e60b1416382ef06450dfe2ee823920d63cac83980350a96518c3c3918b172a463c82f83dd20de10e4451426384da17c42c68859078e186c2a8938904c6394c1bf845d12b6415c5ce906c86ff16342a885f316be0dfc4b7801527290dfe6af849a86e73e3c2a590431daa4f149bb91e90f163c94052875110ed0db6399849e856b2aa415c82b485f70bec132433587a2212a012c297004a17ea008c01106e50c8e00894808643004496041bf802206fa182c0110e710bc636c86d50851012e02592d885cf119c34c847c85a71544306853e8567240459642a9a276154468082e70a7d00461548559286a004212cc85d283d004619182a926be15641b68011072a4d241cb83e5073e0cd400c83b50566096416986e105e20c14274837e860b10e40c384f309e2103426b8305103a0f7c3c68c4306410e7e1f283bd07290db6154839f07be4d7c19183dd00220dfc190818707ce0aa427984f509e219cc34782b306da10fc0ab84d70922202c40a43e78552156427984f10836135c26c843907cd106e1548559102620643fb8843083617041f3c2f10d764e221cfc323060a0aa41f39349073d106e21c841a80f31bdc03c8b5e880b177c24f42e78b5211ba154c2e705520fac19142e786fe101419082e70d821524154832307c216ec18242a9880a0b9c19084e906fe0cd415480110886061c450882a85530aa415984d505e2129407e82d2855310f415444a589aa0bc43609377094a0e541da83e489d3101419083dd09d20c1226ac4e9060a13541ee837e89d313dc274833485530aa440b44e99a32360c3f242578cf2095a252c4f309e214440bf84d905530aa4901440d810613dc2798aa309e613c45b6440587da0f9c19183df060a2a4c1cfc3e501061f748b384ee8717153412793c48603153428f42a98f1a2072126c49309d508f61288214836f16cc2e241778dda1f0a0a8c54b01ce03947018e010b420fd42df883d108e453c3c687a7042904ce33c92930e9d04c64878917009f0a5c1544037809e04c401b873f121900de0a88131009e1c3c0128133113618643e181310e1e04cc44d8037047a2d0201bc04f004a04c4387813311361864396815102ee0c041b0826f04ce10a49cd803682ef2d1c0998b2b02621c3c53b88b909a204cc027802502621c3c44d861902a225dc50281e90ffe28b4233862f036e16e428d415182621c3c027873f028324342c6889a82632d0c0278131140a04cc5958309162a199c1898ac5004a163450b83010c8a4cdc20285ca82671cfc02741318e1e25dc0988b4108221c3c0278131168225dc502806302a22d1c5a185c700ee396a098c7110e1e25dc50281e9009e0ddc098837d0f9a1f443b4875b0f8e04cc0318b3b167a124c0a091771666013c249892d077e4a3c53b83f9168e2cfc20a84a882831c3c4bb840d16660efc0a041338e1e25dc0998a0482632d0c502870f12ee04c4099c7e1168104c61bb804f09d204c42528b468263192c4e1411b8c6a46ca06ac8590f55013e5a180d5071a03545a2870f12ee013c599840d140a2cac11e80ee81ab2d14502848f0e1e25dc03181e9009e2ccc2068b41093e1c7c286811b104a2c544048ea107162cf2027cb450c3a2d0c2f8871516820e7c3878977168a1044595804f27c22812027c70f12ee2d1438f931d105a1f4c59585f114b60cf45a2870f12ee1cdc56285f1004a2d1c1a2834114ee2c842ea817114861eac44988c90a7e05dc0988133049a2e4402780d489d32cac59089ff068213a45a3414182822d1a38acb43071a2cac2f88715168e0504252c34524de29da0a0cb2b168649bc947823d14ee2cfc25284cb02811c5652d8b428e230e34595470f85521c3a30ec48f14090aa646380cb055201d49e887150c3a297c3bf874506ee290418987108e8b297c60e47158552297c57a444f83d604fc4ca84790eca1da440287cd089e1bac1c24713822a0b92154c8c701661c3c154861d06ee297c3bf8a4111c63074388c48b12cd1c3e52f8b42848716e4121461da612297c5e142a98196088ca14861d05524d0c48e45df8bbe50d453a46ff8a963292365cb630d963cb421b8026843b1bfc10e8983004d1c1e07088768e0307644db41959d52009c0ca8e268dff08745ad8027086e3daa2efc5df09ca156459146cb96c610e4221907c816b398c83a8f2b1f2e41ac2a686ca8013002405a4571801215c234bc0090d2d1bde0048a2a8ca3002432846f380122ada2e7c0090b9d1bbe0048afa832f00240cb444580121112372c00911fd18ee004863a8b5f00242d74115801204522d6c0090b591aae00489268cff002446e40578012015a29ec0090a79169e00485a68c8f00243ab45c58012171231fc0090e91188e00487148c1b0024388460b80121c1a301c009260517ae00486028b4b00244354475801211d2237c00908dd10a6004842883bb00240ee458780121c9c35586fe8abb18246ab85870e5a182c2f68397002e00fc6a442a7982e30945e184a5155503de00482a701ed11a640083c68307060c9858a9b1836134460a4449956a)) (q (ReplayFast.packedGroup 6 0xb2e7808ea5144213bc0058b30817718245204087874e02ec18391630be6274c01086fb0e6a0e9c04382cb218601d490290b5075e39ea1d3c307004201d48b1873513a6297c9ce83191cf6430c90294c6860f458c39989d308f90b2e42f882705950a0e4b989a1060e261a128c54b068d01f67a082830aa601f4a1a8eb880fb0a0c03e93431c3101f678783db1e8e3c9402e825100fa152c7a483df1e7e1f7c1f983f51e7a394c13285dd154101f6792825101c600ac11e83af0ff21e2c3c38f3f0ea21fd43d0918b07be3d2484a8d610b7e170415e83b900fa16740f28345286621444a9841285fb51b417e428387ca386414183a707ca38647a38f41075a22cc79e43a787ca38647a380d9074e3d241f680c91d723c7c4418f0e874f3d0405b83ad1e7a150c03a806b1d7247a42958f0f074e148c560867316ed0f967a383db87763d021e7c71b004212121e3c5dd22b10b4e34385ad05a50e7e1b08b8b011202e451d437f947e08ac2cc43738bba016a184c36105190b1e163865c85e344543619116858f0b1c2a985dd017a1cb42948d57072e005ca5c42c78aa600848f38021058e0d842ee888f15760a52163c1f710bd0b161ef90be849f10dc6e241198b420e442a2855f040a20bc3c18118837b16841c882150dfe18c43c141b7849e4cba0adc1b70c69052e52f8a8513ca0c2454b40d5845a2862068c559072e006400a865323ca1cb42c086f30d0e47149a8815b112210bc0de408b8be2158a02dc0210c11014e96c804900961bba010d3770b1250d402d858d058e11f42c4802100a647a49cc405380b6163406a87350e4e0b1c23e85dd14be014c4a489b913320c5c3fd88ee80a7052c02d858d01aa1cd439382c710b2162401085dd14be022c8a891e900a5022e23e81f104720f3c32f808b23d20b12045c47d0cbe022c8878fc91df2034488542c59c1239047578eab01a3152c2bc84ec8117197c23e8ba507ba449c7838f710a9613fc3ed859f024a06141cf894b01162542029c0210b1a016c42c85dd111e052c02982c51d6e0fcc06a8727058e11f42c485830472074c0688bb901ae11841f8837f0b360dcc17883c71d9a3f6c5e48fc4878f1d0478587df21fd0dfe329853f084652e427642c58812074c23140538296016c2c680d50e4e0b1c23e802114be014c1e7865f27e60f74877414b80b608e4010858d058e11f42c1814b07464d0c30385dd058a152ca2e8eb7042a1e1c8c58589072e005c2df859b27321e84131cd4b0575052e02d858d01aa1c9c2ee888f058e21642c48583004208e40a5837f286a11f4131844b1496223c0a58397002e0f6c1f8829506c213b2131c6530a7e166c1b9829123b24d0c1cb8eb727320bc400a83af074e439c1f2890880b71634131847d08d60084399860f038616242ee8653091214a43d5856300b50e7e52b8411129d0dce8878fc909be3be2178ce091c82137c757426380423cbc2ee908304723e6c01a82f11dbe137c2d0906304c64214547860484c71774010908304720bc47cd8edf18861e1c8c585c10d76098a178d0831f36152c79783e105e2418a191c54b109e1b049134305860a1f220dec45d08c2072c0e181d30d0a015a0d4cb2d04c905463c48527230903968718fb51de22e8486e402186e62e5407281bd26861634010839f1cd100869a181bd01ca17741f88b1f111e16242c6858302a247141d18aff1b32394c00a801d00424e54191829082a30e7c83783af20b103960d493772686162411c83eb07ba0e5c00a91c5078e03940a880e701c24fac5658ef482a30544071905f14923e5a0a8ced914923b1a072c3e70b4205440728df909be38c20a8ce0509be38f2072c0e502a237d21f3ce031d26039473043c7a6863adc11c83c7081616841f38e3909be3802205d3430b1a0e7c73043e7912e37d43f98e3c878f4d0c75b858d04720e7c1e343e58b4213fc764866d1f810f1e1e38f931dae41442a58330878f0f1c1d7905e878f16841d78edb09be3e5a1bfc5890b1a194c3288727271106a69bb93430b1a1774a2e837f078e0f940d4849f09360b1c228896a87cb127c1ca82c71cd90f1e1cf8f3486ff4ddc2c685dd093e177c163909104c63e820d4c58d03524d0c2ee823914be0f1c736907b005a10ec4a4899906fe3e821e3c58d073f0b1c24f43958d921b7a178c637278506c601a81b0837b16341b684bf037a2e542c48397002a005c3d5858d0bba17c49d383f12756280c24d41bd897e16242c685dd0b06194c1788b95072e2b5c00b8019037a0e7c1ca83f10816126a1cfc4bf0b1216342ee85830ca61ccc1f8849503060f54211853e872b11143728647025a114c25942f18b120e5c00c858d0b06194c9cb8bad2712187c229872705e215c20ded26f093d06c6427878b0ec21e0c3fb81bd0362132c8b9437f909e1e2441a878b0ec21e0c3fb854d021218540de841d22e6343457443738bba122458f8696864747642da8a510c590bbe51e863e835306a424f42c78e660352162c909221d098e2c6855127120f1c30d865304c61944399837f0bba08e41638035058a41eca319343172a1e2c7328edd0ea2038c63a887720c20f7483b42c78b1a4d0c70b83b9093e3cba162c239006a4ee401a8239042215449a1858d27120f1c30d865304c61944399837f0e2e17741628e6d0772) (ReplayFast.packedGroup 6 0x1e2c04180972719062634783cf08d224842c38596830b046400c9200803f159c22893530746007c216852f0c4e20043f785c4823304cc0959071030a053c22891d720623e5c0c490751532185c55283e907ba3fb4839811920bd062609587430dc10616838812b0072398c07e8a66829f41c401c8a86826704cc7958185008241c47cb903d029e49c483a414f8a8e04ac01c8e630f3e19e43c48835268e0ed40a79030830b04cc9bb8f2a826700e4731813302a640f20a7caf320a504ce01c824513e104ae835812b20ea3e5c2a681331e56053c0bac7830f121fdc41a81ce829f3e5c09590750072398c3cf903c826741ac095937702663fb483890751f2e185401c8e63207a09bc3cf8789106a08bc1da8b4d20a60f742f341338072097c83890751f2e1534731802f0abe04cc81e412b829e00e47318f97048a40f4095906b0212054c21c906f014e0fac838826f1db60fec47e8783030a03fc82683b505b2414c81886d307ba0bb42f38fec825704ac0a7d35f1e5504ae83581090072398c016903d02a604ac3af8789014e41c468b8f96814f1a3c1e78405134500e69a1934920ea3e5c2a680391e5600d4101903d20e209741fd86790f1220d4574906b23d215cc2ab81c720e6062483783eb07ba3b6c82f8ba1037a136c3cc8655206100e601c807517624d0c938907500d627849a5852f029e185430b906b2062472c1d085110caa029c0fa85a4829f2ec49a18cd320e600e493890751f2e40f483880d90a62144401e8edb06a60b7482f83dd169905362b38456828b159c16540b5828a3fb4137856900423e5c731811f0aa605345c383cf0ce641d405a8b950a9a2a9476d80df20a505361378553028a3fb42b480211f2e398c0a99031020e08e4836814d05d6053c9ab844120ea0ecc82983e5170d053e8188e6320da3e5c01681070472152c83988851f2e054c3b08deb087e0fa4837414d9f2e054c01682390422154c01082390f121eec9c2831a828b086c132821b022b4d0c13340f59ec2109445740818a9e0b2a021c8a7276500ae0158e7b1f5e410402180d9268602dc5b390d30e123bbc2a392c7103e2a44810878b0f0e03243fa87a12316435448385c1057a394ca1990c307e6104a021d0c30086434c0158e7b075a22cc85a404380564d0c73d402b822a434c5ca90c300ba045486981450056177449d826508ee41047d78eef008642d41ef8e53066642fa021c0f520423ebc777814500ba26cc16782c480573bbc07a90210102017423b90411f5e00ac08a90d30ace15a40218ff710ce05d207ac11521a605142ee805d01ea04860908d0081eb0454869805d029a161407a414d828a16ac1068faf029a153436890d6829b017408a90d3028a0a1c4d990411f5e3bbc015823d0f161e243a888350b7a0e743088673215e3ebc31d90d70c721b143ae90d107c642fa0a2cfaf1dde0454869805d0b7a43542a580f50472310c3c390c323162ca431b83af204242fc85a8567059618ec86b853b07ba434208ac57500ba26ba07ace7b135e430c1d790b500f32a84902808b0bba137202ac1c300f24ddc0e98713022a03d402a807926ee053a08ac2f900f22e2202ac0550ad2008491d82352932021a07ac67300f24ddc02a81d30386072c2b4820b05ca0ba417c811511020d841a683631aee03ac9c0858b0c2218a4126814501ea235425c818281eb01f40a284b901ea060c01a8fb0828b13b41ee889481eb12e40c18fb11c96436a03cc05503a6070c0e580f505f2045403c40f5a68615449bb807d00aa074c0e181cb0ad2102c305823305d605340a2823900424e5c2068b9501ea0f3c1659197028228244e08479024a239c16f8e7b06c21b3a206ce5b205a3e3c81f802d0d1a0842205c569081615441e780870b2501e66bb80790d55102e2a881d314ca14e42b4820b0da20b2a204c08724750f9e2b482ca829f126407540798ad20f3c2a880210b1e01540e9820b044629940a783e50c86187c03c42ad804a0ab21c1c31714810926249892c8303475c51f938082432e142cb40df82a6080c022805d071e08e49e183af0e761e0c06f8249012e06045a940978062048404b424982a615bc0c0c1072061037e0a9867304724f0c3c487bb06361e2c3b08031063a0d9c39d80db01be099410d82bf049215bc0c08129020606fc0c287b50fa20bdc375838284930924221823911a20fa41ee839520be09440908a3087cb316407b8b2c87b7345442743a7896e1be425a430f9ec643148818e9f22262b7488b430792d21a0c269895c8507214c187828285971654010858e84db2e5414a82638bba165c01085530b1e15a413641278a9a15247ef40dd8862440c2199116811b4b9404640bb8aa652fc91a858e813f1ac42e2407f8fde100a008d44b1e0200cc88d8217223a1e1c8c593c121f617049ae878b0ea21e0c3c78db307ba445c05d86c721ca049c01d8263004e061c43b809f01b20374005807f00e2004402682212029098e24791110ce6182424f849b05ae0e348c194a12195049e88e911b28963c0401982170a96137c3c3918b278243ec8c690270122166c3d08a2104c502ee78091170066446ca2582170f161d843a880bb004e061c04f800f024d02ee88e8f01222e512c019911b042e1e2c3a3875105961e1c8c585c10c1202ec269853113c9)))) (q (q (q (ReplayFast.packedGroup 6 0x1fac0b7415d80de27dc57a8ae52956063438e817f0fc61c34269812506b2500c0208a18822b01bc0ef897113ee07a457a833d06ae0d841a68ae514d22b6438e812509a652ac0b386a3022a293c1ac818d030a09c43b89403121648243338aed01860c82037cb0f06c60b1c5728b0f170229a44fb8af503be25c40378b0727fe47dc0ae8ad903ea500a037cb0f00de192c1fe406f858e2c3c4fb81df15ea2b945c08a690af606342438721024a057c4fb81df12e22bd41638ae5161e2e04534857b031a121c0ae8b0712160af42f289cf00de1324581415f8326057a163c72b161d0b160fb8a68857b05fc0ef89710bae1a9215aca63104620dc3b98821101a13441a2871d03d622243508a89233a48c4091829da2860cc211ac23525090a06297853506c61794460422d8cc218b200ec015003a08b4517427792822a5a134c37300e9097e59282b71321025e9a4809684bb25342088a5482371abc359811a84a34e5c4fa424b9fa2004400f4233a236007c80a8233204d091e46287e88377297c9f84143869e1d541649489045644d435a81ba8217499c19b810b0285090e2f286e2847b307c34d4235a5be48c2119c5a326ce091c41e40dd81ba2d2a011c02308bd083688e90fb1fa209447804171869a05c20f9c31113f5076e35a85b6836310dc0d841d5802a1c2a078c20503b500de3878036818f03c406340098b9a0022014c03b0051071e2f085ce8333030c5f44197813e25542e2418d831a2c241c68b0d031a2c240cb926f14d5065e0bf8a5f12e606345849279056a065c0c6cb0d03aa0634535819915b607cc58888bf11761cd42ee81c7144507560f98b1103322b6c0c68a6b117e22ec5738b0d14be25cc2ee81d5056a17a423380870c1107560c6850103e6274458881d514d506660c6850103e627445888a6b033208345738b0d14be25cc15a81d4841b0d2c1c48b0c833307cc588818d0a022744535924904f22b9c586834514be25cc9048aef081e066490a41f5937e0fbc337866b0ad907ce5868a5f12e61c9c0c68a6b0a0222f44fc81f515ce2bdc48191f715b6270c35686570c9e057442f83ef050211ca0aec72323c220b43e98125099e079c280929b03e603840ae41f586be0e220e3ca5f12e6103c8ac8aee831b071c586415d904a208c3b4877302ba06cc0c64197832e2c220eaca5f12e60d1444f419795ee29ac4fc8733117a065c0b2816702d22b6c58286b709b612ec939851310ae0f540e1846715ce0754588949710be0b244a141d58bb20d44037419795ee29ac4fc8197160a136c42b8ae7030a07520cbc19703ab177c588419794d627e40cb838d15cd071e9378903093e297c4fc8075058e24cc73d419981b224642f98355161a297c4b982b524f22c3452f8973056a2c445738a6b068a22fc45d8b0913a2104479d928310be2b6c164834d02dd065e0b4818515ed064e47b89f683130ba40208962830b4a141a2927f053d05c60b882c910d905b62a6854b2239056632488fa829f10445eb4133935a007a095c90105fd0466079813112f62b64534811589a625b2082c6670b1611d2072cbaf2765037e32a83f881b711b424e802a81a3119c49640b58c96233204cc71910b61b32038c2a509a2012e1218a628093152c2914039814626b200dc01b26920ba200dc03b2692258c05e80750092514c01d80490072139c1ee801b02da07d4654860301460392024c04b007601c40248197007600e4038804d022900e600d816d264900d60ac884e801b03fc3c782ed049645e40068220803f00e4838801f20da026401a934920e902661de8e62807300e49a18e6280730264010803520ea156402e8b8701a241ac01c8f2b013240f402e80b5006a41d432a84a10c421564a4d82650ad214fc7cb82390d0e1a2c2d385ad286a037a068c099207a00e47cb8f2b0472007c8368157086a0424452409980723cac9a18e63005a007c836903d006a41d47cb8245265e1e2c3b08d23076641ac829861f0ace2a84902892501a100d604c80352686097201ac0391e563e5c01a801f20da40f40ab854d0cf6174c835862f05ca0afc2208d35109e0c749ab87830f161e24007810502061e4c3b088350f7604a4290863d06361efc0f292850a4e184c17587cd0fa209043d981bf203a0bdc14e8276813300e4795801f20da40f40ab867b1f2e153401a84411a6a398c12283bd0a6e1e7c2b7831d20e21e2c3c48105020607bc5ca8761106a3b6c094852101b60c14942403999a64ddc12e80391f2e41c42a3801f20da4d7c83a8677013240c49a388550f1a1a0204cc01f20da4ddc838935f20ea19dc839825d00723e5c16b904d0d8606642bb4039803e41b404c906f087a00e204cc09920d64ddc12e8f9707d20f749a5852f23aa12841f580dfa0be41cc76d8c430106064a04cc01f20da10cc01cd35f20e9007e04c8039003e09bc132856900423e5c09581191e5640f405a91d708a2414c7318b950aa60fa41e78edb170e24e406f4119803e00e408c9075012f09bc010809682333e5c099814f01320462099c0991f2e007c0958039154a09a408ccb9503a902669bb801f025600e41348aa5029d025e3478551170d007e01c8e63025604cc08c801f20a601141c78185031241d49bb8b951e562a6404c8edb16de0f747cb90731056417c10183530f06) (ReplayFast.packedGroup 6 0x1c44db8411183a29041c68bc3062e01c44db81ef1846322c3e887c70f9a1da448d891f1482002406180c5182e50dc031817d01de263c14d8bab043e2de43808c11023e040c0188137036604ec04a83c30106010c05d80131c62221c73540958bbe309435080711482002400e88ed012a26dc48f8235245e12b455584bf082a07e449181a10f5215841bd88b3040e2da2062c0c3148201c44db8c23251e076407740c3948201c40c289b681834ad45cf40bf80e210444db40b3871a3072038d30900e2231c612407180e2119c52094370916269c60e4071817e01c460b80b717861a8438e8a4103d603641c380b3067a2aac428816909961f443e5888b281e1ddc3e388370246064414e9230817f01c460b8bc31482036447183171846064c3338aab056a307439794b511d226f2038ca41178607ac0608aab017e231c61280c311c60c5c0bd8c23173e16c40388c1c8097012c15240c381822aac5e188c7184a0d1405f8a4103d61c3c4b393610b62136c947920f0f9a1f443e48c2317d21bec3d980c503da340c09e8b7902f62e7c3518320817f119c05f84db083103060b984e30dad02fe60e848b148101de2eb89c480cb0afc9908b9e801326dc18982b9030a0c4c1bb80771556002403281310eb21f3c9b04077936e0184189823914fa01dc4c985971cfd019618989b7057207bc1bb81310e3a0d149b087d10f961f1c41b806517d24a3c60b823509961a8434f817080130c4c4db82b903de00243ac87cf250a0df43498385184a0cf419f8c230e2e2e7c32586ad048500264db818900c20c4c15c817f03de0ddc32980c101d200dc05f81b901862fa497286e90bfa0e642278c1101da0f44186872909ca0efc1ba800908ce1b9c19e816083130c4c15c8184826326dc5e18313057230942ef818481db2f0c15380e9251e0662060c0c101d902d60c480b5003a29041898130816b290405a8c23062e04c205ac5e5016904c609881f5173d06263958bc282632e04555813117022dec81b413194820ddc0988239067e05fc35d81890c96308c18b8fa90bca2b8c858415d936e030401b80c317d2482413892cb04364ad45cf81b5035e246c48f823b155605745e1838d0e7e1cac60e93f10bd230920aec1af036a26dc060803701862fa495a8b9f2596086c904827104762aac2fe815d05d60ddc19f88e30ca60bd442893f5184a308c0e383688477064c5c081f7184a2f0c38e834105ea0e02104c7cd0f661f441a289b703de0d9c1bb81ed04122de411381bf027e30444bf94510ce2226c0d88b9e844f0304061803711da2fa2104c7cd0f66510c98241ed82ce05a45cf8c17069a05ec3d783c916f105de39f8bc303da0ddc44d89b703de194c0bb8c250e3a0e143e6876914822cec0c288f3182107b64db803701820ddc44d81ef0ca6064c0e48aab02ee30941a2928511c61f2433380ab173e1a8c0b3832082ef05dc54041e9882230720e4c383184506c60f786a306760c843e441a78ca60c4c18b801d184650a495c8a7104fa18d20c9c1f71786194c1b088e314820c4c18b801d1846199c0af839e830b1f8460e4171846a12a425189e682d737cc7038e0f036237d20afc3ed0aae0fa49a581a682bb089c9654145840608247d24125899a27ca08ac5530289042e35486a70c6a22da03fc7d500fd02e605c85dd0e7e01d42cb80d18762007205cc5d10bc6034432980b881a30d5c068934308fe03442f185e516ce013496c889281a303442ee9421031d0346a10949b0ba202e606880b101710346398823c81731cc40e440b18042179432980b10b0a268a058c0810c8a0aa2056c66927e502a61f08402813328fc04c8303092e126c0e185188133199c24d406fa23a3c047e885c921f5007608a806f13ee2bd40928a690216007456880a9031a18cc243865b015a02c41888b07160608ec3508098815327dc00e8ad1027a042c0928a6900de077c4b881e915ea2f64572940310a21f4441481ed160e034403789f703be1c740c99258803b042c0378af502be2c1c9ff84cd02ba2b94420857b15ea01bc0af8b07099a4ffc085812514d227dc0ef8bd90cce2b94975890b02e2007456c84170b722e2c05c80a91431057e085812514d2045403781df12e227dc0f491a715ca1c740af8ad90d4608ec149857b0cce0a8431786450c9a1b3443488710f7a1f4c5aa890b004a4874190816b03090a8639781df0d2a4d0c0c984e71d110a4e03786a3022a469c572871d03be25c44fb81e915ea21443e588370d9a0a4c317818d0cce1cbc34a9343032639ca11dc06f15ea131c0c2cb011605042e0928a69022a01bc0ef815d15ca0d0456c810b02e20b24563890b146609c458e81df12e2030408a806f13ee2bd458381ed10421e6c1508754821706149ff810a830b01bc0ae8ae506822b640afc125163a29a2085c9f715a204f40ae940300de2b941a08ad90e3a0494534811503be25c45d58bdb0eca242c15b87b1100a05bc93d82790672042c57581d315e21c0c2328afc82bb049416240b180de077c4b889f703d22bd4500831127de047c0588b06824b01bc4fb8af5024a0d141a18ae515b20cbc56891ef0e7e0632092caf513ee077c4b88125071a141c5834125822a27dc57a8125047605fc03781df15ca057456c815f030a05a4581817b280640da0afc90b0082)) (q (ReplayFast.packedGroup 6 0x14ac5b5809101da01349d988a901de03f40868437009e08da07ecfcb2226431488a8efb141a0e2a077cfc7220a430477b910722061b0412b40ed8c1203a6137801c81af15a42048590818703143ce402380464d7c233804124021a62011c0c526be119c105804105ce11ac06b80c30226008c22a89b50df60f7428940d788ce04d406182e6818b154c1f340c3833a4ed2055c5530595027634c826f0319003602087fb18f9000605993770002119c9af80078d321e74133818c800300049bb935f19a6447412582850465000616b80410002066c63e9377028a0fb41f583e1000e00348639011214a441487b82ed086e1eb2006c09d001a3fcc84f90a70346426a04ecff5218243240d190bc801b151433c800d2016129c804400d8cf2151400680ab109a1b041279106800f051480790c52226428c0939103222a43d42af861707261bd42d08c8c800302cc9bb80011f5a3f347c18fa50cf21514006855f107215fa000d377013a00040198eed1d9e3ba477e82ed000e1e44110409d8a9a05149bb809d214a3fcc8498ee90abe19e49a58cd30a5e429c12b86c121460f7484d8ba1037a136c8ea80c2813b153410a878326ee031430b937719a602747fa90c72192157c10c90bd07ba2a3c862409d99a6153410a878301fe1e3c06b901105da1bd404e910501fa43aa06bc54d042a1e0c33c800d1d9e012480940c5a21a4034006802a8187153450382148183038400f40bf81ea24a205ac6870c8a03dc36d82ac816708e403a82448157185c0068c5a812b0104454409384ca022e22693da8097079c025408184be2e4a023c55723d20fa41ef83ed0116334c75b80470126153410a878b012a3adc2a682150f161d441a3875d11a2061c04040959d2e387c2218a3881270fa41ef8eb3004e21f474c40819c421fe470b404787da334c75b808b07d20f7c2ab8e3b1c2239247218083030e024c2218e3f012a3914900801526a638e4023856901021a4434485a710fd011e71d83911c5e08140238c5f020e38cc32a9223030102562ba82c31952114400c82508117155c9a58ca907da383c6fa854d1bfa3adc10a8789106a1e0c8a783e91c1605ac6f9844307be380c70280150032022c70693531c020fd44c58df7012a19cc04085690132090204ac54d0f3218f46fd85270caa12841e2408b8a9a08543c48835045e184421683ad08a2380203fc01f01ea282203bc3b9076642ca018c0a71cf22e5407c803100ee02946fe935f00fa39f40c380030e961fc4329802b0a060eac2098e7507e6159c08a868b079a0b4c04589ac80ef15441f880b10bba01fc2cb89ad0d1e0f32032c4fb027100c61f48e81014a37f42a983dd269639dc03e80310662152c71a40618cce470a01bc6530bb50026520807700e2010c00e8009178626dc03080b3015630940328c23006e2aac60e80950c5e07ca03bc04300e201dc00e40b3815630940328c230086007401b8aab00e226dc5bc8a4100122f0c1978b9f0686059c35180b51822460c15f83270f8220a40e080b2816b1c642be8eb481570194021801d00e229040048bc306b602ac5bc80c300e2010c00e80091786308c24691a7183902ae1ad80b480cb01940388043003a0024520407780120e345e1404380862f0c03b872b184901de03b8c2300862f0c06180371556246c48f8a41071a30748f18a2316f20cbc5cf40778086019639f8bc28087010c0e48377006e2aac03889b70ca6290447182270cce069c0558a6f02ee2e7c2c2833f02ce06c4612872506c6192c140810b08b1010e0218c230ca6019439283630c96042c1214065806e29040328c11155601c44db8c2516c24d82021ca4100ca30441b38037155601c439080430f9a1f443d9885d0cb202fc2ba82091849019603889b7006e2aac520807718461c8402187cd0f921da442e87bd01821aec10480c500ca047c14d40c58aea308c3178b5f0aa24c346af8b7880cb00dc55582e905ca0d3403240c180ee308c02187cd0f661f441b38c25017f290403889b7006e2aac0f181ed06c602d45bc813d02ba06fa03bc077184a17941b44077948201c44db80630d7601dc60e84930e5e00dc55593610f9620dc38e866506ee194c12688f302c618bc31a8509182e046c21485f50bee2fa40ec8a6f115901de6128037155602fc0c540438e420ddc03889b7006e2aac0f1869326c20e0444d8077184900de5208b81184a07dc5e1871d00e226dc0218063001200740608c1d097a122c4088825006e1da40d28b7912fe064c24b802a818301c40fb8bc3001200744db80631702309438e8653018a035c6088479027e03040a18b9f0682064c92c40c1827e11e403881f7178626dc0318b81184a1c740f78b7911c624bc5ed92590736226c1a080c117d1035e12480c580e207dc5e18009003a2e046128043136e308ca1b80ef062e226c1b0802b093625fc5bc86f111960d0415f816f173d010e03889b703d201c406189b714fa03145378042818b2e046128071136e07649478c170d42030c5e18a4114fa308c18b8565093650dc8e686fd00c6002400e81f903de035c972830d08ae15840ee8b9f02ca0d049fa826b0f9204f43de8b79065209c497440c380e226dc1c681e8812b2904611891b123e30749f885e903822e7c412832f06921da45bc87b7062209cc21040439846) (ReplayFast.packedGroup 6 0x3af4780804f0166213c3c187f70a9a1e2441a81cf1dee453c07f846700da3bfc0388ee9020e4e4c30b93cb278e075c9a3935703c21cf413a86bf04b21dd2038c0b3000e3af442787830fee15343c48835039e3bdc0278efd1dfe07447789201002a4d4c00c80170aa6453c32a8071094218ac1e18d0507e23b4c26d84af06560b5428585c5135501b602583df0caa3bd42508d0505d20a1c769404f8166001c75e884f0f061fdc2a68789106a073c77b857500da020c2288a8b00e6013c77f4083909e1e2441a854d23ae3ba4675934680e702cc0038ebd109e1e1c8c593c100e33bd41ee8efb07b6149c191406d800e3af42218efb07d23bfc059884f07ba3bd43c3918b278101ae02b80b316e2085c3c3918b0a8e15d402e8a8b24e200643708ef708723bec1ee83e91dea463c77f40538166042408380531dee3ba416c934900d63be40538451151501ae7028ef102aa3bb400f8379036e0d743c484831559015e02b93491c09017e0ab8eec80af02cc452805702aa3be202bc0a71dfa2e3c7764053820204249cb8ef6809f01d411c805d009d01362f28035809a0f7c329855707d2334c1cb91e90096005402989ad0dd2174402f8035254626b42fc8b65089209941668236806b17444d6865322a2100c0e681d300ae266ca368b51025a189431482af08c2127c2e2803480bf188408b884b00af2b540e2405387d2155c669804b23d2194c2e8805324c21b441e68097171a0072029c04d07d2215c2ab83df19a60e5c8f4804b01e6174400c865305d20d34029899b01d62e3402b83a723ae357c00e40578aae334c1748287067a012c8f4839707d201341f685b90caa015c01488d100be087414480fb01320a8c2b483bb13b1017e555898d13760ac44cc4057860e002436580e70329014e669855707be0fb402683e9072e47a40258857002a14d431286290c560b341d38053079a037c3978695075210a40398b65008e015c46188f903b2038c13f4057814a0c1c46f4053831e11ec00e404d87d2334c4ba403584de00d2025c2e50bba0b7c36e82870aae47a402583e907da01341b08057014e165c27d83cd0272014a02bc55723d20134068405388921d9c5ac404d816209ba025c3ed0aae0dc201ac30f04c21122011c54d0069006e52f801b247a032c00880b701f246948e8838701460cf42fe92090dd2008c13883c3074a012c54b8b9317ae2f4426284aa8097006c00880b701f2032c8e880a3165e01340118387067a01748d281fb247a297c02b804b00a62d745d48a1b08ce04f4391855480af297c4f28abd150a052ca1c404b8036004405b80f90196474405185fd074a2cbc965804d25ca094c1f98239234a07ec91e829714be036415d87a30fea104c0298467041e127c0ac8071030647dc0258a5c80a7297c4e481bb00732854015401b816e0e1c0298011016e2cbc07c806b03f6297c00d80390e5e4d240bc401b8036014c05b9453165e03e40fd805700be03341e983d104ce294428e8c5880bf218c3e24057901e321200dc0b7165e03e4035806d115607ec0648b670036278491282990449014e02983df00a602dc3314053816e2cbc02f801101f201b452f80cd00720dac00d83970a5a031a00dca5f002202dc07c803903fa017400d83e90a2a013e9a48046803708e40ef4011816e03e401d8ca9268602cc00380d900223bfc7e791191ece2a442a38187035a006c88a4011a68602cc06c801107ba013c77e8fcd014243da027c01107ba001c5b780d90a86013c76583311f85013e00883dd000e2dbc05982170f0e462c02793c11de9013e059800716de085c3c3918b0f420364526807b003e0aec9b382970b363522008d3430166001c06c83f1009e004477d8fcb1106310c52690250f061e1c007807b0b6a03fc3d0918b003e0aec9b382970a4e294469b8a372145004600380111d96036478988770ea6211c29d93491fa1004600380b326862dbc00f8a8f26920042027c0d91dfa3f3488988311ec901362fe828a807b297c5eb8a5f187e0c5c52a40238bfa492a00dc3dd21f1001e000804101664d7c0039377269632a429585410a5e006c011803d07d60f74026803d0d863f4478090fb041a15dc0198ba106a605fc1a187830f0e170c28784db01b2453c81391d500a6346488483f305821d34047805715c1008e0598001008232a401183eb0529013677f8fcf223243e404184f901b2014c1ca8ea2804701046548295009a01046549115229a4d7c88e801b269615041098789106a0f5c0119106809b4d7c9a5854115c63f441f08fc31f96454c421883500463f1c21b89468047044c5bf401b808232a47da801b15c6438a00dcfb526be010400d8e8526ee438468b8787231632a487190e52696150436090df07ba463c86e4007a6be008c9bb8006807b21bc1784023a6be010465482e10046013404488a880474d7c9bb803d013900060598023000100f633980c28047008c9af803d222201046549377221e44343ce8fc905ae428430b804f1df2310c9ae801e809f3f2488783eb22161b0443d403d808232a40069377008232a4304804f033600f4074404f808232a4048804f052102469bb80411952182407483dd05ae06749a5852b04160104029804d0fc6043411b86e90196394c8e8889d093d013e9bb935f008232a4125801f2696))) (q (q (ReplayFast.packedGroup 6 0x1fc1ef86e880d74d0c02b405b8a9e177400284fb00ea007c09c809080af00cc01c8005003e177458d80908073034413740338bba4fc405c80330bba00e2019c5e304c600cc478805700ea304a02bc03311e2098c1338229013a304a019c2630066099ca14822b15f2116c2e882fc8067177403a8003000e007c05c80be804b01240034021952609ba00ec0bd0611004e001801e800b037c002873f00ad001606f800516360072002c0df000a004c020811105ae0084067893f051d0086002801305ae0b6c06f827b04f202540ea82f31565004e5ca80df0e7e004c174836301420cf4558876b000a0afc057806b004a15a449d829104e2016c01082b917261a8c19287c10eee2a5c0b3829f0011008601980210d460c941898d0a80b7037c00e402580ea037c09c801c80271dac002873f01be154405386450c960b640128295051a13ec03a819f12b2091c035400581be016c17282df0aa2191400989971362034c142828700ea001400e405b814a2e5402d40a58c962cda02dc76b0e7e037c06a811f0a9e180427d80a500ea0aac09c805b04e202da06ac075052209c45c5876b023e1cfc06f80d5027202da06ac29104f62e2c02080d50e1a35da06fc5dd0ab901c62f6807081b3053c01040d787ba284a002c239014e04e414880f701ad000e002800281a300140724035800a00d2066c00504b90206002808080ff001403f40bf800a02fa065c65302150326329811a818f194c0cb40c3800a04ca060c653020902de0028118816b194c19a409f8ca6027a059c005028102be00280f2814b00141b740a3800a09da050c00512f5027600293b2813700144594099800a07c204bc00513a9024600284488113194c5144087800a0a0a042c005060d020e329889480f7001418c4073800a201a038c65311e901be329889880db00143f6406b800a24a2030c6530c69017e329889080b7194c6ac4057800a242a029c0051135013e0028a08809b00144e64049800a26b2022c65308e900f60028200806f00144a64033800a2642010c005133d006e00289c68027004c2b480b4802701840a440118cba0072002c005296900361ee8e76800b01d411c80b72692006c9a180d9001a289400290471daa3e3c8248033035a2a3c81d83dd20850016002800d80ea02bc6544005a6862d9c03a8239016e4d24008801b01b228940068f9f1d8e3e8c7d08679002620f4422883f229e1fdc3a8883b000a15fc56183b70a4a394c95b8f9b07e6111c2288d191f323e5420e843707ba3e72009c53b27823e741ee8f94801b4d2400d9343144a2d9c05b8387067a01d411c930900220364009800d1dce42443ed8c43075a1e1c82e804909be462c72986730cfa167c2e08ac1021e00f2006c0132692006c9a18a2500ea08e405b80d90cf2084c3c487870f0a20d48c5883b26b23b943ed81ad20d20f748448187049e3cd4006907a80274d2400d9343144a01d411c80b701b242348478ee30fb6480c0d687890f0e419c41a918b07ba421c56786c110e600342938dd320f1000e2ee804c8003000432e85dd00b6194c01b8003014e11a458f828f0b0211bc2d78a9e8007001c17480018cba17740228027001e09a400980031f9e3f2c71e8fd10a7621143a880010e0e007a001c65d004e004c134800f0bba05b405993c50f161d440108001030e000c510844311190086013800f0166177432e801302da4f143c3918b008a44548c790f5004e00842ee8662804f2e5432e40018cba17749a18001047e02cc0228f631e263d9c5478026808b0fac02780450cba17740078013006605b40598001042a3d9c3c3918b231e0f747ad404f808a0004789404584d20fac32e85dd001e004c0228ea31f9e4474415878b07ba1d4487c83950eb9011632e80130042003c2ee80b307ba01bc02284df1886166c2d0878b1d261d4400f84ef00f63522022c549225e003c71e8fc301820cc2010c5dd1aae19742ee869d06da021a009d343003e096c01080a7010e297c9bb80f5127a278c4f4400f80263be40038ebd00be004c77c80451e02003c33d8eec801f013c77f80071d7a011478080b31d96213c3c5876100263be42208deb020e3ba40078789106a1e0c8a783011dee14843608efb07ba3bd404d8654809f001c75e80131df2011478080b31d96213c3c58761088237ac00781290f1220d43c1914f0a9a2dc42dc8eed0cf60c74290863d03ca1c741a2852707be06ac1e58ef4808b001c75e80131df202cc76580451dda007c0ab81b700a6015c3c484350f764d0c77b8e050c3e0ecc77981150ace19cc3458117063614a429985af05d606a2022cefd00263be49a483bd1c09004e0038013014e4d245458ebd002649c400c86e11dee04240538efd1d964d240358e0480273b2c78080b30a9a004c77b804f26ee3af40ba884e80273c040098044809f3c04022c04f1df9004e780854d040602cc9bb8ebd16de213c3c1914f00da3bfc00980ab0ab601c42218efb07ba06f477a4013a6ee3c040598ebd109e1e0c90080190f1220d4009862b268638143dd86731dda054c18d82eb01d5004e9a18e05240200549a98ef3008a0e3c07f80170ca64ddc5b78ebd0a9a080c774804b020e185c9e593c71dfe004c39e831f05d63bec1ee8ef50b4202140788ed31d9e03146bb877d0d22188c0ad4071800e) (ReplayFast.packedGroup 6 0x18841ff8655019211ba006c55300a608e4062856926ee003405382e505d2003c001c00b0522001c2ef801307d2000c01e83df008e174453e80e128da2d240378084801f029c2b4832b011a005402685c4801b154c029800d016203142b4863b172a0a42006c0c5080e4ddc17293430aa6014c006886505c60bec010806b264600cc02180a9277a0074528400d818a101c9bb82e50ad200340288018801b4d0c9bb8553001a0ba417280530472007c11f80f5006e181c5ca834d2732084400793810f1603843b08e211a463a6a00cc0c50086000c900872f172a0064177400d805601dc006400980c601ca002c0050011005606585b300be1ae2005cb950069002601a801f0012154c005805d16320f340e1920109b6005400c801b26a22e6c49b401b849a2484489400b8012007c9bb803e801300240539377003e000c2a98041004601742498b952402005400c935116ea006c014842b0015006e00480410aa601742499201002a4d449bb801f075e00b4794400b9c2e39a4718801b1bf1002600f93770016013c03c806100ce029c23380ad08a22e54004802f0d95002e03480a71cde4ddc70b8467003e000c03080790962008c11c8b951c6237e4017801b001501a600f800300c2010c972801d277a2e546a44061803e029c9bb855300ba124c900801500324d4402782510051013e1d78f2902a640e2016c01f075e029c9bb855300820174016849316ea02b403c402d8006008c2a4802d0aa6017433984930ba6480400a801926a2094482a40418082007a01fc641008100be00f804f000e008c1ee8553007e0e5c00b802e807f3e6c5cc8ede805f001c148803f0dd20a541968553269601841cb86910b8a005413284fd14a65312005cf9d0046152c734802f042a1e0c8a783f3208609bc00583e120ca262c80f828500d9002e7ce854b1cd200bc10a878b0ea21d1c770801f11a242540059377159201a2036c26f172a0a52000c001010101ae000807e80130004004406580022902030c001017501760008b8680b7000405140578002025a029c00109f5013e0008090809b00044eb404b8002013a024c0010099010e0008048806f000401b403581a200d2020c001019900fe00080c2807700042a78007162e02b4090845107f1008e011803b1cd9008e0119377007d008e01d8e6d0046420c1dc801e804700ec7368023007f42341dd801e8047000401d8e6d208e3e8412a8f35014e154c8488b870ce6008c83d8397002a4d4c4af403ba686423400f809b1529009e02f84b907ba020a000c0df007e009c1b98269008204e401d8a3f08e2278c24e800101b64e7c03d403b8cba09a4020813901be00fc01383730bba09b44f18365069a2e2c01d84c1010e25e418586bd13be104418a40418cba037c062403b81be045401f802706e6177401d8139120600ac053937700023adc03683af008242e47d590bb151e42da01fc733078e00fa020c11501ad00fe01f865d0e661eac2f780aa807f00fc39980270bba1974053937705ca14a48b19201002e294201fc37300ea00fc399804b002a010c000804b002a01041d78373000a00fc8e2905680974804938812e8087145c33f8c1280830dcc03a803f000a399a01fc467007e0dcc021873300821e92021c18d091e120c4f8403f88ce0dcc03a80010e660edc1dc83ab007e010428b8dc71d1e14f4038404186e60014000846700ea01040ff8b9a80831ccc30781c309622a7201fc73308ce183c0e1846b007e2454055403f9fc2136c1b980750e662e9c6e384e10462255a01ec03307da003a01dc0310019006e360801a80634d0c068400d9cf200d471a8031007637f49bb8003001a3a0c5538e7d1d0201f400dc443003500ee5ca803584de00461d88010801b0fac71a8dfd00063a0463a800c805300ec014401d8a5a0072019c5dd006900a601f87b8804b00fc01440218b0a030200ec5390169006e2a5920302a248aa003c01b093e001a00dc5dd003600142f18075003e02442ee80650761006e009873f000e125c00d8021000e1a2434885a700c217742138033003a4b94024802500822dfc1848134804b1a2434885a700c202c4172862b004a0fa456f401d8066001c01086890d22169c03085e50bba02c4233804d012e17742dc88d901020a9400e80a28067001c01086890d22169c03080b10a9e0a1c0198d5f11b22a4c240826480671a44058854f06fe031a00dc021000e1a2434885a700c21794233801b0e7e00cc0568451275a00f42fe808b1ca6099201ec5dd0b72013404b856b0146269415280808067008400d873f0e0a001c0a686890d22169c03080b1015a1144116803326da00f4045891c807b17742ff840102be00f404781dc806702642f2800708ce17742dc833d050e2bc402680970166049416892fa80371cfc01080070d121a442d380610bd604ac0588033003600841cc80930bca001c01085dd0aea119c02683f70086141441287d70782017413240438bba013404b84cd00a5006e01085850a9e001c2e2805f013e179423385dd0b72012402192cb009a025c040841101b2006c26184168087001c34486910b4e01842f5812b016200ce1598287018d00962ee8042800f015c2ee800300d600cc02d85850162153c2e88007004a03d41f4804b28da037452040078172000c03585dd000e)) (q (ReplayFast.packedGroup 3 0xe4000c0010aa64d0c02e8265000900062a9800d018a00041cb8017268600ec9bb80a705ca002c02982390ad2000c51e80150efa1712000c00d256e03142a985690002244c0e58027001e4ddc174800d256e00048b78553018a244c1b08059028e15a42038b5700aa093433a87310cca01140c184ed004a087400480648003003c9bb82e5023a18ac07585530ad24ddc00782e528da19542a980530446003495b80c5001e093400386750e6219942b48407008a4ddc174833d05ca0afc9a18e5307b2076c0448001007e01aa000c0b300ae012c02d804900022ae4a41400f801a4adc729855300a603141f2812b22de) (ReplayFast.packedGroup 0 0x6000401880108007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28588 : (runProg 6 (evenMask 217) (s28588,get4 s28588 0) p28588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h56 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,Z7349,(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R Z4955 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2022,(R Z5832 u56 56),Z2022,Z2022⟩,⟨Z2886,Z6722,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z200 1),(R Z4038 u56 56),(R Z7558 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),Z5115,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2255,Z6020,Z2255,Z2255⟩,⟨Z3094,(R Z6827 u92 92),Z3094,Z3094⟩⟩,⟨⟨Z406,(R Z4542 u56 56),(R Z7818 u104 104),Z406⟩,⟨(R Z1390 u92 92),Z5303,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z6234,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7021 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R Z4831 u106 106),Z676,Z676⟩,⟨Z1629,Z5643,Z1629,Z1629⟩,⟨Z2678,Z6599,Z2678,Z2678⟩,⟨Z3467,(R Z7177 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7429 u92 92),(R u65 Z26 65)⟩,⟨Z941,(R Z5006 u76 76),Z941,Z941⟩,⟨Z2109,(R Z5849 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R Z6741 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4138,(R Z7613 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1150,Z5168,Z1150,Z1150⟩,⟨Z2295,Z6087,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6866 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z466,Z4678,Z7836,Z466⟩,⟨Z1452,(R Z5447 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6336,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7079,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,Z4857,Z719,Z719⟩,⟨Z1809,Z5693,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6636 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,(R (R Z7213 u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3813,(R (R Z7507 u88 88) u92 92),(R u98 (R u65 Z70 65) 98)⟩,⟨Z974,(R (R (R Z5039 u56 56) u76 76) u106 106),Z974,Z974⟩,⟨Z2152,(R Z5870 u56 56),Z2152,Z2152⟩,⟨(R Z2991 u26 26),(R Z6759 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4250,(R (R Z7667 u92 92) u104 104),(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),(R Z5190 u56 56),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2349,(R Z6143 u104 104),Z2349,Z2349⟩,⟨Z3194,Z6896,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z530 15),(R Z4738 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1504,(R Z5490 u106 106),Z1504,Z1504⟩,⟨Z2541,(R Z6387 u88 88),Z2541,Z2541⟩,⟨Z3324,(R (R Z7111 u92 92) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z4891 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1843 36),(R Z5734 u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6659,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3595,(R Z7264 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7540 u88 88),Z158⟩,⟨Z990,Z5061,Z990,Z990⟩,⟨Z2238,Z5979,Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R Z6798 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z365,Z4425,(R Z7715 u104 104),Z365⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5263,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u102 Z2382 102),(R (R Z6186 u82 82) u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,(R Z6955 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z590,(R Z4765 u56 56),Z590,Z590⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5600,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2610 49),(R Z6506 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z7153 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),(R Z4916 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z5752,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u86 Z2797 86),Z6695,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3666,(R Z7289 u82 82),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7370 u104 104),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4963 u56 56) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5836 u56 56),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6726,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4063 u76 76),(R Z7562 u88 88),(R u65 Z226 65)⟩,⟨(R u86 Z1112 86),Z5127,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u36 Z2259 36),Z6038,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3105,Z6835,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z415 1),Z4550,(R Z7822 u104 104),(R u1 Z415 1)⟩,⟨Z1400,Z5308,Z1400,Z1400⟩,⟨Z2477,Z6250,Z2477,Z2477⟩,⟨(R u127 Z3256 127),Z7028,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,Z4837,Z690,Z690⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5650 u56 56),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2686,Z6610,Z2686,Z2686⟩,⟨Z3493,(R (R Z7188 u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7483,Z35⟩,⟨Z951,(R Z5010 u76 76),Z951,Z951⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5854 u56 56),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2956 113),Z6745,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4170,(R Z7617 u104 104),(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),(R Z5174 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z6092,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6873,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4697 u56 56),Z7845,(R Z482 u26 26)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R (R Z6354 u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R Z7086 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z723,Z4878,Z723,Z723⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5702 u56 56),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),(R Z6642 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R (R Z7227 u82 82) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R (R Z7511 u88 88) u92 92),(R u65 Z115 65)⟩,⟨Z978,(R (R Z5044 u56 56) u76 76),Z978,Z978⟩,⟨Z2205,Z5931,Z2205,Z2205⟩,⟨Z3002,(R Z6763 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),Z4326,(R (R Z7671 u92 92) u104 104),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5220,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2355,Z6150,Z2355,Z2355⟩,⟨Z3198,(R Z6908 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4744 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1527 90),(R Z5496 u56 56),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2546 49),Z6414,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z7116 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z4896,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z5740 u56 56),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z6667,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3614,(R (R Z7273 u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z3873,(R Z7544 u88 88),Z162⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5070 u56 56),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2243,Z5998,Z2243,Z2243⟩,⟨(R u127 Z3056 127),(R Z6802 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z374,(R Z4458 u56 56),(R Z7777 u104 104),Z374⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5267,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2390,(R Z6203 u82 82),Z2390,Z2390⟩,⟨Z3229,(R Z6964 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),Z4773,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5604,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6571,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R Z7157 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),(R Z4922 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u98 Z1967 98) 102),(R (R Z5820 u56 56) u106 106),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u63 Z2824 63),Z6703,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3683,(R (R Z7308 u88 88) u92 92),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R Z7380 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4983 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z2048 36),(R (R Z5840 u56 56) u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,(R Z6731 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R Z4090 u76 76),(R Z7566 u88 88),(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5141 u106 106),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2265,Z6067,Z2265,Z2265⟩,⟨Z3114,Z6854,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z440 65),(R Z4638 u56 56),(R Z7826 u104 104),(R u65 Z440 65)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨Z2496,Z6278,Z2496,Z2496⟩,⟨(R u127 Z3260 127),(R Z7042 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4846 u56 56),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5659,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2695,Z6619,Z2695,Z2695⟩,⟨Z3500,(R (R Z7204 u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R (R Z7494 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z965,(R Z5031 u76 76),Z965,Z965⟩,⟨Z2137,Z5858,Z2137,Z2137⟩,⟨Z2971,(R (R Z6750 u82 82) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u102 Z286 102),Z4206,(R Z7641 u92 92),(R u102 Z286 102)⟩,⟨Z1181,Z5178,Z1181,Z1181⟩,⟨Z2338,(R Z6103 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6878,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4706,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1491,Z5463,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6370 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R Z7091 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4882,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1826 36),(R Z5725 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),(R Z6647 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R Z7234 u82 82) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R Z7531 u88 88),(R u65 Z126 65)⟩,⟨Z982,(R Z5049 u76 76),Z982,Z982⟩,⟨Z2217,Z5959,Z2217,Z2217⟩,⟨(R Z3012 u106 106),(R Z6772 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4350,(R Z7678 u92 92),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),(R Z5244 u56 56),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,Z6159,Z2364,Z2364⟩,⟨Z3203,(R Z6932 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z569,(R Z4750 u76 76),Z569,Z569⟩,⟨(R u90 Z1533 90),Z5504,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2569 113),Z6439,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7121 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),Z4900,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R Z5744 u56 56),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6679,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3618,(R (R Z7277 u82 82) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3879,(R (R Z7549 u88 88) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,Z5090,Z1023,Z1023⟩,⟨(R u36 Z2247 36),(R Z6004 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3063 127),Z6817,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z380,Z4494,Z7788,Z380⟩,⟨Z1357,(R Z5292 u106 106),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6214 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6985 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4781 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5626,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6583,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z7163,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4930 u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5824,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6711,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,(R Z7317 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,Z7393,(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4991 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2104,(R Z5845 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z6736 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4110 u56 56) u76 76),Z7604,(R Z269 u38 38)⟩,⟨Z1130,Z5146,Z1130,Z1130⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6075 u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3121 u92 92),Z6862,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4658 u106 106),(R Z7830 u104 104),(R u65 Z449 65)⟩,⟨Z1414,(R Z5440 u56 56),Z1414,Z1414⟩,⟨(R Z2504 u104 104),Z6314,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7052 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4852 u106 106),Z710,Z710⟩,⟨Z1765,(R Z5680 u106 106),Z1765,Z1765⟩,⟨(R Z2699 u100 100),(R Z6630 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3524,(R (R Z7209 u82 82) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R Z7503 u88 88) u92 92),(R u65 Z63 65)⟩,⟨Z970,(R Z5035 u76 76),Z970,Z970⟩,⟨Z2143,Z5865,Z2143,Z2143⟩,⟨(R Z2987 u26 26),(R Z6755 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4242 u56 56),(R Z7658 u92 92),(R u86 Z290 86)⟩,⟨Z1199,Z5185,Z1199,Z1199⟩,⟨Z2344,Z6135,Z2344,Z2344⟩,⟨Z3175,(R Z6889 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),(R Z4726 u56 56),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1497,Z5486,Z1497,Z1497⟩,⟨(R u113 Z2534 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7106,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z4887 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1836 36),(R Z5729 u56 56),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2753,(R Z6652 u104 104),Z2753,Z2753⟩,⟨Z3582,(R Z7245 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7535 u88 88),(R u65 Z130 65)⟩,⟨Z986,(R Z5053 u76 76),Z986,Z986⟩,⟨Z2229,Z5966,Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6793 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,Z4362,(R Z7682 u92 92),Z353⟩,⟨(R u90 Z1321 90),(R Z5255 u56 56),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2372 u38 38),Z6167,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3216,(R Z6951 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z585,Z4760,Z585,Z585⟩,⟨(R u90 Z1538 90),Z5508,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6476 u92 92),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3395,Z7144,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),(R Z4906 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z5748,Z1911,Z1911⟩,⟨(R u102 Z2793 102),Z6686,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3656,(R Z7284 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z3974 u76 76),(R Z7554 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),Z5098,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2251 36),Z6012,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3086,(R (R Z6822 u92 92) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4522,(R Z7801 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1381,(R Z5297 u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7017 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4809,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1617,(R (R Z5635 u56 56) u106 106),Z1617,Z1617⟩,⟨(R u36 Z2657 36),Z6591,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3458,Z7171,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z788 79),(R Z4935 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,Z5828,Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R Z6717 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,(R Z7340 u92 92),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z7350,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z5833,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2896,Z6723,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z201 1),Z4042,(R Z7559 u88 88),(R u1 Z201 1)⟩,⟨Z1075,Z5116,Z1075,Z1075⟩,⟨(R u36 Z2256 36),Z6023,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3096,(R Z6828 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z408 1),Z4545,(R Z7819 u104 104),(R u1 Z408 1)⟩,⟨(R Z1392 u92 92),(R Z5304 u56 56),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2465,(R Z6238 u88 88),Z2465,Z2465⟩,⟨(R u127 Z3253 127),Z7023,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,Z4834,Z682,Z682⟩,⟨Z1630,Z5645,Z1630,Z1630⟩,⟨Z2680,(R Z6602 u104 104),Z2680,Z2680⟩,⟨Z3488,(R (R Z7181 u82 82) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7440,(R u65 Z28 65)⟩,⟨Z948,(R Z5007 u76 76),Z948,Z948⟩,⟨Z2121,(R (R Z5850 u56 56) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6742,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,Z4142,(R Z7614 u104 104),Z275⟩,⟨Z1154,(R Z5169 u56 56),Z1154,Z1154⟩,⟨Z2300,Z6088,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6867 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z470,(R Z4682 u56 56),Z7839,Z470⟩,⟨Z1464,Z5450,Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7081,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z720,Z4858,Z720,Z720⟩,⟨(R (R Z1812 u97 97) u100 100),Z5694,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),(R Z6638 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3550,(R (R Z7214 u82 82) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R (R Z7508 u88 88) u92 92),(R u1 Z91 1)⟩,⟨Z975,(R (R Z5040 u76 76) u106 106),Z975,Z975⟩,⟨Z2155,(R Z5872 u56 56),Z2155,Z2155⟩,⟨Z2992,(R Z6760 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4318,(R (R Z7668 u92 92) u104 104),(R u15 Z309 15)⟩,⟨(R Z1257 u26 26),(R Z5191 u56 56),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2351,(R Z6144 u104 104),Z2351,Z2351⟩,⟨Z3195,Z6897,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R Z4739 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R (R Z5491 u56 56) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6390 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z7113 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4892,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z5735 u56 56) u106 106),Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),Z6663,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3596,(R (R Z7265 u82 82) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3864,(R Z7541 u88 88),(R u36 Z159 36)⟩,⟨Z1006,Z5062,Z1006,Z1006⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z366,Z4426,(R Z7716 u104 104),Z366⟩,⟨(R (R u90 Z1337 90) u92 92),Z5264,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u102 Z2383 102),(R Z6191 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3225,(R Z6956 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z591,Z4766,Z591,Z591⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5601 u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2621 113),Z6514,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,(R Z7154 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R Z4917 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1958 102),(R Z5817 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6696,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3668,(R Z7293 u88 88),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z7377 u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4964 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2035 36),Z5837,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6727,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4077 u76 76),(R Z7563 u88 88),(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),Z5134,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2260 36),Z6042,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3108,Z6836,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),Z4626,(R Z7823 u104 104),(R u1 Z426 1)⟩,⟨Z1401,Z5309,Z1401,Z1401⟩,⟨Z2478,Z6262,Z2478,Z2478⟩,⟨(R u127 Z3257 127),Z7029,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4838,Z691,Z691⟩,⟨(R Z1656 u88 88),(R Z5651 u56 56),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,Z6611,Z2688,Z2688⟩,⟨Z3495,(R Z7191 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7487,(R u1 Z36 1)⟩,⟨Z952,(R Z5011 u76 76),Z952,Z952⟩,⟨(R (R Z2131 u97 97) u106 106),Z5855,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u113 Z2958 113),Z6746,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4186,Z7631,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1177 u88 88),(R (R Z5175 u56 56) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z6094,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6874,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4698 u56 56),Z7846,(R Z483 u26 26)⟩,⟨Z1478,(R Z5457 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z6358 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4879,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1823 36),Z5704,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2733 113),(R Z6643 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3559,(R (R Z7229 u82 82) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7514 u88 88),(R u65 Z116 65)⟩,⟨Z979,(R Z5045 u76 76),Z979,Z979⟩,⟨Z2209,Z5935,Z2209,Z2209⟩,⟨(R u90 Z3004 90),(R Z6765 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4327,(R (R Z7672 u92 92) u104 104),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z5235,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2358,Z6151,Z2358,Z2358⟩,⟨Z3199,(R (R Z6910 u82 82) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),(R Z4747 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),Z5497,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2548 49),(R Z6422 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,(R Z7117 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z747 79),Z4897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z5741,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2783 86),Z6671,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3615,(R (R Z7274 u82 82) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z173,Z3874,(R (R Z7546 u88 88) u104 104),Z173⟩,⟨(R (R Z1020 u82 82) u92 92),Z5071,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u36 Z2244 36),Z5999,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3057 127),(R Z6803 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z375,Z4466,(R Z7779 u104 104),Z375⟩,⟨Z1341,Z5288,Z1341,Z1341⟩,⟨(R u102 Z2394 102),(R (R Z6206 u82 82) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),Z6970,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4776,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5605 u56 56),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6574 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,Z7158,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z764 15),(R Z4924 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z5821 u106 106),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u63 Z2826 63),Z6704,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7309 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R Z7381 u104 104),(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4986 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5841 u106 106),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u49 Z2914 49),Z6732,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z244,(R Z4098 u76 76),(R (R Z7571 u92 92) u104 104),Z244⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5143,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2274,Z6070,Z2274,Z2274⟩,⟨Z3118,(R Z6856 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z441 65),Z4642,(R Z7827 u104 104),(R u65 Z441 65)⟩,⟨Z1411,Z5432,Z1411,Z1411⟩,⟨(R Z2501 u104 104),Z6282,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z4847,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5660 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),Z6620,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3517,(R (R Z7206 u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7497 u88 88),(R u1 Z41 1)⟩,⟨Z966,(R Z5032 u76 76),Z966,Z966⟩,⟨Z2139,Z5859,Z2139,Z2139⟩,⟨Z2977,(R Z6751 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z287 86),Z4210,(R (R Z7653 u92 92) u104 104),(R u86 Z287 86)⟩,⟨Z1187,Z5179,Z1187,Z1187⟩,⟨Z2340,Z6106,Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6880,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4710 u56 56),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1494,(R Z5481 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z6371 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R Z7092 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4884 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1827 36),Z5726,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2744 113),(R Z6649 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R (R Z7235 u82 82) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R (R Z7532 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z983,(R Z5050 u76 76),Z983,Z983⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨Z3018,Z6774,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4354,(R Z7679 u92 92),(R u79 Z343 79)⟩,⟨Z1277,Z5245,Z1277,Z1277⟩,⟨Z2367,Z6160,Z2367,Z2367⟩,⟨Z3209,(R Z6939 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z579,Z4755,Z579,Z579⟩,⟨(R u86 Z1534 86),Z5505,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R (R Z6467 u92 92) u104 104),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3380,Z7123,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R Z4901 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z5745,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,Z6680,Z2790,Z2790⟩,⟨Z3619,(R Z7279 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3880,(R (R Z7550 u88 88) u104 104),(R Z190 u100 100)⟩,⟨(R Z1046 u22 22),Z5091,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2248,Z6007,Z2248,Z2248⟩,⟨Z3071,(R Z6818 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z390,Z4498,Z7789,Z390⟩,⟨Z1364,(R Z5294 u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7002 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4782,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5628,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,Z7164,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),(R Z4931 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z5825 u56 56),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3692,(R Z7325 u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R Z7400 u88 88),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4999 u56 56) u76 76),Z917,Z917⟩,⟨Z2105,(R Z5846 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z6737,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4114 u76 76),(R Z7605 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1132,Z5147,Z1132,Z1132⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6079,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R Z3122 u92 92),(R Z6863 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4661 u56 56) u106 106),(R Z7831 u104 104),(R u65 Z450 65)⟩,⟨(R Z1418 u26 26),Z5441,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2505 u104 104),(R Z6322 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3267 63),Z7057,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z714,Z4854,Z714,Z714⟩,⟨(R u36 Z1770 36),Z5681,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,(R Z6631 u104 104),Z2700,Z2700⟩,⟨Z3536,(R (R Z7210 u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3794,(R (R Z7504 u88 88) u92 92),(R u98 (R u65 Z65 65) 98)⟩,⟨Z971,(R (R Z5036 u76 76) u106 106),Z971,Z971⟩,⟨Z2146,(R Z5866 u56 56),Z2146,Z2146⟩,⟨(R Z2988 u26 26),(R Z6756 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4245,(R Z7659 u92 92),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5186,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨Z3177,Z6890,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z517 15),(R Z4733 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6378 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7107 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z736 15),(R Z4888 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u36 Z1837 36),Z5730,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6654,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3585,(R (R Z7258 u82 82) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3859,(R Z7537 u88 88),Z139⟩,⟨Z987,(R (R Z5054 u56 56) u76 76),Z987,Z987⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z6794 u88 88) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,Z4363,(R Z7684 u92 92),Z354⟩,⟨(R u90 Z1324 90),Z5256,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2376 102),Z6168,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3220,(R (R Z6952 u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z587,(R Z4761 u106 106),Z587,Z587⟩,⟨(R u90 Z1539 90),Z5587,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2594,(R Z6479 u92 92),Z2594,Z2594⟩,⟨Z3397,(R Z7145 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),(R Z4910 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1923 u97 97),Z5749,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u86 Z2794 86),Z6687,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3661,(R Z7285 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3982,(R Z7555 u88 88),Z194⟩,⟨(R u86 Z1052 86),(R Z5099 u56 56),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2252,Z6015,Z2252,Z2252⟩,⟨Z3087,(R Z6824 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4526 u106 106),(R Z7802 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1382,Z5299,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7018 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4810 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1624,(R Z5636 u106 106),Z1624,Z1624⟩,⟨(R u36 Z2661 36),Z6592,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3460,Z7172,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z792 79),(R Z4936 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2003,(R Z5829 u56 56),Z2003,Z2003⟩,⟨(R u127 Z2850 127),Z6718,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3701,Z7344,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7351,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4959 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z5834,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2906 u104 104),(R Z6724 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4054 u76 76),(R Z7560 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1110 86),(R Z5124 u56 56),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u36 Z2257 36),Z6027,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3097,(R Z6832 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z411 1),Z4546,(R Z7820 u104 104),(R u1 Z411 1)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨Z2475,Z6242,Z2475,Z2475⟩,⟨(R u127 Z3254 127),Z7026,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R Z4835 u56 56),Z688,Z688⟩,⟨Z1631,(R Z5647 u56 56),Z1631,Z1631⟩,⟨Z2682,(R Z6603 u104 104),Z2682,Z2682⟩,⟨Z3489,(R Z7183 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7470 u104 104),(R u65 Z31 65)⟩,⟨Z949,(R Z5008 u76 76),Z949,Z949⟩,⟨Z2122,(R (R Z5851 u56 56) u106 106),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6743,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4146,(R Z7615 u104 104),(R u86 Z276 86)⟩,⟨Z1155,Z5170,Z1155,Z1155⟩,⟨Z2303,Z6090,Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z6868 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4686,Z7843,Z472⟩,⟨Z1469,(R Z5451 u56 56),Z1469,Z1469⟩,⟨(R u49 Z2515 49),Z6339,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R Z4876 u106 106),Z721,Z721⟩,⟨(R (R Z1813 u97 97) u100 100),Z5698,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),(R Z6639 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R (R Z7220 u82 82) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R (R Z7509 u88 88) u92 92),(R u1 Z92 1)⟩,⟨Z976,(R Z5042 u76 76),Z976,Z976⟩,⟨(R Z2158 u34 34),Z5903,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u90 Z2995 90),(R Z6761 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4322,(R (R Z7669 u92 92) u104 104),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5215 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,Z6147,Z2352,Z2352⟩,⟨Z3196,Z6900,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),(R Z4740 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R Z5492 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R Z6395 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7114 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z5738,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6664,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3602,(R Z7267 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,(R Z7542 u88 88),(R u36 Z160 36)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z5066 u106 106),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2241,Z5995,Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z6800 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z369,Z4427,(R Z7717 u104 104),Z369⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5265 u56 56),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u102 Z2388 102),(R Z6198 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3227,(R Z6957 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨(R u86 Z1546 86),Z5602,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2622 113),Z6519,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R Z7155 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4918 u56 56) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1959 102),(R Z5818 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6699,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3670,Z7296,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R Z7378 u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4965 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z2037 36),(R Z5838 u106 106),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6728,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4078 u76 76),(R Z7564 u88 88),(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5135 u56 56),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2261,(R Z6046 u88 88),Z2261,Z2261⟩,⟨Z3109,Z6851,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),Z4630,(R Z7824 u104 104),(R u65 Z434 65)⟩,⟨Z1402,(R Z5310 u56 56),Z1402,Z1402⟩,⟨Z2479,(R Z6266 u104 104),Z2479,Z2479⟩,⟨(R u127 Z3258 127),Z7033,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R Z4842 u106 106),Z693,Z693⟩,⟨(R (R Z1657 u88 88) u92 92),Z5655,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2691,Z6615,Z2691,Z2691⟩,⟨Z3496,(R (R Z7202 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R Z7489 u88 88) u92 92),(R u1 Z37 1)⟩,⟨Z960,(R (R Z5029 u76 76) u106 106),Z960,Z960⟩,⟨(R (R Z2133 u97 97) u106 106),Z5856,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2961,Z6747,Z2961,Z2961⟩⟩,⟨⟨Z284,Z4194,Z7632,Z284⟩,⟨(R Z1179 u88 88),(R Z5176 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2321,Z6095,Z2321,Z2321⟩,⟨(R u127 Z3154 127),Z6875,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4699 u56 56),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1482,(R Z5461 u56 56),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6359 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7089 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4880 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1824 36),(R Z5705 u56 56),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),(R Z6644 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R (R Z7515 u88 88) u104 104),(R u65 Z117 65)⟩,⟨Z980,(R Z5047 u76 76),Z980,Z980⟩,⟨Z2212,Z5939,Z2212,Z2212⟩,⟨(R u90 Z3006 90),(R Z6767 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4338,(R Z7673 u92 92),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),Z5236,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2360,Z6152,Z2360,Z2360⟩,⟨Z3200,(R Z6912 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4748 u56 56) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5499,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2550 49),Z6430,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7119,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z4898 u56 56),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z5742,Z1897,Z1897⟩,⟨(R u102 Z2787 102),Z6674,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3616,(R (R Z7275 u82 82) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z179,Z3875,(R (R Z7547 u88 88) u104 104),Z179⟩,⟨(R (R Z1021 u88 88) u92 92),Z5072,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2245,(R Z6002 u104 104),Z2245,Z2245⟩,⟨(R u127 Z3061 127),(R Z6804 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z377,Z4470,(R Z7781 u104 104),Z377⟩,⟨Z1343,(R Z5289 u56 56),Z1343,Z1343⟩,⟨(R Z2397 u106 106),(R (R Z6207 u82 82) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4777 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5606,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6575 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z7159,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),(R Z4925 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5822 u106 106),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u127 Z2834 127),Z6707,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R (R Z7313 u88 88) u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R Z7382 u104 104),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R (R Z4988 u56 56) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2083,(R Z5843 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6733,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,(R Z4102 u76 76),(R Z7573 u92 92),Z247⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5144,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6071,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3119 u92 92),Z6858,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4646,(R Z7828 u104 104),(R u65 Z446 65)⟩,⟨Z1412,(R Z5436 u106 106),Z1412,Z1412⟩,⟨(R Z2502 u104 104),Z6286,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3263 127),(R Z7047 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4848,Z697,Z697⟩,⟨(R u102 (R u98 Z1757 98) 102),Z5661,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R Z2697 u100 100),Z6623,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3519,(R (R Z7207 u82 82) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7500 u88 88),(R u1 Z43 1)⟩,⟨Z967,(R (R Z5033 u56 56) u76 76),Z967,Z967⟩,⟨Z2140,(R Z5863 u56 56),Z2140,Z2140⟩,⟨Z2982,(R (R Z6752 u82 82) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u102 Z288 102),Z4234,(R Z7655 u92 92),(R u102 Z288 102)⟩,⟨Z1188,Z5183,Z1188,Z1188⟩,⟨Z2342,(R Z6114 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6883,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4714,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1495,Z5484,Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R Z7093 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4885 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1828 36),Z5727,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),(R Z6650 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R (R Z7241 u82 82) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R Z7533 u88 88),(R u65 Z128 65)⟩,⟨Z984,(R (R Z5051 u56 56) u76 76),Z984,Z984⟩,⟨Z2223,(R Z5962 u82 82),Z2223,Z2223⟩,⟨(R u63 Z3019 63),Z6776,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4358 u56 56),(R Z7680 u92 92),(R u79 Z344 79)⟩,⟨Z1287,Z5246,Z1287,Z1287⟩,⟨(R Z2369 u38 38),Z6162,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,(R (R Z6947 u88 88) u92 92),Z3210,Z3210⟩⟩,⟨⟨Z580,Z4756,Z580,Z580⟩,⟨(R u86 Z1535 86),(R Z5506 u56 56),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2572 113),(R Z6471 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z7125,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),(R Z4902 u56 56),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),Z5746,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),Z6682,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3620,(R Z7282 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3881,(R (R Z7551 u88 88) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),Z5094,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2249,Z6009,Z2249,Z2249⟩,⟨Z3075,(R Z6820 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R Z400 u88 88),(R Z4502 u56 56),(R Z7799 u104 104),(R Z400 u88 88)⟩,⟨Z1366,(R (R Z5295 u56 56) u106 106),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7009 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4802,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5629 u56 56),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6587,Z2647,Z2647⟩,⟨Z3454,Z7166,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z786 79),(R Z4933 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z5826,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6714 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R (R Z7336 u92 92) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R (R Z7404 u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z922,(R Z5004 u76 76),Z922,Z922⟩,⟨Z2107,(R (R Z5847 u56 56) u106 106),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6739,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4122,Z7611,(R (R Z271 u22 22) u38 38)⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R (R Z2293 u76 76) u100 100),Z6082,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3123 u92 92),(R Z6864 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4662 u56 56) u106 106),(R Z7832 u104 104),(R u65 Z452 65)⟩,⟨(R Z1420 u26 26),Z5442,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2509 49),Z6330,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7067,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z716,Z4855,Z716,Z716⟩,⟨(R u36 Z1773 36),Z5683,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2701 49),(R Z6632 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3545,(R (R Z7211 u82 82) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u65 Z66 65)⟩,⟨Z972,(R (R Z5037 u76 76) u106 106),Z972,Z972⟩,⟨Z2148,(R Z5867 u56 56),Z2148,Z2148⟩,⟨(R Z2989 u26 26),(R (R Z6757 u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4246,(R (R Z7660 u92 92) u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5187 u56 56),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2347,Z6139,Z2347,Z2347⟩,⟨Z3184,(R Z6894 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z518 15),(R Z4734 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R Z5488 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R Z6382 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7109 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4889,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1838 36),Z5731,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6655,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3589,(R Z7260 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7538 u88 88),Z141⟩,⟨Z988,(R (R Z5055 u56 56) u76 76),Z988,Z988⟩,⟨Z2236,(R Z5974 u88 88),Z2236,Z2236⟩,⟨(R u63 Z3036 63),(R Z6795 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z356,Z4366,(R Z7705 u104 104),Z356⟩,⟨(R u90 Z1333 90),Z5257,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2377,(R Z6170 u82 82),Z2377,Z2377⟩,⟨Z3221,(R Z6953 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z588,Z4763,Z588,Z588⟩,⟨(R u86 Z1540 86),(R Z5595 u56 56),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2597 49),(R Z6484 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),(R Z4913 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z5750 u56 56),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6691,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3663,(R Z7287 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3990,(R Z7556 u88 88),(R u1 Z195 1)⟩,⟨(R u86 Z1053 86),Z5100,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2253 36),Z6018,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3091,(R Z6825 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4534,Z7809,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1388 u92 92),(R Z5300 u56 56),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6227 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7019 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4811,Z669,Z669⟩,⟨Z1627,Z5638,Z1627,Z1627⟩,⟨(R u36 Z2667 36),Z6594,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3463,(R (R Z7174 u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z793 79),(R Z4953 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z5830,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R Z6719 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,Z7345,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7365,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R Z5835 u56 56),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2907 u88 88),Z6725,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4061 u76 76),(R Z7561 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1111 86),Z5125,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2258,Z6031,Z2258,Z2258⟩,⟨Z3099,Z6834,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),Z4547,(R Z7821 u104 104),(R u1 Z414 1)⟩,⟨Z1399,(R Z5307 u56 56),Z1399,Z1399⟩,⟨Z2476,(R Z6246 u92 92),Z2476,Z2476⟩,⟨(R u127 Z3255 127),Z7027,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨(R (R Z1653 u88 88) u92 92),Z5648,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2684,Z6607,Z2684,Z2684⟩,⟨Z3491,(R Z7185 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3761,(R Z7473 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z950,(R (R Z5009 u56 56) u76 76),Z950,Z950⟩,⟨Z2125,Z5853,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6744,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4162 u106 106),(R Z7616 u104 104),(R u102 Z277 102)⟩,⟨Z1168,(R Z5173 u106 106),Z1168,Z1168⟩,⟨Z2304,Z6091,Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6870,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4694,Z7844,(R Z480 u26 26)⟩,⟨Z1470,Z5452,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6350 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z7084 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z722,Z4877,Z722,Z722⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5699 u56 56),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2727 113),(R Z6640 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3555,(R Z7226 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R (R Z7510 u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z977,(R Z5043 u76 76),Z977,Z977⟩,⟨Z2189,(R Z5907 u92 92),Z2189,Z2189⟩,⟨(R u90 Z2998 90),(R Z6762 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4325,(R (R Z7670 u92 92) u104 104),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R Z5219 u56 56),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2354,Z6148,Z2354,Z2354⟩,⟨Z3197,(R (R Z6903 u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R Z4743 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5493 u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),(R Z6398 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7115 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z4895 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z5739,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,Z6666,Z2781,Z2781⟩,⟨Z3613,(R (R Z7272 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,(R Z7543 u88 88),(R u36 Z161 36)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5069,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R Z6801 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z372,Z4450,Z7771,Z372⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5266,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u102 Z2389 102),(R Z6199 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3228,(R Z6958 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4771,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5603,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6570,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3433,(R Z7156 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z762 15),(R Z4920 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1960 102),(R Z5819 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,Z6702,Z2806,Z2806⟩,⟨Z3680,(R Z7307 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7379 u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,(R Z5839 u106 106),Z2039,Z2039⟩,⟨(R (R Z2911 u88 88) u104 104),Z6730,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4079 u76 76),(R Z7565 u88 88),(R u65 Z237 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5140,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2262 36),Z6066,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3111,Z6853,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z437 65),Z4634,(R Z7825 u104 104),(R u65 Z437 65)⟩,⟨Z1403,(R Z5311 u56 56),Z1403,Z1403⟩,⟨Z2493,Z6270,Z2493,Z2493⟩,⟨(R u127 Z3259 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4845,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z6618,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3498,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7490 u88 88),(R u1 Z38 1)⟩,⟨Z964,(R Z5030 u76 76),Z964,Z964⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5857 u56 56),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2965,(R Z6748 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z285 86),Z4202,(R Z7638 u92 92),(R u86 Z285 86)⟩,⟨(R Z1180 u88 88),(R Z5177 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,Z6099,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6876,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4702,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6366 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z7090 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1825 36),(R Z5706 u56 56),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),(R Z6646 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R (R Z7233 u82 82) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,(R Z7518 u88 88),(R u65 Z118 65)⟩,⟨Z981,(R (R Z5048 u56 56) u76 76),Z981,Z981⟩,⟨Z2214,Z5955,Z2214,Z2214⟩,⟨(R u90 Z3009 90),Z6768,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4341 u106 106),(R Z7674 u92 92),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z5243,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2361,Z6155,Z2361,Z2361⟩,⟨Z3201,(R Z6925 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z562 u76 76),(R Z4749 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1532 90),(R Z5503 u56 56),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2568 113),Z6431,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3376,Z7120,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),Z4899,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z5743,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2788 86),Z6675,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3617,(R (R Z7276 u82 82) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3878,(R (R Z7548 u88 88) u104 104),(R Z188 u76 76)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5089,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2246,(R Z6003 u104 104),Z2246,Z2246⟩,⟨(R u127 Z3062 127),(R Z6805 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z378,(R Z4486 u106 106),Z7787,Z378⟩,⟨Z1345,Z5290,Z1345,Z1345⟩,⟨Z2401,(R Z6211 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6977 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4780,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5607,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6576 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z766 15),(R Z4926 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1970 102),Z5823,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),Z6708,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R Z7316 u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,Z7389,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z4989 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2084,(R (R Z5844 u56 56) u106 106),Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R Z6734 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z249,(R Z4106 u76 76),(R Z7577 u92 92),Z249⟩,⟨Z1129,(R Z5145 u56 56),Z1129,Z1129⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6074 u104 104),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3120 u92 92),Z6859,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4654 u106 106),(R Z7829 u104 104),(R u65 Z447 65)⟩,⟨Z1413,Z5439,Z1413,Z1413⟩,⟨Z2503,Z6290,Z2503,Z2503⟩,⟨Z3264,(R Z7049 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z704,Z4851,Z704,Z704⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),Z5662,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,⟨(R Z2698 u100 100),Z6627,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3521,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R (R Z7501 u88 88) u92 92),(R u65 Z62 65)⟩,⟨Z969,(R Z5034 u76 76),Z969,Z969⟩,⟨Z2142,Z5864,Z2142,Z2142⟩,⟨Z2986,(R Z6753 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4238,(R Z7656 u92 92),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1190,(R Z5184 u56 56),Z1190,Z1190⟩,⟨Z2343,Z6127,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6884 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4718,Z512,Z512⟩,⟨Z1496,(R Z5485 u56 56),Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R Z7094 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4886 u56 56) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1835 36),Z5728,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2750,(R Z6651 u104 104),Z2750,Z2750⟩,⟨Z3579,(R Z7244 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z7534 u88 88),(R u65 Z129 65)⟩,⟨Z985,(R Z5052 u76 76),Z985,Z985⟩,⟨Z2224,(R Z5963 u82 82),Z2224,Z2224⟩,⟨(R u63 Z3023 63),(R Z6779 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4361,(R Z7681 u92 92),(R u79 Z346 79)⟩,⟨(R u90 Z1320 90),Z5247,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2370 u38 38),Z6166,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3215,(R Z6950 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z581,Z4757,Z581,Z581⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5507 u56 56),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6474 u92 92),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3394,Z7126,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z753 79),Z4903,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),(R Z5747 u56 56),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2792 86),Z6683,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3654,(R Z7283 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3885,(R Z7553 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1049,(R Z5095 u106 106),Z1049,Z1049⟩,⟨(R u36 Z2250 36),Z6011,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3085,(R Z6821 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R Z401 u104 104),Z4510,(R Z7800 u104 104),(R Z401 u104 104)⟩,⟨Z1367,(R Z5296 u106 106),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6220 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7016 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4806 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨(R u36 Z2655 36),Z6590,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3456,Z7169,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4934 u56 56) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,Z5827,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6716,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7338 u92 92),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7407 u88 88),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5005 u76 76) u106 106),Z940,Z940⟩,⟨Z2108,(R Z5848 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z6740,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4130,(R Z7612 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1142,Z5167,Z1142,Z1142⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6083,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3124,(R Z6865 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R Z4663 u56 56) u106 106),Z7833,Z459⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6331,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z7070 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z718,(R Z4856 u56 56),Z718,Z718⟩,⟨Z1808,(R (R Z5690 u56 56) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R Z6635 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3546,(R (R Z7212 u82 82) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3811,(R (R Z7506 u88 88) u92 92),(R u98 (R u65 Z68 65) 98)⟩,⟨Z973,(R (R Z5038 u76 76) u106 106),Z973,Z973⟩,⟨Z2149,(R Z5869 u56 56),Z2149,Z2149⟩,⟨(R Z2990 u26 26),(R Z6758 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z300,Z4247,(R Z7662 u92 92),Z300⟩,⟨Z1235,Z5189,Z1235,Z1235⟩,⟨Z2348,(R Z6142 u104 104),Z2348,Z2348⟩,⟨Z3188,Z6895,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R Z4736 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R Z5489 u106 106),Z1503,Z1503⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6386 u88 88),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3322,(R Z7110 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 (R Z1842 u34 34) 36),(R Z5733 u106 106),(R u36 (R Z1842 u34 34) 36),(R u36 (R Z1842 u34 34) 36)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6656,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3591,(R Z7262 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3861,(R (R Z7539 u88 88) u104 104),(R u36 Z154 36)⟩,⟨Z989,Z5060,Z989,Z989⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R Z6797 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z364,Z4422,(R Z7714 u104 104),Z364⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5261 u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2378,(R (R Z6178 u82 82) u88 88),Z2378,Z2378⟩,⟨Z3222,(R Z6954 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z589,Z4764,Z589,Z589⟩,⟨(R u86 Z1541 86),Z5597,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),(R Z6487 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z7152 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z4914 u76 76) u106 106),Z758,Z758⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z5751 u56 56),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u102 Z2796 102),Z6692,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3665,(R Z7288 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4006,(R Z7557 u88 88),(R u1 Z199 1)⟩,⟨(R u86 Z1057 86),Z5101,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2254,Z6019,Z2254,Z2254⟩,⟨Z3093,(R Z6826 u92 92),Z3093,Z3093⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4538,Z7810,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1389 u92 92),Z5301,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7020 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4827,Z671,Z671⟩,⟨Z1628,Z5639,Z1628,Z1628⟩,⟨(R Z2669 u56 56),Z6595,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3465,(R (R Z7176 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z794 79),(R Z4954 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,Z5831,Z2016,Z2016⟩,⟨Z2855,Z6720,Z2855,Z2855⟩,⟨Z3704,(R Z7346 u104 104),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28588 ok28588)
