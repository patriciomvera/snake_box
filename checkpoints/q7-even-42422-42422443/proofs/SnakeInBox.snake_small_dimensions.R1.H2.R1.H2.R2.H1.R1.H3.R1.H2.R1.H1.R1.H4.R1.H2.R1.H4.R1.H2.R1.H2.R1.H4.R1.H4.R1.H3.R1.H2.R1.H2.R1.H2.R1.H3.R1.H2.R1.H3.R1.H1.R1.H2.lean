import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s23633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080969471201902627) (lf 155653) (lf 155653)) (node (lf 62126769446959) (lf 9150566945342316298294) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555817045) (lf 107764958265412) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969217) (lf 1044928579018031146) (lf 8657969217) (lf 8657969217))) (node (node (lf 9887580933094851559428) (lf 1008898681950502928) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1441187619047604256) (lf 9298239996915272777818) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6912794663) (lf 1062926487001071628) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 8560262136579375169606) (lf 3277107) (lf 3277107))) (node (node (lf 51129237069845) (lf 954858784151683096) (lf 51129237069845) (lf 51129237069845)) (node (lf 15839297676) (lf 14965571604) (lf 15839297676) (lf 15839297676)) (node (lf 16175194287) (lf 76969035464716) (lf 16175194287) (lf 16175194287)) (lf 3490145)) (node (node (lf 56628540137479) (lf 9297942731852075089960) (lf 56628540137479) (lf 56628540137479)) (node (lf 14497259730) (lf 1062954526560845862) (lf 14497259730) (lf 14497259730)) (node (lf 17249018089) (lf 7785021460) (lf 17249018089) (lf 17249018089)) (lf 138549404860432))) (node (node (node (lf 7158066364012550996100) (lf 1008922877850550356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 8855446067257749012544) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 945866978798223434) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 107758314094640) (lf 3293443) (lf 3293443))) (node (node (lf 13892968591) (lf 1008906378532012048) (lf 13892968591) (lf 13892968591)) (node (lf 15369674949) (lf 105014770073642) (lf 15369674949) (lf 15369674949)) (node (lf 7584161833) (lf 972868788104658982) (lf 7584161833) (lf 7584161833)) (lf 3506497)) (node (node (lf 221199) (lf 981901273039798296) (lf 221199) (lf 221199)) (node (lf 53331750412305) (lf 6376095764) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 7969759128750899150860) (lf 132507192107241) (lf 132507192107241)) (lf 3506545)) (node (node (lf 57727649128485) (lf 9150512894450206359592) (lf 57727649128485) (lf 57727649128485)) (node (lf 135804116164807) (lf 1062954526829281322) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 972870983906312228) (lf 16846315707) (lf 16846315707)) (lf 837759151358033948))) (node (node (node (lf 10134560903) (lf 1117015865977405536) (lf 10134560903) (lf 10134560903)) (node (lf 2040001) (lf 9150566958536455831630) (lf 2040001) (lf 2040001)) (node (lf 106994141370981130044981282) (lf 1044957723190165586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 118753162035248) (lf 3424537) (lf 3424537))) (node (node (lf 46731190542357) (lf 1080977167783411728) (lf 46731190542357) (lf 46731190542357)) (node (lf 5973270597) (lf 105012755857420) (lf 5973270597) (lf 5973270597)) (node (lf 7449976939) (lf 9127559216) (lf 7449976939) (lf 7449976939)) (lf 3440975)) (node (node (lf 1564823) (lf 6420223628153316507676) (lf 1564823) (lf 1564823)) (node (lf 133605361361107) (lf 107764957872164) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867123) (lf 882782498147827724) (lf 68727597867123) (lf 68727597867123)) (lf 3441021)) (node (node (lf 8633913991695749628042) (lf 8264961095818015064110) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973401625) (lf 118753631862832) (lf 5973401625) (lf 5973401625)) (node (lf 1056887) (lf 972885277557686308) (lf 1056887) (lf 1056887)) (lf 1008898686447255592))) (node (node (node (lf 5033271307) (lf 783712100156669968) (lf 5033271307) (lf 5033271307)) (node (lf 2072763) (lf 9150593983432754987092) (lf 2072763) (lf 2072763)) (node (lf 1876069) (lf 129757338239068) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1062977062656868400) (lf 3227941) (lf 3227941))) (node (node (lf 1261056276323049494) (lf 1117015860944044048) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12175328519691862294538) (lf 122604942393356) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 115457848393808) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490135)) (node (node (lf 15101075617) (lf 8855392004271011168284) (lf 15101075617) (lf 15101075617)) (node (lf 64327135158341) (lf 127556167467044) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 3221520404) (lf 16577880247) (lf 16577880247)) (lf 95668450738192)) (node (node (lf 91277957943849737030778894) (lf 8265096203806836424750) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159866687700) (lf 127556167467058) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056383) (lf 129749620588580) (lf 2056383) (lf 2056383)) (lf 1008906383028650038)))) (node (node (node (node (lf 1106053) (lf 1116998271643877440) (lf 1106053) (lf 1106053)) (node (lf 7583703081) (lf 8265105217603160948794) (lf 7583703081) (lf 7583703081)) (node (lf 51133398294557) (lf 122608834707526) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050849) (lf 93464663031850) (lf 17249050849) (lf 17249050849))) (node (node (lf 1171471) (lf 819750793317302288) (lf 1171471) (lf 1171471)) (node (lf 1581217) (lf 107764958093380) (lf 1581217) (lf 1581217)) (node (lf 15638257831) (lf 9127460884) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 127551134302288) (lf 3506487) (lf 3506487))) (node (node (lf 85837127537679366701088780) (lf 981890277923356696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 100949364644900102929432590) (lf 107758515421204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 972854491231846412) (lf 16040911023) (lf 16040911023)) (lf 3260771)) (node (node (lf 127005338443943) (lf 7822257249148155150376) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 105014769369130) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 107759924707348) (lf 2056315) (lf 2056315)) (lf 113260637044760))) (node (node (node (lf 4630618117) (lf 1008923977362178134) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 9298239982621621616704) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827023) (lf 1044957722653294666) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 108857020432432) (lf 3375377) (lf 3375377))) (node (node (lf 10035389081661512728588) (lf 927847081589604368) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1630279) (lf 108860778733638) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 891806193835098154) (lf 136904835915945) (lf 136904835915945)) (lf 3260741)) (node (node (lf 778263) (lf 981902372551442456) (lf 778263) (lf 778263)) (node (lf 7583965201) (lf 129757338238996) (lf 7583965201) (lf 7583965201)) (node (lf 132507124990184) (lf 76969169780748) (lf 132507124990184) (lf 132507124990184)) (lf 3309941)) (node (node (lf 127554691580040) (lf 8855401018067335692328) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571222) (lf 12818202672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 107756703318052) (lf 2072701) (lf 2072701)) (lf 963859940924637212))) (node (node (node (lf 13355835527) (lf 1135043456478969976) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 9298167932724164952142) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 122609640308818) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7785283632) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 1008922871206674448) (lf 1237015) (lf 1237015)) (node (lf 7047159879) (lf 765688908842614796) (lf 7047159879) (lf 7047159879)) (node (lf 16040960235) (lf 891820487486259268) (lf 16040960235) (lf 16040960235)) (lf 3211601)) (node (node (lf 1318945) (lf 7084333436405832597532) (lf 1318945) (lf 1318945)) (node (lf 8043744303020015894674) (lf 108858027065380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 8707754992490189996044) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3383707)) (node (node (lf 2885984269) (lf 7600923345159537033262) (lf 2885984269) (lf 2885984269)) (node (lf 53332287332377) (lf 127556167467056) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007727) (lf 108857020432420) (lf 1007727) (lf 1007727)) (lf 864786796906020910))) (node (node (node (lf 9597722763) (lf 981870486713761808) (lf 9597722763) (lf 9597722763)) (node (lf 16980123805) (lf 8265123247394833252438) (lf 16980123805) (lf 16980123805)) (node (lf 7047258149) (lf 1062977070374420584) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 891820486144081988) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 1135043453861691408) (lf 3959660571) (lf 3959660571)) (node (lf 13893197963) (lf 972854491702034444) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 129751499767888) (lf 139104396091621) (lf 139104396091621)) (lf 3490139)) (node (node (lf 319523) (lf 9150566931048665137180) (lf 319523) (lf 319523)) (node (lf 64327672078421) (lf 129757338239012) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 6174310420) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603152)) (node (node (lf 855780147877691534) (lf 8265105211006091182126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 1004411581708681284) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 129750157590564) (lf 1958111) (lf 1958111)) (lf 927843788759089210)))) (node (node (node (node (lf 1597573) (lf 1008919577168183374) (lf 1597573) (lf 1597573)) (node (lf 35737416572945) (lf 8265069192104676802624) (lf 35737416572945) (lf 35737416572945)) (node (lf 68725987057693) (lf 108858027245638) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018049) (lf 5369118768) (lf 17249018049) (lf 17249018049))) (node (node (lf 5301723147) (lf 963865983540641808) (lf 5301723147) (lf 5301723147)) (node (lf 614467) (lf 127558314950719) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 107761266884644) (lf 16577781927) (lf 16577781927)) (lf 3473723)) (node (node (lf 10478164982626875768844) (lf 1135012667535654936) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 999912930287337614) (lf 122609103093780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695761) (lf 76973598867468) (lf 62129722695761) (lf 62129722695761)) (lf 3244397)) (node (node (lf 8486322024707362447522) (lf 7822284270745919422504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 103366625961301253300994070) (lf 105014769614890) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255332411) (lf 118755041148948) (lf 8255332411) (lf 8255332411)) (lf 123156241842200))) (node (node (node (lf 9463472261) (lf 1135024762163740739) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974220062870) (lf 8855392031758801862734) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106390194929471084095537184) (lf 122610042732624) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490065) (lf 1044943972181000240) (lf 3490065) (lf 3490065))) (node (node (lf 1204243) (lf 1008911876090232848) (lf 1204243) (lf 1204243)) (node (lf 118211393151111) (lf 115457848500306) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803241) (lf 1062942979675488298) (lf 136905372803241) (lf 136905372803241)) (lf 3424585)) (node (node (lf 1319055) (lf 1008926169741606936) (lf 1319055) (lf 1319055)) (node (lf 102158438020456222141603906) (lf 105014500835364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 76971183046668) (lf 1990771) (lf 1990771)) (lf 3449251)) (node (node (lf 3959775243) (lf 9150566937645734903848) (lf 3959775243) (lf 3959775243)) (node (lf 53332287348821) (lf 108864469516336) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329366109) (lf 115454224236580) (lf 68727329366109) (lf 68727329366109)) (lf 1080953531236483100))) (node (node (node (lf 92368171745412) (lf 100059182202896) (lf 92368171745412) (lf 92368171745412)) (node (lf 11585104751532957843482) (lf 8043744303011894837332) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892547) (lf 1062968272133914712) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 115456506216496) (lf 3490077) (lf 3490077))) (node (node (lf 14429642899) (lf 981902372551442448) (lf 14429642899) (lf 14429642899)) (node (lf 7047159889) (lf 105012756103180) (lf 7047159889) (lf 7047159889)) (node (lf 16040943787) (lf 1062957273326649412) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 6509830173) (lf 8855301932278463594524) (lf 6509830173) (lf 6509830173)) (node (lf 1744981) (lf 14965932068) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 945832895347048460) (lf 8121147479) (lf 8121147479)) (lf 3506559)) (node (node (lf 7315267621) (lf 8265006131814288850990) (lf 7315267621) (lf 7315267621)) (node (lf 8120967257) (lf 12818743344) (lf 8120967257) (lf 8120967257)) (node (lf 2105595) (lf 127550328799268) (lf 2105595) (lf 2105595)) (lf 954858784151855150))) (node (node (node (lf 11476787339) (lf 1134992876326060048) (lf 11476787339) (lf 11476787339)) (node (lf 516155) (lf 8855446079352376918102) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 129757338304620) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 7969939303522319876164) (lf 3457325) (lf 3457325))) (node (node (lf 10537361547) (lf 1134992876326060056) (lf 10537361547) (lf 10537361547)) (node (lf 15906463941) (lf 1044957718492545036) (lf 15906463941) (lf 15906463941)) (node (lf 1135039063399416036) (lf 1062968268442927192) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244381)) (node (node (lf 6778331173) (lf 6715398561528040243240) (lf 6778331173) (lf 6778331173)) (node (lf 64327403610133) (lf 860280998456541222) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872528070710259515480) (lf 107756703318036) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 113260637044752)) (node (node (lf 8781505959233624260750) (lf 7822257256844736544822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 1004418178778546244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 1044926379995037734) (lf 8658067577) (lf 8658067577)) (lf 1080966176089964602)))) (node (node (node (node (lf 1597575) (lf 1135020366734786638) (lf 1597575) (lf 1597575)) (node (lf 32439284424723) (lf 8265096213702441074752) (lf 32439284424723) (lf 32439284424723)) (node (lf 1826911) (lf 1062958370959122502) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 891820483057057840) (lf 3162371) (lf 3162371))) (node (node (lf 11745222795) (lf 1116988373152940048) (lf 11745222795) (lf 11745222795)) (node (lf 1663171) (lf 12818907172) (lf 1663171) (lf 1663171)) (node (lf 8121032807) (lf 127552476479524) (lf 8121032807) (lf 8121032807)) (lf 3375425)) (node (node (lf 270363) (lf 1008919572671741976) (lf 270363) (lf 270363)) (node (lf 6510223439) (lf 122609640030228) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 765688905822715916) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3408241)) (node (node (lf 1384489) (lf 9150449844055423057960) (lf 1384489) (lf 1384489)) (node (lf 135804250415315) (lf 122606955757610) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 93461844148260) (lf 16980599019) (lf 16980599019)) (lf 136352529055768))) (node (node (node (lf 1105927) (lf 1135026963804553306) (lf 1105927) (lf 1105927)) (node (lf 12953510057) (lf 8855401038958056620110) (lf 12953510057) (lf 12953510057)) (node (lf 123709958062240) (lf 14966227024) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293461) (lf 972888576092618800) (lf 3293461) (lf 3293461))) (node (node (lf 5570453523) (lf 954876376337989648) (lf 5570453523) (lf 5570453523)) (node (lf 1035941177349128326) (lf 127552476479583) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 111059801817136) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260747)) (node (node (lf 1269903) (lf 1117015860944044056) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222074355730) (lf 12818186276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 1044912086343614476) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 837765199679471754) (lf 9298239969427482083368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510288983) (lf 6375997488) (lf 6510288983) (lf 6510288983)) (node (lf 16980599021) (lf 129749620228132) (lf 16980599021) (lf 16980599021)) (lf 837761900606865448))) (node (node (node (lf 11275411590) (lf 131948911722512) (lf 11275411590) (lf 11275411590)) (node (lf 1581243) (lf 8855419056655101018196) (lf 1581243) (lf 1581243)) (node (lf 1925283) (lf 122610042962008) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 118755041148976) (lf 3440927) (lf 3440927))) (node (node (lf 48929945346069) (lf 1080983764853276688) (lf 48929945346069) (lf 48929945346069)) (node (lf 1477237858288402500) (lf 1004411577950584844) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1941613) (lf 972886380290703430) (lf 1941613) (lf 1941613)) (lf 3359063)) (node (node (lf 4362346513) (lf 8265069172313467502620) (lf 4362346513) (lf 4362346513)) (node (lf 48933972369429) (lf 118753631862820) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 972854493111320588) (lf 16712130791) (lf 16712130791)) (lf 89620666875920)) (node (node (lf 1433647) (lf 7822347324439237607470) (lf 1433647) (lf 1433647)) (node (lf 123709622509781) (lf 122608834625586) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105535) (lf 118753430536228) (lf 2105535) (lf 2105535)) (lf 1116988376039227438))) (node (node (node (lf 1155085) (lf 864783491727163408) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 8855446081551400173658) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 76974941143052) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 1044942873474957380) (lf 3506479) (lf 3506479))) (node (node (lf 12550627467) (lf 1008898681950502936) (lf 12550627467) (lf 12550627467)) (node (lf 15839346884) (lf 105012756643852) (lf 15839346884) (lf 15839346884)) (node (lf 7449731119) (lf 945832893064839180) (lf 7449731119) (lf 7449731119)) (lf 3375457)) (node (node (lf 56628003282983) (lf 7822203205952626606120) (lf 56628003282983) (lf 56628003282983)) (node (lf 64327135043605) (lf 1004411579695415334) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456473) (lf 118753161773076) (lf 136905775456473) (lf 136905775456473)) (lf 123156241842192)) (node (node (lf 7583703087) (lf 9150512902146787754038) (lf 7583703087) (lf 7583703087)) (node (lf 1126021967331868874) (lf 122608700588100) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658034801) (lf 93463857463338) (lf 8658034801) (lf 8658034801)) (lf 954868685058244672))))) (node (node (node (node (node (lf 155659) (lf 1080969474624847936) (lf 155659) (lf 155659)) (node (lf 62125695688721) (lf 8855446061760190873654) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057755) (lf 107759924928580) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 1062942977795948586) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537246859) (lf 1080956277062172688) (lf 10537246859) (lf 10537246859)) (node (lf 1441222253865320480) (lf 9150666047623862812768) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040927463) (lf 9127100436) (lf 16040927463) (lf 16040927463)) (node (lf 3326259) (lf 8707908146763358076998) (lf 3326259) (lf 3326259))) (node (node (lf 51129505521685) (lf 864791188308672536) (lf 51129505521685) (lf 51129505521685)) (node (lf 1695823) (lf 105014769303572) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 882782497342259212) (lf 16040943823) (lf 16040943823)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 8264961092519480180776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118761551708356) (lf 1062972118746890278) (lf 118761551708356) (lf 118761551708356)) (node (lf 17249018073) (lf 945863679390810132) (lf 17249018073) (lf 17249018073)) (lf 92369915805720))) (node (node (node (lf 1089541) (lf 1080980469741125716) (lf 1089541) (lf 1089541)) (node (lf 30239992635415) (lf 9150593972437638709312) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 972888576562495562) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1044942872669356080) (lf 3318163) (lf 3318163))) (node (node (lf 927837190347636870) (lf 1080963973643681808) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 14295801989) (lf 12818907184) (lf 14295801989) (lf 14295801989)) (node (lf 8121032745) (lf 1044926382142717990) (lf 8121032745) (lf 8121032745)) (lf 3522881)) (node (node (lf 778267) (lf 1008922871206674456) (lf 778267) (lf 778267)) (node (lf 62127843434513) (lf 127550328922132) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 8560054939110678544396) (lf 141303419347177) (lf 141303419347177)) (lf 3539313)) (node (node (lf 11342766217) (lf 8855392010868080934952) (lf 11342766217) (lf 11342766217)) (node (lf 118211661586583) (lf 1062972119015325738) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 1044928579017981988) (lf 16846250203) (lf 16846250203)) (lf 864780749122306076))) (node (node (node (lf 11208302727) (lf 1135030262339436640) (lf 11208302727) (lf 11208302727)) (node (lf 2039977) (lf 9298140911126400680014) (lf 2039977) (lf 2039977)) (node (lf 1892581) (lf 1062964968028889170) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 6174670896) (lf 3473689) (lf 3473689))) (node (node (lf 10182728842672787832836) (lf 1117005965339246608) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7047012421) (lf 122604942032908) (lf 7047012421) (lf 7047012421)) (node (lf 7315742795) (lf 127552476479536) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 1564815) (lf 7822176177757792567324) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 107758515421220) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867109) (lf 7969876222341210996748) (lf 68727597867109) (lf 68727597867109)) (lf 3506557)) (node (node (lf 3288686629) (lf 7084387489496965791790) (lf 3288686629) (lf 3288686629)) (node (lf 66526426882073) (lf 12818546736) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056879) (lf 1044942872669356068) (lf 1056879) (lf 1056879)) (lf 1134999476013858856))) (node (node (node (lf 2885804043) (lf 864776894657298448) (lf 2885804043) (lf 2885804043)) (node (lf 16980074653) (lf 9298167936022699835476) (lf 16980074653) (lf 16980074653)) (node (lf 7315726437) (lf 12818743388) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 127551134302256) (lf 3260709) (lf 3260709))) (node (node (lf 1261056276323049492) (lf 1135030259721961488) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 99740291233317385788735498) (lf 945832893937762316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 118756383326288) (lf 139104396091627) (lf 139104396091627)) (lf 3539287)) (node (node (lf 123158188531868) (lf 9298113862040845713436) (lf 123158188531868) (lf 123158188531868)) (node (lf 46734814781461) (lf 127550328922148) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 107756703219732) (lf 16577781975) (lf 16577781975)) (lf 107214061027344)) (node (node (lf 96218744414351) (lf 8855392014166615818286) (lf 96218744414351) (lf 96218744414351)) (node (lf 136354006221012) (lf 127558314950706) (lf 136354006221012) (lf 136354006221012)) (node (lf 2023663) (lf 7785381924) (lf 2023663) (lf 2023663)) (lf 1080963977066709046)))) (node (node (node (node (lf 1138821) (lf 1135012670153392192) (lf 1138821) (lf 1138821)) (node (lf 4362477585) (lf 7822347334334842257472) (lf 4362477585) (lf 4362477585)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 1062942977796210730) (lf 17249050817) (lf 17249050817))) (node (node (lf 3154255887) (lf 864786790262095888) (lf 3154255887) (lf 3154255887)) (node (lf 2105537) (lf 122609103093823) (lf 2105537) (lf 2105537)) (node (lf 16040911047) (lf 91268592222244) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 972892976018292818) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875818004) (lf 1008911876090232856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 131405532717255) (lf 122608700391444) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 76971988254732) (lf 16040714415) (lf 16040714415)) (lf 3309923)) (node (node (lf 100617059360903) (lf 8855274917277769089064) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426915254343) (lf 882810541734133802) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615723) (lf 972892974139195412) (lf 8389615723) (lf 8389615723)) (lf 116561319460888))) (node (node (node (lf 2483200005) (lf 1080981569252753494) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503480342) (lf 7896161339924160348238) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 1062960569982378058) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 945864778902454320) (lf 3408145) (lf 3408145))) (node (node (lf 82209907429036952849072140) (lf 954868679756480528) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 5839118407) (lf 122608835166278) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803301) (lf 93467615821866) (lf 136905372803301) (lf 136905372803301)) (lf 3293509)) (node (node (lf 86441664369572614215221262) (lf 1008923970718318616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 12818743316) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 882782497342357516) (lf 140753663541484) (lf 140753663541484)) (lf 3252619)) (node (node (lf 1400875) (lf 9150548923247225389096) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061472918) (lf 14965686320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 108856349163556) (lf 68727732084845) (lf 68727732084845)) (lf 963877533110681628))) (node (node (node (lf 11208417415) (lf 85763786211344) (lf 11208417415) (lf 11208417415)) (node (lf 32439015923739) (lf 9150666037728258162766) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 118753631895640) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 115454895603760) (lf 3391773) (lf 3391773))) (node (node (lf 3691192343) (lf 1080980466318344208) (lf 3691192343) (lf 3691192343)) (node (lf 5973352517) (lf 1004396184787566604) (lf 5973352517) (lf 5973352517)) (node (lf 16846266603) (lf 107761266982980) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 2214830105) (lf 7822203199355556839452) (lf 2214830105) (lf 2214830105)) (node (lf 8929188018558074372242) (lf 122608834625572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 972854491232206860) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3408255)) (node (node (lf 7315218469) (lf 7822284274044454305838) (lf 7315218469) (lf 7315218469)) (node (lf 8120901717) (lf 129755190755376) (lf 8120901717) (lf 8120901717)) (node (lf 974943) (lf 1044943972181000228) (lf 974943) (lf 974943)) (lf 878307492130979886))) (node (node (node (lf 10403029131) (lf 1008892084880637968) (lf 10403029131) (lf 10403029131)) (node (lf 2072733) (lf 8855419057754612645974) (lf 2072733) (lf 2072733)) (node (lf 7852630117) (lf 127551134302303) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 945863679390908484) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 864776894657298456) (lf 6107144219) (lf 6107144219)) (node (lf 15772377291) (lf 76972190040076) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 9127755856) (lf 16175177957) (lf 16175177957)) (lf 3539291)) (node (node (lf 417827) (lf 9298140883638609985564) (lf 417827) (lf 417827)) (node (lf 51133264076821) (lf 12818743332) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 7784923156) (lf 2039929) (lf 2039929)) (lf 102259078152208)) (node (node (lf 1071961176664260774) (lf 8265123225404600696878) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 909834883244310596) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 765703199339659302) (lf 1958079) (lf 1958079)) (lf 963872585778118714)))) (node (node (node (node (lf 1138823) (lf 1008919579315667022) (lf 1138823) (lf 1138823)) (node (lf 62126769446953) (lf 8855365002464456196160) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725718556701) (lf 122608834805830) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 115454224252976) (lf 17248952545) (lf 17248952545))) (node (node (lf 3154239495) (lf 981880382318559248) (lf 3154239495) (lf 3154239495)) (node (lf 680003) (lf 76974941528076) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 108860778528804) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 10537361549) (lf 954876376337989656) (lf 10537361549) (lf 10537361549)) (node (lf 1071978770998050958) (lf 6375997460) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695729) (lf 6272640659568023879692) (lf 62129722695729) (lf 62129722695729)) (lf 3260781)) (node (node (lf 8486285992611741450374) (lf 7896071247040891846696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103367511432038939215151126) (lf 93464864358442) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266875) (lf 765703198936973348) (lf 8255266875) (lf 8255266875)) (lf 123158389325848))) (node (node (node (lf 13221568645) (lf 1008926174237950042) (lf 13221568645) (lf 13221568645)) (node (lf 1581239) (lf 9150539936938691559502) (lf 1581239) (lf 1581239)) (node (lf 106390194929471084095471648) (lf 14966030416) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 1062958370958917680) (lf 3522833) (lf 3522833))) (node (node (lf 3422724115) (lf 1080969471201902608) (lf 3422724115) (lf 3422724115)) (node (lf 127007486173319) (lf 118756383383640) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465828) (lf 9127215152) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457353)) (node (node (lf 1564833) (lf 1117012562409111576) (lf 1564833) (lf 1564833)) (node (lf 102157552558725185994768402) (lf 122606686879780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 945832893065068556) (lf 7852679251) (lf 7852679251)) (lf 3473785)) (node (node (lf 7181131819) (lf 8855446054063609479208) (lf 7181131819) (lf 7181131819)) (node (lf 5973401685) (lf 122608834625584) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227619420) (lf 118753161773092) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1116982328255512604))) (node (node (node (lf 9195012228) (lf 105557411430416) (lf 9195012228) (lf 9195012228)) (node (lf 12550758555) (lf 8265105231896812109908) (lf 12550758555) (lf 12550758555)) (node (lf 1892515) (lf 1062968266563772504) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 118753430536240) (lf 3522845) (lf 3522845))) (node (node (lf 14429642887) (lf 1008923970718318608) (lf 14429642887) (lf 14429642887)) (node (lf 12101532535098593296452) (lf 882810539720867852) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16846250155) (lf 107761267277892) (lf 16846250155) (lf 16846250155)) (lf 3342675)) (node (node (lf 2214797329) (lf 7822347314543632957468) (lf 2214797329) (lf 2214797329)) (node (lf 51133264076883) (lf 115455096930340) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 972854491500707852) (lf 8121147447) (lf 8121147447)) (lf 3539327)) (node (node (lf 7315267597) (lf 8855301942174068244526) (lf 7315267597) (lf 7315267597)) (node (lf 6510288921) (lf 7785406512) (lf 6510288921) (lf 6510288921)) (node (lf 2105591) (lf 129749620490276) (lf 2105591) (lf 2105591)) (lf 981880387217866798))) (node (node (node (lf 11476885643) (lf 783718697226534928) (lf 11476885643) (lf 11476885643)) (node (lf 516151) (lf 9150593984532266614870) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 76974940913676) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 945863681672626244) (lf 3359023) (lf 3359023))) (node (node (lf 12550643867) (lf 783718697226534936) (lf 12550643867) (lf 12550643867)) (node (lf 13624713357) (lf 1062926485121654796) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 1062977064535949416) (lf 1957999) (lf 1957999)) (lf 3277149)) (node (node (lf 10773348921001831055364) (lf 6862972514117985091624) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045637) (lf 105014500917286) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164312) (lf 111055640854548) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116559171977232)) (node (node (lf 3288719401) (lf 8265006136212335362102) (lf 3288719401) (lf 3288719401)) (node (lf 104576584825608357357895706) (lf 972885278027612228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 93461844197418) (lf 8658067569) (lf 8658067569)) (lf 1116994973108994106)))) (node (node (node (node (lf 1204363) (lf 963886881576763476) (lf 1204363) (lf 1204363)) (node (lf 63225878470707) (lf 8855392024062220468288) (lf 63225878470707) (lf 63225878470707)) (node (lf 794719) (lf 108859436556358) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 107757508788272) (lf 3195139) (lf 3195139))) (node (node (lf 13892706443) (lf 1135002771930857488) (lf 13892706443) (lf 13892706443)) (node (lf 1728707) (lf 9127583780) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 129751499767844) (lf 7047274537) (lf 7047274537)) (lf 3408193)) (node (node (lf 270351) (lf 1117005965339246616) (lf 270351) (lf 270351)) (node (lf 7583965263) (lf 118753631862804) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184944) (lf 7231889365801174908940) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3441009)) (node (node (lf 26940786663461) (lf 7822347321140702724136) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311441748119) (lf 1044940128319766570) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 882798990016725028) (lf 16980599003) (lf 16980599003)) (lf 138549404860440))) (node (node (node (lf 2617368583) (lf 1080987066810892384) (lf 2617368583) (lf 2617368583)) (node (lf 16711688375) (lf 9150548944137946316878) (lf 16711688375) (lf 16711688375)) (node (lf 140752589668512) (lf 972892974609006674) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326229) (lf 111056849027120) (lf 3326229) (lf 3326229))) (node (node (lf 14161207443) (lf 963883575726948368) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575395639430) (lf 127558315212904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 9127460912) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293515)) (node (node (lf 1564827) (lf 1135030259721961496) (lf 1564827) (lf 1564827)) (node (lf 120410953392339) (lf 14965669924) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 1062926485121531916) (lf 16577880275) (lf 16577880275)) (lf 3219847)) (node (node (lf 1053944579064422562) (lf 9298275998224501112872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526963769431) (lf 14965932080) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050861) (lf 7785021476) (lf 17249050861) (lf 17249050861)) (lf 864783498371137576))) (node (node (node (lf 11275411588) (lf 136347495104528) (lf 11275411588) (lf 11275411588)) (node (lf 12953542813) (lf 9150566961834990714964) (lf 12953542813) (lf 12953542813)) (node (lf 1990851) (lf 127550328922204) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 127550328897584) (lf 3490079) (lf 3490079))) (node (node (lf 1261025489527685140) (lf 1117012562409111568) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1663051) (lf 909804096918732812) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 1044943974328762438) (lf 8389501035) (lf 8389501035)) (lf 3408215)) (node (node (lf 6509830161) (lf 9150512887853136592924) (lf 6509830161) (lf 6509830161)) (node (lf 51132995625029) (lf 122610042732580) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 76973599326220) (lf 16712130775) (lf 16712130775)) (lf 92361661374480)) (node (node (lf 26941189349415) (lf 8265069182209072152622) (lf 26941189349415) (lf 26941189349415)) (node (lf 136903762043093) (lf 12818448434) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056439) (lf 1044953867785797668) (lf 2056439) (lf 2056439)) (lf 1135002774548742190))) (node (node (node (lf 1140957189) (lf 927833887449874448) (lf 1140957189) (lf 1140957189)) (node (lf 1564855) (lf 9150593986731289870426) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 76974941405196) (lf 15906676933) (lf 15906676933)) (node (lf 3522863) (lf 1062957271984472132) (lf 3522863) (lf 3522863))) (node (node (lf 14698373275) (lf 1080956277062172696) (lf 14698373275) (lf 14698373275)) (node (lf 13557596300) (lf 76973599350796) (lf 13557596300) (lf 13557596300)) (node (lf 16175194347) (lf 972854491231715340) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 30239321546759) (lf 8264925063722461151272) (lf 30239321546759) (lf 30239321546759)) (node (lf 102762974726248130400632852) (lf 122606687223846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130793) (lf 6174408724) (lf 16712130793) (lf 16712130793)) (lf 131952334995472)) (node (node (lf 35737416622121) (lf 8855392018564662329398) (lf 35737416622121) (lf 35737416622121)) (node (lf 999919527894007962) (lf 1044942872669577284) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658034785) (lf 945849385739485226) (lf 8658034785) (lf 8658034785)) (lf 963875884313002048))))) (node (node (node (node (node (lf 286739) (lf 1080969471201927232) (lf 286739) (lf 286739)) (node (lf 4362477609) (lf 8265096210403906191418) (lf 4362477609) (lf 4362477609)) (node (lf 53332555816989) (lf 122608700784708) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 93466273382442) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537246853) (lf 1116985074618007568) (lf 10537246853) (lf 10537246853)) (node (lf 11806492703664705503264) (lf 9298240000213807661152) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577798375) (lf 9127198740) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1044943972986585158) (lf 3359031) (lf 3359031))) (node (node (lf 51129237020685) (lf 927841584031383576) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535523139655) (lf 12818186260) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 891789696731217932) (lf 16040943791) (lf 16040943791)) (lf 3539297)) (node (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295908548) (lf 122606687518758) (lf 14295908548) (lf 14295908548)) (node (lf 16712016089) (lf 972885277557686292) (lf 16712016089) (lf 16712016089)) (lf 95668450738200))) (node (node (node (lf 1409392645) (lf 1135023665269669972) (lf 1409392645) (lf 1409392645)) (node (lf 65424633258023) (lf 9298167925027583557696) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 111057050501194) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 1062957271447273520) (lf 3326211) (lf 3326211))) (node (node (lf 44533509398541) (lf 864793387331960848) (lf 44533509398541) (lf 44533509398541)) (node (lf 15369543813) (lf 12818907186) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 93467615559722) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 188431) (lf 1080980466318344216) (lf 188431) (lf 188431)) (node (lf 7584096337) (lf 127558314950676) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731837160) (lf 8707628891700623392780) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178869)) (node (node (lf 15637749927) (lf 9150539916047970631720) (lf 15637749927) (lf 15637749927)) (node (lf 9076798002144061571270) (lf 105014769909802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 1062942977795899428) (lf 16846250171) (lf 16846250171)) (lf 927831143905607708))) (node (node (node (lf 13355786375) (lf 1135030259721961539) (lf 13355786375) (lf 13355786375)) (node (lf 16711688361) (lf 8855446074954330406990) (lf 16711688361) (lf 16711688361)) (node (lf 1925349) (lf 1062972121699680338) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 127550328799280) (lf 3490073) (lf 3490073))) (node (node (lf 10182981044251920580612) (lf 1135020364117164048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5973352519) (lf 860278797688422412) (lf 5973352519) (lf 5973352519)) (node (lf 7315742763) (lf 129751499767856) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 1826959) (lf 8855193845887406506012) (lf 1826959) (lf 1826959)) (node (lf 133605361377491) (lf 122608700391460) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 8560172032700990390284) (lf 68727597867093) (lf 68727597867093)) (lf 3539325)) (node (node (lf 3288686605) (lf 7822257252446690033710) (lf 3288686605) (lf 3288686605)) (node (lf 6510288981) (lf 6376095792) (lf 6510288981) (lf 6510288981)) (node (lf 1056863) (lf 1062957271447273508) (lf 1056863) (lf 1056863)) (lf 819750800632234030))) (node (node (node (lf 5033385995) (lf 927827290380009488) (lf 5033385995) (lf 5033385995)) (node (lf 1581213) (lf 9150666041026793046100) (lf 1581213) (lf 1581213)) (node (lf 7852597349) (lf 7785406556) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 129750157590576) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 1117024657037197328) (lf 1269787) (lf 1269787)) (node (lf 14698537163) (lf 1004418175020449804) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 9127559248) (lf 16175177963) (lf 16175177963)) (lf 3359067)) (node (node (lf 1335331) (lf 8043744272225569259548) (lf 1335331) (lf 1335331)) (node (lf 64327135158293) (lf 127558314950692) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 115454224138260) (lf 16577781943) (lf 16577781943)) (lf 100066497314832)) (node (node (lf 131403384971431) (lf 9150539919346505515054) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354476007638) (lf 129757338239026) (lf 136354476007638) (lf 136354476007638)) (node (lf 2023647) (lf 1062977062656868388) (lf 2023647) (lf 2023647)) (lf 1135007172595253302)))) (node (node (node (node (lf 1204357) (lf 963883580894396494) (lf 1204357) (lf 1204357)) (node (lf 7583834161) (lf 7896134310629814681664) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057749) (lf 972886377539240006) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018097) (lf 8707836073776157229098) (lf 17249018097) (lf 17249018097))) (node (node (lf 5301739535) (lf 927837185984806928) (lf 5301739535) (lf 5301739535)) (node (lf 565315) (lf 118760074371160) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 93467615510564) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 1062977062656868444) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875817996) (lf 1080969471201902616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 113813078204559) (lf 122608834625556) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1044912086343516172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691)) (node (node (lf 127005875364007) (lf 9150422822457658785832) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106488855) (lf 891817740988891178) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 115454895603732) (lf 8389615707) (lf 8389615707)) (lf 117658683621400))) (node (node (node (lf 4630683653) (lf 1117010366271782998) (lf 4630683653) (lf 4630683653)) (node (lf 12282290327) (lf 8043735292514105196622) (lf 12282290327) (lf 12282290327)) (node (lf 53332555800657) (lf 1062972121162809418) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440913) (lf 972886377069330480) (lf 3440913) (lf 3440913))) (node (node (lf 10035389090458612408334) (lf 963875879145439248) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 5302181895) (lf 111059801989194) (lf 5302181895) (lf 5302181895)) (node (lf 132506789388457) (lf 93467615920170) (lf 132506789388457) (lf 132506789388457)) (lf 3342661)) (node (node (lf 1319067) (lf 1117010363385823256) (lf 1319067) (lf 1319067)) (node (lf 12396716473473078771728) (lf 7785406484) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541480) (lf 891789696731316236) (lf 140753663541480) (lf 140753663541480)) (lf 3375481)) (node (node (lf 3959808043) (lf 8265123222106065813544) (lf 3959808043) (lf 3959808043)) (node (lf 9076798001593970114710) (lf 107764957872176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 111055640854564) (lf 68727732019293) (lf 68727732019293)) (lf 981874339434151964))) (node (node (node (lf 13355901063) (lf 92361661284368) (lf 13355901063) (lf 13355901063)) (node (lf 67623924949035) (lf 9298239990318203011150) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 1044953867785855064) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 1044950569250865200) (lf 3440925) (lf 3440925))) (node (node (lf 5838675991) (lf 1117009263874179088) (lf 5838675991) (lf 5838675991)) (node (lf 7047094341) (lf 105012756086796) (lf 7047094341) (lf 7047094341)) (node (lf 15906726091) (lf 972885280779075652) (lf 15906726091) (lf 15906726091)) (lf 3227987)) (node (node (lf 2214830097) (lf 7600923335263932383260) (lf 2214830097) (lf 2214830097)) (node (lf 8929206032956583854226) (lf 122609103093796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250566740) (lf 1062926485121794060) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3441023)) (node (node (lf 7315218445) (lf 7896071250339426730030) (lf 7315218445) (lf 7315218445)) (node (lf 5973385241) (lf 129749620613168) (lf 5973385241) (lf 5973385241)) (node (lf 909407) (lf 1062958370958917668) (lf 909407) (lf 909407)) (lf 927837191689322542))) (node (node (node (lf 11476770955) (lf 1080949679992307728) (lf 11476770955) (lf 11476770955)) (node (lf 138551351525532) (lf 9150566962934502342742) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693637) (lf 127558315049064) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 972885277557784644) (lf 3375405) (lf 3375405))) (node (node (lf 6107389979) (lf 981870486713761816) (lf 6107389979) (lf 6107389979)) (node (lf 14698504331) (lf 122604942491660) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 1044950571398529106) (lf 16980517101) (lf 16980517101)) (lf 3178845)) (node (node (lf 1368227) (lf 8855446047466539712540) (lf 1368227) (lf 1368227)) (node (lf 64327403610181) (lf 7785406500) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393833) (lf 93461709930516) (lf 66528440393833) (lf 66528440393833)) (lf 105564055535632)) (node (node (lf 1071961176664260750) (lf 8855446057362144362542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978123) (lf 122608700489796) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 91262820941862) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 981886984287633466)))) (node (node (node (node (lf 1204359) (lf 1080977171206242382) (lf 1204359) (lf 1204359)) (node (lf 62125695639569) (lf 9298086860234290741312) (lf 62125695639569) (lf 62125695639569)) (node (lf 12839492374438441861204) (lf 1044943972181205062) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248952513) (lf 127550328553520) (lf 17248952513) (lf 17248952513))) (node (node (lf 5301723143) (lf 1008901980485435408) (lf 5301723143) (lf 5301723143)) (node (lf 1614019) (lf 9127583764) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 9127460900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875)) (node (node (lf 10805813389) (lf 963883575726948376) (lf 10805813389) (lf 10805813389)) (node (lf 1071978770998018190) (lf 14965932052) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722499121) (lf 8707610877302113878028) (lf 62129722499121) (lf 62129722499121)) (lf 3285391)) (node (node (lf 8486322021408760414342) (lf 8265006128515753967656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103367511432038939215052822) (lf 972882534281707562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 91264834125860) (lf 8255135803) (lf 8255135803)) (lf 131952334995480))) (node (node (node (lf 13221601413) (lf 1008926176385433690) (lf 13221601413) (lf 13221601413)) (node (lf 1499305) (lf 8043744299713359953998) (lf 1499305) (lf 1499305)) (node (lf 106390194929471083827036192) (lf 127558314950736) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178773) (lf 108859436351536) (lf 3178773) (lf 3178773))) (node (node (lf 5570207763) (lf 1116998268757737488) (lf 5570207763) (lf 5570207763)) (node (lf 1035945575865442498) (lf 122610043125848) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063144) (lf 107761266884656) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443)) (node (node (lf 1826977) (lf 1135026961187029016) (lf 1826977) (lf 1826977)) (node (lf 102158438002440724053245970) (lf 122606955348004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 972854491231944716) (lf 7852679219) (lf 7852679219)) (lf 3506553)) (node (node (lf 102816082649227) (lf 9150593959243499175976) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526426882133) (lf 111057050353712) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227553884) (lf 6174408740) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1134996726765027356))) (node (node (node (lf 92368171745412) (lf 116553869885456) (lf 92368171745412) (lf 92368171745412)) (node (lf 16845856939) (lf 9150548947436481200212) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 1062972122102333528) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 1044953867785797680) (lf 3359007) (lf 3359007))) (node (node (lf 14429905047) (lf 1080981565829988368) (lf 14429905047) (lf 14429905047)) (node (lf 1477237858288320580) (lf 882782499154460684) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15772246187) (lf 108860778610758) (lf 15772246187) (lf 15772246187)) (lf 3391829)) (node (node (lf 4362346521) (lf 7896134290838605381660) (lf 4362346521) (lf 4362346521)) (node (lf 48933972369477) (lf 122609640030244) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 8560262104693537964044) (lf 7986667575) (lf 7986667575)) (lf 10939293712)) (node (node (lf 7315169293) (lf 9150449847353957941294) (lf 7315169293) (lf 7315169293)) (node (lf 66526963769369) (lf 14966226992) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105583) (lf 115454895603748) (lf 2105583) (lf 2105583)) (lf 1008901984982138926))) (node (node (node (lf 13624500363) (lf 819747494782369808) (lf 13624500363) (lf 13624500363)) (node (lf 516143) (lf 9298167937122211463254) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 76974941044748) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 8560262135479863541828) (lf 3408175) (lf 3408175))) (node (node (lf 14698127515) (lf 864783491727163416) (lf 14698127515) (lf 14698127515)) (node (lf 15906463885) (lf 1062926485121916940) (lf 15906463885) (lf 15906463885)) (node (lf 7584211023) (lf 127552476577896) (lf 7584211023) (lf 7584211023)) (lf 3293533)) (node (node (lf 1368103) (lf 7084333443002902364200) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 122606686961702) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417176) (lf 5369102356) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 117658683621392)) (node (node (lf 4362477615) (lf 8855301946572114755638) (lf 4362477615) (lf 4362477615)) (node (lf 104576584825607806998102042) (lf 107764958068804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067553) (lf 882798990016774186) (lf 8658067553) (lf 8658067553)) (lf 1135009371618508858)))) (node (node (node (node (lf 1335435) (lf 981901277938794580) (lf 1335435) (lf 1335435)) (node (lf 11289920813158002606098) (lf 8855401031261475225664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778331) (lf 122608835002438) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 945863679390810160) (lf 3260675) (lf 3260675))) (node (node (lf 11745222791) (lf 837769590141796368) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 14966390820) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 91268592304166) (lf 8121032805) (lf 8121032805)) (lf 3440961)) (node (node (lf 778273) (lf 1135020364117164056) (lf 778273) (lf 778273)) (node (lf 5436465169) (lf 122610042732564) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 7305676342096147333132) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3457393)) (node (node (lf 57727112241189) (lf 8265069178910537269288) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804250415303) (lf 1044928579018416170) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 891806189405683748) (lf 16980598971) (lf 16980598971)) (lf 756694358065217564))) (node (node (node (lf 4765048839) (lf 1080987068958376032) (lf 4765048839) (lf 4765048839)) (node (lf 16711606441) (lf 9298122896727891165262) (lf 16711606441) (lf 16711606441)) (node (lf 1153045214564909216) (lf 115455097012306) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375385) (lf 1062960569982206000) (lf 3375385) (lf 3375385))) (node (node (lf 14161240211) (lf 981897974504865808) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489704943750) (lf 129751499767903) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449384) (lf 115457848393776) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342667)) (node (node (lf 1826971) (lf 1117024657037197336) (lf 1826971) (lf 1826971)) (node (lf 133605092925651) (lf 12818202660) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 76973598965772) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 1053937981793255562) (lf 7084369475098456277038) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348761) (lf 115461539381296) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754468946156) (lf 891820483057057828) (lf 140754468946156) (lf 140754468946156)) (lf 963862690173468712))) (node (node (node (lf 1138699) (lf 138546786795536) (lf 1138699) (lf 1138699)) (node (lf 16980123835) (lf 9298140914424935563348) (lf 16980123835) (lf 16980123835)) (node (lf 1990819) (lf 127558314950748) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 129749620588592) (lf 3522847) (lf 3522847))) (node (node (lf 10330573015638421454868) (lf 1135026961187029008) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12175328519692063694914) (lf 1004413776973873164) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389533805) (lf 1062958372838277190) (lf 8389533805) (lf 8389533805)) (lf 3424599)) (node (node (lf 6510092321) (lf 8043735265026314502172) (lf 6510092321) (lf 6510092321)) (node (lf 64327672045651) (lf 6376095780) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 8707908114877520871436) (lf 16712130743) (lf 16712130743)) (lf 92369915805712)) (node (node (lf 91277957943850287122169870) (lf 7896161322331974303790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136904298930391) (lf 122609640030258) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056431) (lf 1062968266563715108) (lf 2056431) (lf 2056431)) (lf 864791194952532022))) (node (node (node (lf 1946296333) (lf 954855485616750608) (lf 1946296333) (lf 1946296333)) (node (lf 1564847) (lf 9298167939321234718810) (lf 1564847) (lf 1564847)) (node (lf 129757943210180) (lf 972854494453497868) (lf 129757943210180) (lf 129757943210180)) (node (lf 3162419) (lf 972886377069412422) (lf 3162419) (lf 3162419))) (node (node (lf 1286173) (lf 1116985074618007576) (lf 1286173) (lf 1286173)) (node (lf 129755929673868) (lf 122604942688268) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194343) (lf 76971988123660) (lf 16175194343) (lf 16175194343)) (lf 3440993)) (node (node (lf 56628540153895) (lf 8855220874082240544808) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307530437) (lf 1004421475300212774) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 127550328537108) (lf 16712130777) (lf 16712130777)) (lf 131954482479120)) (node (node (lf 26941189333009) (lf 8855401025763917086774) (lf 26941189333009) (lf 26941189333009)) (node (lf 1126021967331868826) (lf 1044957722250641476) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034753) (lf 972870983906361386) (lf 8658034753) (lf 8658034753)) (lf 981890282822516800))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125838446656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670225) (lf 8855392020763685584954) (lf 3288670225) (lf 3288670225)) (node (lf 68725718605909) (lf 909835982755938374) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 972870983906623530) (lf 17249050865) (lf 17249050865))) (node (node (lf 85771370446980) (lf 1134999473395925008) (lf 85771370446980) (lf 85771370446980)) (node (lf 11806492703664705503264) (lf 9298276037806919712880) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638257863) (lf 107761266884628) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1044953867785797712) (lf 3424567) (lf 3424567))) (node (node (lf 10477894764999764770828) (lf 981884780365135896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 100949364644900102929465358) (lf 107764957872148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 76971182948364) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 96218610196615) (lf 9150404808059149271080) (lf 96218610196615) (lf 96218610196615)) (node (lf 14497259716) (lf 105014769352746) (lf 14497259716) (lf 14497259716)) (node (lf 1153058410315186392) (lf 107758314094612) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 105564055535640))) (node (node (node (lf 2483134469) (lf 1008923975214694486) (lf 2483134469) (lf 2483134469)) (node (lf 65424633258007) (lf 9150666030031676768320) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 1044946171204460618) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 107759924707376) (lf 3293453) (lf 3293453))) (node (node (lf 10035244966473436872716) (lf 927843783054671888) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1026937276495052932) (lf 107761267105860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 882798994580340778) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)) (node (node (lf 516119) (lf 1117009263874179096) (lf 516119) (lf 516119)) (node (lf 6510223377) (lf 129749620613140) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731837160) (lf 765688910251900940) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3277173)) (node (node (lf 15637749897) (lf 8265105207707556298792) (lf 15637749897) (lf 15637749897)) (node (lf 8191327264458147414166) (lf 122606955954218) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 3355836452) (lf 16846119099) (lf 16846119099)) (lf 954852741669879836))) (node (node (node (lf 11208351879) (lf 1135039058432458864) (lf 11208351879) (lf 11208351879)) (node (lf 136352328237224) (lf 9150593980134220103758) (lf 136352328237224) (lf 136352328237224)) (node (lf 1990885) (lf 115456506323026) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 129749620490288) (lf 3522841) (lf 3522841))) (node (node (lf 10182981046450943836164) (lf 981901273039798288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7047094343) (lf 860280996711710732) (lf 7047094343) (lf 7047094343)) (node (lf 7181262891) (lf 9127755824) (lf 7181262891) (lf 7181262891)) (lf 3539279)) (node (node (lf 8191210140627507527822) (lf 9150341751067296202780) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056162730178) (lf 108864469516324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 8707745985290935238668) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3359103)) (node (node (lf 7315267627) (lf 8264979110216524578862) (lf 7315267627) (lf 7315267627)) (node (lf 66526963769429) (lf 14966030384) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007735) (lf 107759924707364) (lf 1007735) (lf 1007735)) (lf 837765199141748782))) (node (node (node (lf 5033517067) (lf 954848888546885648) (lf 5033517067) (lf 5033517067)) (node (lf 2072769) (lf 9298239993616737894484) (lf 2072769) (lf 2072769)) (node (lf 7047258181) (lf 1062977062656868447) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 7969885260326791331908) (lf 3326245) (lf 3326245))) (node (node (lf 1946378259) (lf 1135039055815114768) (lf 1946378259) (lf 1946378259)) (node (lf 15772278987) (lf 972882532268441612) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 127552476479568) (lf 16980484331) (lf 16980484331)) (lf 3440987)) (node (node (lf 303139) (lf 8265123215508996046876) (lf 303139) (lf 303139)) (node (lf 51133264076869) (lf 129749620613156) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 118753161674772) (lf 16577650871) (lf 16577650871)) (lf 102258473984016)) (node (node (lf 131403384971407) (lf 9298113871936450363438) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354476007636) (lf 891820484734795844) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023615) (lf 127551134302244) (lf 2023615) (lf 2023615)) (lf 864793393975787578)))) (node (node (node (node (lf 1335429) (lf 981897979403911246) (lf 1335429) (lf 1335429)) (node (lf 7583703057) (lf 8043708263219759530048) (lf 7583703057) (lf 7583703057)) (node (lf 53332555767837) (lf 1004421477447696454) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018081) (lf 8707908131370195288106) (lf 17249018081) (lf 17249018081))) (node (node (lf 3154239499) (lf 954858784151683088) (lf 3154239499) (lf 3154239499)) (node (lf 581699) (lf 12818571356) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9127198756) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 10478164980977407000588) (lf 1116998268757737496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1071978770998051014) (lf 111057050353684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 1062926485121433612) (lf 1974385) (lf 1974385)) (lf 3178861)) (node (node (lf 6715398561535624495238) (lf 7600923341861002149928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 65426781003847) (lf 1004413778987139114) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 115456506216468) (lf 8389615675) (lf 8389615675)) (lf 117660831105048))) (node (node (node (lf 4630814725) (lf 1117010368419266646) (lf 4630814725) (lf 4630814725)) (node (lf 16577388711) (lf 8265096221399022469198) (lf 16577388711) (lf 16577388711)) (node (lf 106389051217826615441096736) (lf 111058459811914) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3457297) (lf 108857825738800) (lf 3457297) (lf 3457297))) (node (node (lf 10035389090458612408332) (lf 981890277923356688) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 127008023109831) (lf 14966390864) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 1044928581165973546) (lf 136904835899561) (lf 136904835899561)) (lf 3375433)) (node (node (lf 1319063) (lf 1135024762163740696) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 14966226964) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 909804095509233676) (lf 140753663525096) (lf 140753663525096)) (lf 3424633)) (node (node (lf 7181033515) (lf 8855419032465845207080) (lf 7181033515) (lf 7181033515)) (node (lf 1777753) (lf 107758515421232) (lf 1777753) (lf 1777753)) (node (lf 70926889558125) (lf 5369102372) (lf 70926889558125) (lf 70926889558125)) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 95660598820880) (lf 13356032135) (lf 13356032135)) (node (lf 11585104751532957909018) (lf 9298276019115222040654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990887) (lf 1044957723592818776) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1062964968028782640) (lf 3473693) (lf 3473693))) (node (node (lf 5838921751) (lf 1135023662652096528) (lf 5838921751) (lf 5838921751)) (node (lf 7047159877) (lf 122604942131212) (lf 7047159877) (lf 7047159877)) (node (lf 15906726059) (lf 1044942874817134660) (lf 15906726059) (lf 15906726059)) (lf 3277139)) (node (node (lf 4362346525) (lf 7822284264148849655836) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 12818448420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 945832893736435724) (lf 2023543) (lf 2023543)) (lf 3473791)) (node (node (lf 3288637453) (lf 8043645202929371578414) (lf 3288637453) (lf 3288637453)) (node (lf 66526426865689) (lf 129757338239024) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457138689183988937637950) (lf 118753162035236) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 954858789453594670))) (node (node (node (lf 13624254603) (lf 1116978477548142608) (lf 13624254603) (lf 13624254603)) (node (lf 532543) (lf 9298140915524447191126) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 129750157590623) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 107759924805700) (lf 3391789) (lf 3391789))) (node (node (lf 10537361555) (lf 1008892084880637976) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 1044912086343999500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 1044953869933412440) (lf 16980484325) (lf 16980484325)) (lf 3195229)) (node (node (lf 1400995) (lf 9298167905236374257692) (lf 1400995) (lf 1400995)) (node (lf 48933972254741) (lf 14966226980) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 3355836436) (lf 66528306077785) (lf 66528306077785)) (lf 107215269134352)) (node (node (lf 1071961176664227982) (lf 9298167915131978907694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398212635) (lf 945863680263340100) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 91264834207782) (lf 2105473) (lf 2105473)) (lf 1008908582051905594)))) (node (node (node (node (lf 1335431) (lf 1117005968225271886) (lf 1335431) (lf 1335431)) (node (lf 62126769446929) (lf 8043735284817523802176) (lf 62126769446929) (lf 62126769446929)) (node (lf 12839366271999406669852) (lf 1044957722384859206) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17248821441) (lf 129749620244528) (lf 17248821441) (lf 17248821441))) (node (node (lf 5301985295) (lf 1080959575597105168) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 14966390804) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 118756383326244) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 87971467575436) (lf 981897974504865816) (lf 87971467575436) (lf 87971467575436)) (node (lf 8781650092016033906830) (lf 115455096930324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 765688905688498188) (lf 62129454063665) (lf 62129454063665)) (lf 3375473)) (node (node (lf 8486322024707295297670) (lf 8855301938875533361192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441748167) (lf 93464864456746) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599027) (lf 93461709930532) (lf 16980599027) (lf 16980599027)) (lf 136350381572120))) (node (node (node (lf 107761535877253) (lf 1080983768276009050) (lf 107761535877253) (lf 107761535877253)) (node (lf 2039991) (lf 8265105228598277226574) (lf 2039991) (lf 2039991)) (node (lf 140752589668568) (lf 129757338239056) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277077) (lf 111056043720752) (lf 3277077) (lf 3277077))) (node (node (lf 3422773267) (lf 1135012667535654928) (lf 3422773267) (lf 3422773267)) (node (lf 963883583311200390) (lf 9127583836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 108860778528816) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244363)) (node (node (lf 1269911) (lf 1080987063388209176) (lf 1269911) (lf 1269911)) (node (lf 102158438020455122562727954) (lf 4228251684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 76971988353036) (lf 8255332403) (lf 8255332403)) (lf 3539321)) (node (node (lf 129205167055019) (lf 9150666016837537234984) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106603545) (lf 12818448432) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025498824900700) (lf 127550328537124) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 819747502097350696))) (node (node (node (lf 92368171745412) (lf 123151744958480) (lf 92368171745412) (lf 92368171745412)) (node (lf 1126004372998013082) (lf 8265123246295321624660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 118755041206360) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 1062968266563715120) (lf 3408159) (lf 3408159))) (node (node (lf 963870385950048390) (lf 1008926169741606928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1477237858288402502) (lf 891789698409218060) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 9224444023324234301610) (lf 945864782526431302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424597)) (node (node (lf 6509830169) (lf 8043708243428550230044) (lf 6509830169) (lf 6509830169)) (node (lf 64327403610195) (lf 118760074313764) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 8707836057283482812428) (lf 16712130803) (lf 16712130803)) (lf 10938941456)) (node (node (lf 1351139265060618252) (lf 9298023799943902789678) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8120901657) (lf 107764957872178) (lf 8120901657) (lf 8120901657)) (node (lf 2105567) (lf 115456506216484) (lf 2105567) (lf 2105567)) (lf 1080959579020197934))) (node (node (node (lf 7453250302387237781643) (lf 837761893560287248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581247) (lf 9298239994716249522262) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 765688911594078220) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 972885279436898372) (lf 3457327) (lf 3457327))) (node (node (lf 12550627475) (lf 963862685005709336) (lf 12550627475) (lf 12550627475)) (node (lf 15906414733) (lf 1062972117002059788) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 76969035333644) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 30239724216359) (lf 7600842277067709333544) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045589) (lf 122606686978086) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199448) (lf 115454224236564) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 119857706909712)) (node (node (lf 3288719377) (lf 9150449851752004452406) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855819) (lf 107758515617860) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 909820588183650346) (lf 8658067521) (lf 8658067521)) (lf 927847087293972544)))) (node (node (node (node (lf 1597579) (lf 1008922875703066708) (lf 1597579) (lf 1597579)) (node (lf 11289920815357025861650) (lf 9150566950839874437184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778327) (lf 122609103142986) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 972885277557686320) (lf 3285391) (lf 3285391))) (node (node (lf 13892706439) (lf 864791188308672528) (lf 13892706439) (lf 13892706439)) (node (lf 11953940565910645915652) (lf 122606687682598) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 91268592566310) (lf 8121098345) (lf 8121098345)) (lf 3473729)) (node (node (lf 221207) (lf 963886874261880856) (lf 221207) (lf 221207)) (node (lf 62128917192783) (lf 12818546708) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 765688907835981836) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3482023)) (node (node (lf 57727649128487) (lf 8855364989270316662824) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311441649815) (lf 1044957720505810986) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 93463857414180) (lf 16846315739) (lf 16846315739)) (lf 783715955829489692))) (node (node (node (lf 9597689991) (lf 1117015863829921888) (lf 9597689991) (lf 9597689991)) (node (lf 1581225) (lf 8265123242996786741326) (lf 1581225) (lf 1581225)) (node (lf 942187) (lf 1044950569250971730) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 115454224498736) (lf 3408153) (lf 3408153))) (node (node (lf 115459056910483) (lf 1008919572671741968) (lf 115459056910483) (lf 115459056910483)) (node (lf 5436399685) (lf 9127755871) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 118756383326256) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 1237135) (lf 1135039055815114776) (lf 1237135) (lf 1237135)) (node (lf 118211795902611) (lf 14965686308) (lf 118211795902611) (lf 118211795902611)) (node (lf 137455464243410) (lf 1062926485121548300) (lf 137455464243410) (lf 137455464243410)) (lf 3416479)) (node (node (lf 1053944578863022218) (lf 7822239238048180518958) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120901719) (lf 118760074313776) (lf 8120901719) (lf 8120901719)) (node (lf 1056891) (lf 107757508788260) (lf 1056891) (lf 1056891)) (lf 981877088682983464))) (node (node (node (lf 1006739467) (lf 756690501989793808) (lf 1006739467) (lf 1006739467)) (node (lf 1532061) (lf 8855446078252865290324) (lf 1532061) (lf 1532061)) (node (lf 8929278100447367282850) (lf 129749620613212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7785381936) (lf 3178789) (lf 3178789))) (node (node (lf 10330573015638421454868) (lf 1080987063388209168) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12175256455500754599946) (lf 76972189941772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389501029) (lf 108860778905670) (lf 8389501029) (lf 8389501029)) (lf 3473751)) (node (node (lf 15100813469) (lf 8265096193911231774748) (lf 15100813469) (lf 15100813469)) (node (lf 51132995624981) (lf 14966030372) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1062926485658894348) (lf 16577880279) (lf 16577880279)) (lf 92363473354768)) (node (node (lf 91277957943850287122137102) (lf 8043735274921919152174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136904298930389) (lf 122610042732594) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056415) (lf 118755041148964) (lf 2056415) (lf 2056415)) (lf 927841589735833654))) (node (node (node (lf 1946263557) (lf 963862685005709328) (lf 1946263557) (lf 1946263557)) (node (lf 1581121) (lf 9150666044325327929434) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 76974941503500) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 108859436433478) (lf 3195187) (lf 3195187))) (node (node (lf 15944730714125) (lf 864786790262095896) (lf 15944730714125) (lf 15944730714125)) (node (lf 15839346828) (lf 12818087956) (lf 15839346828) (lf 15839346828)) (node (lf 16175194319) (lf 765688905285795852) (lf 16175194319) (lf 16175194319)) (lf 3473761)) (node (node (lf 56628540203047) (lf 9150368779262130241576) (lf 56628540203047) (lf 56628540203047)) (node (lf 118761551708356) (lf 1044957720237375526) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303956185305) (lf 129749620228116) (lf 141303956185305) (lf 141303956185305)) (lf 136350381572112)) (node (node (lf 35737416622097) (lf 8265123229802647207990) (lf 35737416622097) (lf 35737416622097)) (node (lf 1126021967331803290) (lf 1062957271447494724) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8657969249) (lf 93464662769706) (lf 8657969249) (lf 8657969249)) (lf 1008911880586788928))))))
set_option maxRecDepth 524288 in
private def p23633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78613a81e082e7059c0b9421f82d6087a352c26f1d1d0a0e1378282850309bc140429f851a0a7a19ac29306690cc6149833086730a4c19c433385260cca1f9c41d07e50c1e21083068cb31a9432c46a38d4a1a8a34ac6a50d2919ee352867a8c8f1a9432346338d4a18ca095c7030255194638186508d8b1c0c36246978e061ba2318c7030c6119163818644800f1a5c00346678d2e199a341c6970d05188637b86208deb1bdc37a46278dee189a368c6f70da11c7638f871c8d871c7c36146b38e3e1aca33bc71f0ced19c638f86708daf1cc436b46dd8e621b72358c7310d611c9e39f873c8dab1cfc36a468d8e7e1a32337c73f0cdd1c263a487088c4b1d2431246e58e921b9236cc7490db11afe3a486be8d171d2434546858e921a1238ac7150e4d1bce38a86f28de31cac37846b78e561ada364c73b0d911c1e39c87068c331ce430c46cb8e721b2a2e7c74f0b9d1d2e3a985ce8e8f1d2c2e7470d8ea2173a385c74d0b9d1c263a385ce88831c2422047078e0e110232ec70d0881196e38584408257196c09546598cba04aa32ac6590255189632a812a800f189400346218c42001a30ec61d000d186e30d80068c331864003424f84e2093a128c27104a10fd620e83f487e310741f84393883e0e4a1c8c41f07210e5620f83948613108418442df85220b7a170c29105c10b7614882dc866f0a4c19b4431883610c2217c41b085d0d9e1b783669b1705746c542a7852a0a9a758c4251d613c360b68f0c9de3056c77842878c060a1a765c28d1d953cbe0af8eac9dcb10947724eb584fa3ad20f5c27d03d507c613e81f0837305bc0dc41bd82de06f20ddc16f03750fe621283f885df0a64177431188520c42187c429061d0c562148314846309ec118434785360d1a12bc27904ad06560b68194832305b40c8419782da065a0dfc16f037d0d3e14d834e86930a6c1a4418f82da063a15dc29705750eb621383ac8757109c1d543a9884e0ea20e0c16f03810af614b82bc85730a5c15c42b5852e0ad215bc297056d0d3614d834c874b109c1d243a7884e0e9a74cc4ff1d310ff621283fc87f710941fd43ff884a0ffa21cc423087110de21184368877108c21d4f1f852e3c7a785c29b1e153c0e0b78f028a5f05b42974f2d8a0214b273dc0b3043a39ec0634f2b81be3ca637e86418e621902793c1e9013a014232bc65702551b8638186e08d0f1cc43434f258a02149a791c6ab0e513c8631c872889c7138c274845e9e3f013c24982bc9ce3027404c80209b17106c30184309b0b081c10488b286af36141ab837106da360a6c2cd8b06ca0d846c24d8b9b160de47384f1d88ee12e278dc5fb078e103c6c481510e0a042c329c6a50ca53c4e0ae8f12886b106c21a42a780660a9a78cc48909710ed61e783c7076a24aa73bc4fd09f6117a739c6fd0e5f1cc43974d8988360544207843086b3362473b83591ce53c5e2e985db0b793c567138d8106c63942789c41b0c0610c477182849e23010c0284f0f802a0142786c04303293c2e2128427068d3c26248848d0bd908760b5821c86970a6c1a54f07852e121c15c4f0582da12240c841df8116077a781c4d500ea06fa0f7c27d03dd23a6284850508bd21be46d886f081623a2780c0291dff11b414f46ab8dee1aaa31cc6f70c7118ee34b863a9dfb057c2ef85d108753a6e2498e9a9df70f1c21846178c2e10ea77cc4f704ea080c04581dc8e331cf439f87189def17d41434ef589ee137428e4ef38bee0a0a778c41b0bfe0cac2194e7b8cfa18d2302c5970c0a17b221ec617087916062bd85810bd919f639c867c887b108c0b0843c9b8f371c239846f1cf5371e6e2846b1b8d08a61398228850f09bc1434eef852e012405082bc9ddb1a64339c7490ce53bae37d864b8e7e192a753cea70d7d165e2cc859708bd064e0b681929d3705b474d4ee9824202aa773c0eb07e50c4e21480a106253b962cf834107f93b8e35087018e061c02143c15d050d3b8613c85a509f617b276fc3790166031a76ec46902e53b6e280852a9db316742f64ed789c210fc2a54ed58db21d2431e4ed38b620ddc2a54ed184a6051a388c72b0e213b3e08a80868c3f187c393854a9d9b004c00580529d9711c40168379053d3b2629185210bd93b1e1b280b5018d3b160a8812b086219543a486f89d87031c760c6630c6f1c5431b4ebf819a154475ec0e11d7715d475cc6450e061cd275bc4ff0a553ad628081ee9d6709cc0658553045615d434287490e593ac62cd83fc9d5f3abc0e881cf19013abe63a81d31935016e036808680b3016c00480589d5b108c21e4eab8af215fc2f6452f89120694116804b032914a629485d50a5d0c4e285831283db09f40f643178852142c18b4ea988520c4a753c7490e2d1ad639c86b48d9f187c36746818c3e1a0235dc6b50e721c3a335c73b0cd507a613e81e88c47188c35d46698e7219a2752c295054d3a8e37f862f8e3e18ba750c0d101a6008274fc08b03fe02b274ec52b08ee14b274dc04f03293a6621282e506250a1613782849d2f01f40534e959a4a345c0ea8e029a4b07440e781c31a493a4e6808db9039a365a6f4cddd1b66074c6844d119bd236ec0e98d109b1b07540e88d3c87630f241e383b112590d9e1aa83671b1931ce7488c83004e31ca748c025005631d2747c15d0505) (q (ReplayFast.packedGroup 6 0x41c602282baa0df1aac14f506d8ade0dc42a44b7181fa16a41364b318ad6091a562cb3116e22cc4835906915892dce17b811696e32dc40e18b72a0d709e413e9064a0d309e413e8faca0cf11e4752506580da06e2760c02b018a3b040b95063872e418624382ba97031c543314ac597020754562505f8a6a152282ec479054d40fe1e1903e84e309c42c78708a0b71a1434c50598c02056410b8f58a0af05bc0b681eaa0ab163c2da505382623aa2828c4d90a553f1e04b8fc69ff3056c0468ff90869413e07d85a707f93fc62fa8ff081c7055c19380e2a09b183c797504b8c1210ea30bc1610c2d41262fa840308653f460ad83211fa1411e0ad83270869411612d8f94a08706b47d850418822043281fc0cd0aa20e4a81ec68d0e8d40ee333865ca07302ec0105037864a2a027a9c15101d610147a98430a06b032c1eb80e0a067032c2a9822aa06340c40ea81d31b6d40c669c81d11a1940be6f28e61039e3572816d02b127224ae1df892aa0570f041eb8a72878b0f4c1e883c5124d40861e9902091ef0ee447b4de99bd240ac0ea81d11a6940ae72b81cf1aad40a626e85b6a04f03541d64f9982ae3e62478c40311e13dce2c68f72a0430f441dc892c817b032c81040bb817a02ec0a350258066015a6f0c1d31bc1408e19d83a4a04317ec0ab83d51f31407e30a8eda949709e407981469187230c18e83291495230e472831b1185407620683c91e25406e0c281f09fb306f42818fd89eaf057434c8f56a033142c0508314a02f072459c4f7b835a3dea808c25120220a1280ac1ad0b2a03b47ab901384a24046346869aa01f01b4338c4cf037919b627b81ad03ae19b433886730d3e077408d8f5a9ddb3bb40ee500d835a075c33686710ce61a7c0ee85c305093bc677888e1063a291a778c3270632230a25ec5951de112ee25d844309793ba60a686310ca23ba2805c08d029a0c84751cfb31d4602aa804c09d031607ba06cc15b083602b4314862f0c4a1bfc06c8434a00f00c4043500586760ea206dc6550c82036a7f4c50b1fd1400e0f4813f0461400626981be9fff16342da4ffd81c219143444ffb9de6014a7fcc3071fef1b0c37f40ef81de045a7f9c40d02ae3fca7fac0d507553a5e2068e969fe70f247f8c4311dea16ca7f7c34f07093dce2fa8f729fdb39c40f742ed85da0cec2ed83fc9fd70a6c14c83fa9fd302840f74ef1835a3be4778825085db0cec1fd83a905da3a827f3c3131e063ce27f2c2e51fc93b762f9814d09ba01f476e4f9f9f3e1b027f2c5d10baa3f8e1ff8fe182723aa277dc65302193bc634686749d2f1374107832b0bea3bc477d86ff0b923a5a7efc13907fd3f76249804f05753ce60508f389fb7190434e82849fb313547544f658b363d927a7c15d1e9d3f5e06081089fab0a140868fd38ca21a827e8c08d01553f3e3048f6c9f9b13fc7d340f181de03c401040f781ee051a794c0cb01c1038e21a8f2901c53f0e27b808b0df21bfc339862f0e3a3be47e180aa9f971afc1834fc98abe17b27e3c4f9060d3f1627c81dc9f87073428e4fc18d423efe38084349f7b01140294fbb811613dc76e4fb98bee0a127dbc6b105ad3ed604581ff01553ece20885f508653ec6074858f04a13ebe309843a9f5b133c0dd4d1f839e347a7d5c6131ed93ea62fb8fa49f4f18542964fa5850a16d4393869a9f471acc37f4f518c0e3d427d0c1ad04a10d0e1a180209f3f1b741ca4f9d81ea3d927cdc15b07a63e6621a8f2901c13bee2ff8efb1de13e5e03e8f908e8b18043a24f9583d207bc28281be9f270f4c0578ea308693e46107808b035a02ac77c8f8f8ce618a27c6c2831f173d040704f89812e0c227c3c2ab0aaa033c1ca4f858656085c7a74f4b89ea3d2a7c1cd071a3e070c6984f8183fe022c7acc2851eb202aa7bfc4f704021d167ae87230a39194e32987449efb075468f4f7b81da16541284f799a42075470643f381da0fca7bbc1bb03723c0c272808305fd3dd617a8ea89ee73bec2194ee99dd204327b8c48903253dbe7ac82849edb057c21d4f6b890e0c3a7a1cf4301b93da607a83fe9ecf03ac205858d07e53d9617283fe9e7f163c3a684f7035a1c5c339868b1e7e07727b1c0fb0b4e0ffa7b0c0c102153d7e2f183aa9ebb053c7adc60105093d6631886a09eaf180c1424f55820a35f27a9ceeb02193d462768eb69e9f180c1428f4d9dc610ca7a5c08d060d3d2638e851e8d4b180c3524f4789ea0aac1844f458b7e0a12391c6a30e453d0e325863e9e8319143504f3f8242094279ecef300a93cee28081ec9e73142c0f64f3787b20aea79ac479090e12e2799c62f0c9d3cc636786a88c3b1c5430e47198e3216d277fc4311df716d477ac7270df53bce01f8041028d1886310865a9dcf11dc25a4edf82561c3276ec0ab0a3a18cc3914ed380260142220c71508813b3e27f85249d8b02340564ebf8bea10442184e9f86c235c274bc71d0a393a3e28081ea9b0b16cc23585b48ea7106c762475187863afa1acc35706b11d3e2fd8efa8e9b17cc77a474988d63b4a39fc14d1d2d1cf61028d8483bf09d40ef46178846185a39dc26f1de51ce61468efe8e631854295472b883a3b9a38fc1671db91c0e0188ece8def00b476f41dd84ea0772171c29105c51ba60ac8e9e8867106c219422b84e608aa0c1c1690305) (ReplayFast.packedGroup 6 0x303a31dc1a31e21030e2138429170a3c7c60e40b98846109c1f2409188f63a9201ec4cf09e100ee1f580b8807331b42f485df0bae108c212803b17fa00e401e8c4f18ba02441be8c41186a0bcc17b8c2918d216f429283eb0b6240dc53e4091927600f601c803b17fa31b42ef85d70846109c04882f7007902461e080c2807300ec5fe80c3157618ec62783c118da00ec5fe809115e22aec31d8c4f0bae00e461485df0846109c178803d98ba30d463485bd085a16c453a403998ba01845b88c17051e00cc5f18b2502d602cc0128105018e18d430c8039007a2dfc0d180508c772dc460b8af10846109c09a813d084a10a41f0837d18ba31045928117020a18ec61483eb12ae0aac4b2463b96ca0bc45cf81cd18d102466368423084e0d445928371163d00ee6368b8b007600b4592403b98da11c414f86a90e2a00ec299854918da00ec0488b24820339cc2ba40918846109c061856b0a6611c414f86a70d9602d419a83c3167900ee0488c6d08e20a7c35487150d4e19f435680c3152210645f18b250a6a18ec238828d0dee02cc2a58549029603ac477821f043a102c1f880cb0dce1bac34386950cb240cc01d8fb0812331b4238829f0d521c54356863b0d4e19f414680c315222e345f1816b0a6a317459286f7016615240a58101043a0244208854a8123108c2138419084a10a45348a3f019e40fc04886dd0ca92e8629a854a971b31b4238829f0d4e1b2c2998337016a2c925c5c37916492e261a48f0b001a111c7524b71884e10a45684a63863e296252ec37d054d258e211842512c629742028a6296cb10942148b4780ea13541774539805a14e47654b318026021a49dcc4f012b108c21383e08123024404a861881872c946368c5d0846109449d88ed01fa0ddc1328be316ca02cc29a802b08e6030c31a86370c7219f43318729043a05cc2a4822103322cc25a0c427084a10a415a82b7089a004c177493b98ba16a45f18c6d164a2d94059853506ee11cc01580c5126b3c842a548ed91da24ec4988411126924ee202840b12752cf61f28c4e8a7314e43564b2b812e3f1258fc3e1189d2c1e04b84f91dd92c0e2f485d70a592be67a4869e95a715ac211842707aa40aa568c045056d2b1e2fa85b6958303342fe8f8b05092a9632080e092bb100c4ae48f18bee16347d248ef8a6e163c10f474f883610342a2874f1ce615c2476c8ed11e223ba550c6071db127c612481be830700f40c149c5839232c23e8c43f066d18861f386210c1a17b2310c3e70ab60f8230dc66b0c3514e631d80c487130cd42a483890ad60f8a0edc567204d06ce33286ab005e06c623a829e80c7018c0d8835103662b445608af90a6a02cc5628ba10a7106ce03181b303620d440ed83870c422cf45f08b9115491886835862116822e92310c0b320d62b1429a8539033606745e48b911541076e83589f1160506ce0d8835100c62f5c58380b3158a300429a8b8d0a7106c60ed8b0700c606c4600837717e906c65698ac717ae2b4c58f906b171602cc13c827d138a086c600847304fa1f4413c89c500562b1429c81b303621882563d06b17162b1c5624539805611cc29c8172963f41ac5c58ac504f609f456389be83b7018c0ed8ac1163e11d40178ac5168e2e840b9462182d205ec0be8620963f0de457c41db83b62c7c1ba8b2a963f076c5b88b1e96570dcc5954b7186f2318a5b5c14f1fa9076e83581db160641ac5c480b308ea00bc5628ba50a6a14e40b9819b170d14e613c82770cca198c31c8715018e2dc42a541db8a722cf45f08aa517522b1413e819b03b6069c4bc453993e214e45a0c1c317a114e60598475005e0a34562816904f209f429a8b4702e614e40bd817d02ee27140d881b30c4127c60e18b048a7309e413d827d13e206b44df40b9817214e419b4b3d859a2f6a39bc6a30e6d1a0e38a87128cbb087c341865c95ff17f4142406396822cf45db827904ee2bfc5b580b3005a14d483787290c72031c07e806304d941be238802d04f209dc2a585a904da03f480ac0c70c6e1aa414f406396d614d4238802d0b52152c8378728807705a4031803b000d2ede57f837916d52ec61f58336975b152479080c69743066c5664b4f805e2d3a5c8c1a704f609dc2c28246971b066c5d64b4f82e62d1e8378664958f076c5d642e180c20fac1704ac5958a422c5a7907917222e345c88b4703862b1c5a782cd17592e46562908b168e2e440e18bb6971b0b1c5c64ac7853a2d1c5628ba117622b1a5d0cac521162d1c0e781c9170d2b1e562908b168e2b1c0e58ba097630bdc179908717412e6e5d882c7176d2d3e8478ac517922d1c0e18b4e96c307d480a4b4fa1162e6a4e9c1f70416274a5a3d08f16c22b1483c8b47058e2d3a5d0cac521162e845d68bcb170e0bdc0e48acc97432b1484581cf0386423456382f717412a8655181c31541424621d83e4a11f2b1413d827d034a3c12846c1c31716422e13c827b04fa41d60dd907503713ae675c80dea113085c10189caa10f178413c85eb04f609f4843844d09ae065c00981b8a10f09e413e81d1039606ec5c350858d5a199c38f508397021d22840c7250e913efe7df8688a0f7119483d507f88e605ca83ec421012e04aa83dc53520d91b463688664a0f309ec13e90778926013c0cb5075889a004c0cb5073872e))) (q (ReplayFast.packedGroup 6 0x3736472820b144d144e0d184450886144c84a8ffb1faa0b1c1668dcd008a014c0198dc5a16a37127fdcecd0062426c7fd45138a26274c28590b71faa42c416390311b9942de4be8ffb9d9a17ac2f480310e063fea85ac1d31a05373668281d31b993fe647d89a3079226ca44bc897041e07e410488729ddf3bbc39e820d1ff142ce02c82bca12b42b484a90b100da096c80350b19ba6074c68350ab867e008284ecc97192a0b2c6485093926e24f453283c91505423607d82569917013c0c94c179916067c64c42bda11a427460b90ab034a08fc23c844313a6142c83e8f07057a00248498eaea15711e484e8c1708863bbc44b8289097641f411d8e9b05794236855823f215606a484e908d13a542ae60b909d1dde10f444b850b186a32520e3cddd038e368284ecc950a2a326a84cc5fd046a228c85588589d77154c75d8f289b4b090484e88e49a1f36940e28d0ea12b374c85681d31746341a768c0992129305e84c8ed1213208fc60b50af83a6071c67f4c17a132305c44b850b192a42bc4418241213a230a857c207063a267a82dc5fd02aa416a856cdd3038e367a84ccc171dde274c84c8585092e142c1d78235192a230c85288b3114621642fe90ab8aa642a60aa90a785061cdc2ba50a584160c745095099835242360f2906f9936071c6464c17982e144c768c585047e12ea60bc1f9041e0834445850b11520c6c64a49fd819a032c4fe4937982e24dc1e38924982f0f541e78a5e92fb04e484c81e8912f25f444181f3112d25f60fb820712f90e7e026839f0575274e4e988b303ea225a15ecc171da20af2777d06f0e7a220a15ec50b0bd617a415e8eef00264232495c92b14c1305e2858c169da3142c2f585e9073e30a4009809d1da1428e0528d08a143154c0658edea13f14bc0a34b3180122cc284ec4a31931426e0898086a11b0134768cf951da207a260bcc29056a004c04e8c171f2a094c0f4507d992e32441608c929f6f057484646c19f6e1b02357c6d90d5d416e819905b05053e8e7d18434a08317e482045138a2641f46f247338aea1acc399509984a601cc7ca5097832a07a228bc253037d144e2898516a12b01b40f450938262045402d81e8a11f362c771cee30d4942363018fc10d49422e00d808682030f440808434a10f154c2ba507d8a2a374283cc0451e0d41be1058207132d41b612084baa083154c28c85750e5e1c6a81bc6ff0e3a146228bc5171ba540c602282b8a05f14d4059821ea057142c6145027888a110c813502981660872813c1e50326403600981bc9ff3083c43c4be186522f827fac1f520193eee1018fba9f87083c7e14f9382a63e4a7acc1591eb1151e235854695830efc560474f8be21d3a7b9c4031ee5038e1e980e29fe70c847fc4fd5a06240ba7e2c5f320513ee60a890409f3717d47f94f2982a63ca2336c2010cd93dfe3008f7e9f0305647c04f0d864e3e6a620c1f71e190ed62418c4087630ed41d84b89880a2e227dac02b02e52e061af8b80954309e4550402980520a7a7d9c27520f93e960ac8fb49e8f0c6c7a34f8582b63e123a6c1f90e993e2e0a78fb89e9305447d94f01851a3c025bfc3df20992aae5558b7e9e4308fc1364dbd858e0b346de4f0d83e61d72776c0f304ad3b667ca81b89d87159c7fa4e89890612142f6474f878e1d3a742c553045139fe036806903d939ce19d8dc981ea0ff2676c15f087122f645e8327063a28fa45ec8d7063222f266dc03300a5335e2288449096531b667682c719ad31762cf8c5c98d3336415f8ccc98c704dc097811698bb03d4627c34507f930d661a8c4f063a0ca45224c4f986a22fc18d88de9883132423b845e986b0c9c1928319118130b60d380589853122c15c4c178bd6178c21380d307563006024814697fb0c745084bf599c631f40528cbe94e72fd45398ccb058e333a5faca7319912fb616182cd1b912f8e5f182c3057e3a225f1ce85059a39fa539ca7319ce0b0c66a4a73859a0afc66d478f958a066c551478d8f1a1e3c22f492b8ad640ac495482d8de21b321dbc82d077a20fa1d8c3b112720ec41db8a7297c302345edc6a117b318c405645038a06117a5ebc2e5176f3f9421d812d02620ffc2ee8ea8976308347ae4ba5811a0c8c27a8308974701b40df4b9f8baa17742de4b8d8bd2175c2954b8981d62e225c5c15102152e260a8810c970b1c143518286843b14d410e4b81816a2ec25bdc0b501662f725bac02b1d8605ca5b8c5fb1ea51f465188a5f0642232a170c3eb0fa20b82555c0b9058e2dea05cc0b9153d19560048ea4818707445ba40b9818619545b880b88cab14d455540b9892e23bc5a580c300562de42328bb3034205cc331871520da195431d80b917d215ac1bc854896fb128c2a44b7786ca15224f8c67d02d61c1c10f84bf13e12aae2138429155518ee019863a967b2e040b940c580560312388c71109c12aae5ec8f1f16ed2a7e213842915563c7c54f4b2583463c3258fc2f716892b7603681bc95972b2c5b28adc962b30b41f58c4495e32a1418c8a4c927724ec5f64abb839a2cd22a3c5b10a8d2a5e0ea81c917452a4626781be92770b0c1668c0916e22aba477c039162a0b1c5868b71152d1bde213842506fa2e22375c00d1d491b9e323874a8d2b18f436c839487df0fbc1f68ede8cab109c2148b7d1e3e) (q (ReplayFast.packedGroup 6 0x3e6e4ea85451395195e82180e90cad39e670581c31ba5195e34686569cd30b6c17c461b8556155430d4df1838607447064ca38342066c651458b8b1605fc32e4d9586fa0eb25f1cbe31cf20b1c734419f833e37440cd8df09a4b03a4850419f8342067c6ca475381d2032c3a945139a4a144a3a7c1570e9e15142e38f9aa0db22c4822c1f51129410642781f510a52006060810e80f7200403d84ad10f13ae675c85708b6f043c32985b6a05718c43494da587aa17ec21a487989d614a2400c07b0a022004439cda510e608140f9888a90e7369443981f510f13696103820b03ee25d2400c059100236940f9807b0a0213fc44684eb204e0c6430b8894a04f33a40e88c949b4b2004426807b09fe21ec12088850c2e220418c80bd046621d2400c07b04ca13fc28081f7040e23cc4bb894102a60c74046807d015218bc37f850104ca250413388011e92185c4bd40d581aa08c20b0c161209520064c081f7110d0af66d289b280f7200415e807b10b32164103823f11f53ff611f8f9f8412083c4264f95864a0f445114ed19da23e527ccc9b9040e239a552c0cb15493ace10380bd1145369610388de9a93083c43d4d03841241b263dceeb086128462fd89b6857b01ec11f807b1422058440082bd08ee175427988970a163ab427783af0482016412c86e7133f26dc10388e48dcf08cc63d8207133e26e44c2898b084217c41398f290aa6163c3734c7b8466220c45188e71b4a128c2f8819b1d6527f60e28d02900301ec15e84d90baa13cc40088970a1627f450881611d5a0ebc104820f10f621d418d8a2304822212511c49f2081284640088970a16016403d82bd08f611dc2218c3514e6325485b902b0572079c0048013208a016c0e78c7a93fb08cc03d49f7808a0c42402c325217d14661928518900308fc03d46958bea1034218407b80f63bba1cac12d07f901ee03d8395055b0ab4486461b9f3e0c22156c20b10b101ee121839500f60f5c6e6423d87ae0f34532407b80f6082c1ca8dcd1f1a032c11a88a280f70e5415e84770baa178c03d83af07ae161c513407b872a0af423b85d50bc627dc4e988b30a16284c03d8dcd047a161c1ee89f513fa1a5450e407b93a6142c50988b3214a07640cc84f3046a0196459808d0842054c402880113ea352413980cb1e5218f432186850d7e18943178e85060e0c2405b806501520ab40c1807b0c3527de1ca90c1057a11ec23b84431442055c4e988b30a1642948188a13011a28440e780a90c5e1bfc4fb904694232fb46e849f78bea13bc51446959e520aac2aa8694921703348618ed501c11c6e208908e872b0e54777451982ae3ff21cac20d13a6142c48582bd08ee17542f18519047a161c1ee83af041e22a4429889f072a22b236fc1cf1a9514664e982bd0a321b0e10788528a33142c26c84f3041e42bc45485f9093e0f5c18d85190e361cbc85c464781a20d321cac0cb055615541ca86df0dc61b0c3238f47023603824f9c5d50875242e0fc820d12160c944e8831b0a162842485c2bd041a27dc121890b09b213cc511849f07ae08d44f949f7857a090c2ff820d09b213cc4fb890f093e0f4428c871b0e5e15d42a98235120527de2ff820d09b2409c1e989f71f3139be5f18e6e97db2fb46df50c1a1823bba861c3d7019a430a864cce703423252863c0cb1d094316451820b13e93d363018f4d0d493efe2fd8fbe9a9322cc4fa890d019640cc0a98d48a1870aac2a883949f7f055c7df44418882152a85fc49f217d3efe81983d51f7d430615e847708f6274c0d481870a1630a453950bd893e0f5c85e50bf87a23ff281bc02f053d280e2a98235140527ce511904113e527de0658235093e27da813c15709e60c941e98ffd8bfe40dc21a44af8aa6032c75e447d87ce0cec1f242bd857a12bc222847d0a16349481389d29a930f5c7fe447d857a11f42578445088614340e88d25039e079422190bf08f2351c6a68eaf20620afc6a450bf88863f540d490311a920b1c6a650bd8bf23aca85dc02f02e5426600a8052895f11f411f84ae9ff70f4c82344af88fa0af485d8ffb038607444e9850b19d242944598859217a06a424b84af1b9a0f5c84c50bd83ca32c285dc9d3057a0744106820f1ff6142c454831b19d142e62ba8553212f08d444f41838902060a813c25903753a0e155849f1d053bee0758efb1ffd3b8e6788cdd05823342088c5850975043e0878119022134562c28eac8e1716343854af39dc63d2223ec2bd08fa2bcc0cd81d11a4a073c8138d14a07b0f647974d3f823e042a579d0b9112e142c77784f3048208cc12c826715e6267c4a289b9136e26144c581c3084217c47d882730aa640f2579c4f3212e07440e18d25039e083c8368af515e6409c69f888710ee21d42fc8d15044a3ec481ec58f207942e61328eeea12b0f6421e447d9dde08cc44b9095006a090425d847ca12f0824107885ea12b11142218265212a021c0098099212d42de221902b088a110c28682b9013a07a2815cc8b009e40aa85ac20d041e22aa857c20d041e22d27c6c5fd1f1941b6442820f136d274e4e9820d041e07e44454d0f8096065248fc3bf0796247a289d0af1a1d0af685a82bd0a26069c83650b5857a144c0d38eee9f1b05547c650b384860f9a84dc06b2135144e15e8513216542565d1825b00b5) (ReplayFast.packedGroup 6 0x27244eb85f107aa435437c86fb0c963fcc16d842110e61774220894904be270c1388553046a26f2220c07d1f723d4c07283ff139d039e03280e7154a274a1bdc37b1132082c4ea437b83ee07d445a40e780ca039c104c23f216d039e0b080e683c3185c073c37b03ee07cc425820901ce0dec13481f703e614dc11983d50bf6055c20d84ff0b5207dc0f984f3057a096411f887b0eb61d7c43a8877035a03a406581e08413019410441e18aa609d404b8fb30cf21cd438681e1210e15c42c8859302fe119422040e786f6039c0fb81f31095039e1bd81f703e6039c1328537847e217a073c37b00ca082412c84ff03ee07cc279823301ce08fc44340e787aa17ec0ab841b04ea104421886fd0df21a1c397868b20861d9c3b5889d114e154c86380970e1215c429b854301cd1b0e07d8ee4872710442fd8b7103a63ffa1bdc06506f608fc552889686f701941c98265047e0dea1c9c23309e6052c10484ff04b20e4c44a89ef13b627044e385f10b1e108404682731a490e4e11f83928793104463d8fb887270f542fd814b0726226c38588888727081c4c0897712e225cc208808d04e61d4a1bdc861040e250215ec5fb0791082611f889680cb14041048065055a0194104820d0d85019615e8209100a1404284850b00f6178c6e6877d100e23a41c98065041605542fe88c106f6362446a858b8506430c37086a086f7140415e82091b9a0dec402839300ca01ec403877d11d214042ee85d50416232c6e683d70b16236436b83e3086d162e2fe820b0b163f3c436458b818210242c546d7989e04b482540658a020f5c2f18eef0e7a142c0ec84f3142622cc85290c100ca28740c280d48727288410588de86f70dec03d8501057a0824284850b0bc63734777877d100e23a41c9820b02aa2304473873b0d3a1b7439783d7218623546c488cb217e154c11a90c48727178c2808209057a373403d88070efa23a41bd85090a16284c45983931b12430450e439386f617547b68501057a082450d8a291dde37344a8823510a227d21bdc2bd04122014280807b15062a1451085f1040a05544d982830d3a1cbc1bd86dd0a0220ec41e88e90a16291454190c31e5629c21bdca5f126e280c85f42bd841e083410488050a021424285807b0bc642bc3be8807115222c42fc88e9057a36241eb849f0aea22b215ec209215e0af45cf820d041e22ac1e785011dde142c45484f309b20c6c5119096857b0af403d85011a7e083c1068209100a142428585d5215e22a445888b709ba0dec81e90cd115a0ad4741437b8412083410782bd116e01ec28088070efa23a440288b11a7e083410788ab09ba42bc2ea90cd1e5e127c1f18e8d18ba101c45742bd80f61404107820d0412142c2ee84f30bc642bc777877d100e22a445b88630bf223a421082bd216a08d444f82730aa614fc7958341115a22bc1e18392857b052c1e780c10a8a104c7e287410e861b5c328837b02160cbc07480eb114a413c45742098412140442c8ffd04131404104823f133d082615e807b0a024334104850b09e610f41d7826704b208fc02c86e6857b082440282bc90a317c442842bd8a0208fc15e485182960f3c06085451d710826280820f0412142c2798233047e099c6a488751f320f5c18d84dd1445212e11f8880900b1404402884b10a224f4106890e90a3212c4028501055a212c4028209041a0c9447a82351206154c24f85fb09e63e5408084dd02a2244413588ea90972014280884b127a083c42d484b8a02201442c85fb0a1614042158c35100a13cc1078f9f0472127c42885531f2a040426e8151109520162808805130a21746e64985900a42bc42ec805047e14044cf480587aa055c280842b0a1630d46d286fd0c8226147778805046a4314794885d11652016279820d041e201426c84dd173e22da4c2c23f0a02055c285842b186a369478d86fd0c820f541198eb311063ca44c24f1b82ae08fc107820909e6201426e8267110d0f261e4811f01823c6a42ec3d51f6d212e42e82691095201e403877b0416200a403c20d041e1db23bed003100e082c3be5003841a083c3b74d0382de05b4801499f9a06267a7cccf990412083c4434e6f86320aac73784349fef120c25b4e6f9fee3e225f1cbe31cdd43560ad832108691b6e06683d71f19162e0a5858b05051896060815508261cec2c5c69d0d42190432886da81cf154c06582750be2052c34286250e1240cc74280e70b153ae606585531d71434e09783a8954b17742ea90ce8e17104455286fd08610e4e1c9870aa1a30cf41d450cf89da16f281fc3dd1d85076e15c81da9a7f132427846db9a7e037a36ac3cf207e0dec36a86daa19b120c25945038a0e140a865c23f13a543061e18153121536261ec8d88a17f17c42a285709b930d046e445758aea430a856c3db1b113cae2ee85e3067a14fa6c4c33d0e5b0ea41d280d305711b6614d82970749170601880568727155406785dd0bc61b741c943c98792055c0608f2b1b1115d62a886d90e5a15d22bbcea107550e4e1c9832f0a7d15ce2bb85c10ae53e6e7cd89d69be337c4856506da0da07dc4e840a38146051a85bd0b7040e07cc44c50b792fe07dc44246478756191c1d250a180e206f273cc137075937c60e88e78838f37c40e3461b812e033c30d46538b1a03ac2d986530215)))) (q (q (ReplayFast.packedGroup 6 0x2f84142485f8bf2217a5c5c299052a115c22484f105f12e165c5820b17092e2e5c588aa97fb082c4724b8b841a232a5c2d0b514352dc68578a2696c33dbc057437586ea388472f83791af52be6221844d09e12b1e15a8ac1857601247544a85858e32da541c9a5093e268a530c14d00fa3bea52ac4cb09e129162fe815d050e0f447e04a258bba1744295411b895612942cb411983ea06b430084f70232077408d81212021046633a86730d1a1a6412881191eb5288e5958fc70d8a19e2510c4a7095a165a50ec60f1d59285e306852c9427121c25b4a0b834a0442501cf551a7127be1638daa93db05745b049db83f23cfa4e1c513138511b626c846c8e5f17ec397476782a61d9a4ebc55f21a127562cd83fe939f13e47c449c78b3e3722487c59b1ed119762498c8a87df10741f7416b82d61972176cfeb05d91e5e290890e886317ec21843d5801a3c3a1e1c01900ad0ede1e183b70f2d0f0e1ea87910786209a1eac3d507761e324e2c2bf1c59270e74989771d2a072469d4937926e36ca4c2c48308f212da4b9c981130a35340e48dd2918337944608d5c833f067c4b9436f808a30a21aac35906ae0dbc1aa8d8e929f28644a78405142d270678182fa925b03847a082808617122c185903087fb04dc1fe408191be0f92001c105018e000c040483d925a20f478a437586ea36041b98d7086eb0ddc1ba8e2692e736bc722819d1bdd22964528972933f31b467049859302382a4a4c48d032124ae4a4892a930326040e58f7c9303341c0e68d9e92ef3a4c0e58e9491ab25dc46a48a5914a36840e68d0892ef07340ea8c8c92e738346ab81c91bb91c8e3918f5a92e3128c2508a64907f055456047238e4620fa4a8cdd51ad20d946f149499946305a4a0c4711bcd1e563ca882b077a20ea49ec4731cc924e62468192926f37f40e58e569257330c4958c8e925b3c541b283791c3924ae0ce8c9c924f14cc2a54923996a32ec15f8cb6923f331464781cb1949244665d82cb1969243e241890b88ee12da481ccbb19860b3465a48eb8462091a220c441077e0f444d348df81aa091a46cc8d907a20f4c47e48d991f20f5c4da485190a2395246acc77039631d2460c1c91c1d229e64089c5193522960e58f78913b07942a1489b8056321a44cc46f02e511b62368dc6912742c40e88d4d039e42c2448cdaf03aa34c2446ce471bf2072c6d74805911a201471182bf1c61223670d8e29058639121f0c39707c122263458f7a910f180457c8f5c90ef0f9c43acd9507c921b63488677165515ce2fe8573050921860d68b2a90bf127c28f485d81d610145c5485b852e29ca42cce011a7207246db43c58bba178c29f4209878a082449183cb127121461668e1e90970eac329483f8c02147241ece9f1aed201616382cd1c311f2e0ae87378c062e1421a451b8c02146c3918f5a87e31634075840b07e115de1d785768ae71cdc2b9477d87ae3ca23b7c31d12b11dae2098f608e5f17f439745778aee194a3b1d0890ec6286a3b3c1550296218a3b1c1ff13c51d7e45588cb0402223a3adc2b907591d4e08a81628e9f00c4029410182b617ec19381008e8704b421d45b78a4216da39dc73b0e9e085c3a1473b8e76237a3a7ca2103fe27b23a1c20313a11d0618c88c48e7b2ff4458473b912a0804458420987ae082239ac5530dcd1cbe2f88a2485af3e8c16b470d907e0f4c3cb450d88a61164286470b8bfa0a0a373c5fd214d1b8e2fe90a88dc30cfc1d446dd99c633bc1638cd88daf1b5c1e083d7079a295236bc91f124e0ecc49646d598d2338a361cec30ca51ac623c90cc8cb3122c15a4653a04240b22bbc6d90aed0ec61d883c5125516de23b90cc872717ac2ee85e90baa0e4a035c06b00d2051a2c8c035010d15c6440831910f515b602482b88a8713440de4537a0de070c0e88cb0888326d41dc89aa87273c240cb42d986322232104c3d3079a29820f0ca0b063228620abc33d07c9039e09c8256812f05bc3fe908d0fcd019603280970152039c0fb81f3047e2132073c065012e213c10388f3047e02a682081f7041623fa04bc06501ce025c0f08208812f01ec2ee85d513a60dec27f84fd015209d40fb81f5115222dc3b7876d012e17c473b815711623eac431814b05b222ac06084130a8a194c457843b025a0ff41a2832f0daa22b216cc14b115210842ea85e31b1210ec456812d2186033477286e30cb203ac457415780f607dc0fa876d13a61dbc73b88b704ea055c1ea82d910c60e4c455840d0a8a3fc42c7825f11490e4e2ee807b0eda274c3b78e770be213fc454842110e613cc6e488af0b1a100c7f884310dfa1be439787090ada42e216cc3d502ae17c40fa81f7082210c437c86fb0d16192c39390430726229445786c3115603042a2810f03a62b1a054c9d306f601ec2ee80a90ec6222c3b0889b1cee055439d869d0dba0b6444a8fab10c2110444783cf0c4911064e984ff111a13f42f18d892186224216cc3d50e361d3c8478861111e100c6e488928153274c27e84ff06f601ec10589d70f921f2c2f88e77088227447d5894900fa02a426c82d913ae3e6c4e580c1082616da16cc9c902a617542f18d89086e27341d7890a815313fc4e4808d02a613cc2948497063a0f5c054862d0c521ac435f82d9060e0a74734444186f613cc4e984ff0416) (q (ReplayFast.packedGroup 6 0x1ade1d784c68c47107420f832911a1131e2e5811d0252171475e441789fe433216ece8908bd019e242855f08bd0186520854514850016033800500c20ccc23282dd082e0df461e8abf16b9105e00282dd00020a9c55b42dd80020ccc16e835106ee0cb61538a9485bb0ccc23280610a2216c436886f30dea1c4c3948ed6800b0b74033833300c20b34288846517ee0a7c2d88bef0d762fac0028aa685bb019c1998061059a00041638be718222aa414f8b49054d019e168806715d2312c1998061059a2fcc28884650b621aec1798c2280cf0ccc03082cd17e61444000842108362acc153835118961b4437786c900ce0cb2030c06105ba0b341638be7154e0b7e0188fbc85bb01841668ad5105a2d0a002c045072e41cc568844f05ca00141a74067814a2f02030c001083a106c16882dd05ee0bc40338ae91896308c03086b90de62acc1538351082e041458d40678002019c1a882a706662adc1bb8a9480cf00041998067054e2a4c15382df00c22ab216fc2a70d721bcc55b82a7083a106c20b81051529019e20e841b06fa019c366833115c630f46108b1700c2041435c86f3082d019e210841d083e106c35b84c715b60b7c033805d159219c454883131ec628fc1ec8a34898f1bc435b841d083601846128afb161d0b761688333083a106c629862305ba2bd462f84c706fa2c9c6218105185e0cc2263c001098d0b7631182d118a60004199803505ba1ae4367833118860df475242dd98be0bcc61580350c460b44629833308ca0004210841d05ba10fc752837d164e310c5c086d30d96199c392873916cd1bb601a8ea48c4700041a884c7854e2af224dc60f086d01be55983711529019e210841d00ce131c1714005801a014a000c333088601bc23c847b0002319c16382d118322af46299073188611ec5b3847918ce118462f853306ba0cc436986cb0cce1c9439c8b26800311e40008b6309360bcc002449b984e1bb435c86f318b61b4419cc377164500160ea8aee8003118416382d115ae1c3c14f8c250a660a4c20e841f09861bb435e86b90c46199c3678339000a000432d849b11322d72387c511088a11842218a9b0e1e2d4c35d85b115d52d4e5568c2320e6301a35dc4c30dda1aec2704aeb956e304459690708e1f14446108c0b09861bb455886b506261c3c0ea84e115c6072c2d88add172d2b5e16882c705e62bac56b4b4986fa302a56bc4431536111c1508ad695372a6c5a48b5920e62d4a56bcad715620b945b64ab1856a40c4559839715612db65b68ab315620e5c1a34b6da0e22db40ea8ae896db0e5c6014b2d987a0e5c6254aeb85e60a7c57581d516b92afe1a8853306621b4c36586670e4a0a7c590873980561ce2416c1cf175d01be037833280c3108420e80608da3107420d8c468663107420f8533066101be2308443083a107c03786d1059a0b2c15f8ab9189a30540229071072e2db461f46d180de110c20e841f17f60b1c1688be7154e2fcc0229071072e2fbc299805900a606640118b0916860d9419886d10e3d1ce65be871e853f107420f853306ba0a7c4168330853f107420d85b106ba1052037c06f168611dc5ff81d1175d01be23082cb057e2cb455f8ab3181a2d6483c802f0e7230ec037829f17a70dcc625406f808a1a9c35a86ed18460c34546844b089210640ea8ae9006201bc3819038957f107420d8abf152a0de476586a90de6311c55b4739883a107c39c4abf97a6306c5a4473986c214cc55f8738983700bc60d4ad783aa2b5a60dc41d0836306c39c86a90de63044623c5b10829306e1b98c1097a7110c838839717a62d4c2219071072e01143a78c0383aa2b8a5e9c04508c2107420f8b6d86c214cc19886cf0d520a7c0118052965b11dc2308443083a107c60c8b67157a314c838802f072e310c1b08533053e2afe798833080d301a40378ea88ddb108420e84c305b9018603082de86672cb43768c03005a0b3416582bf157e31ac62b8c1b090e41c41cb8c4706c60ccc36786a9053e11d45b646ed957e2cb401986ed18de2f4c5b64c2f905a105a57dc105082d0cce20e841f016a0cca376c421083a106c23d82f71d4a2bec178835118ca30bc0828061082e0b7c35a86ec97a707445e94eb9862a28d2759c613086d3a7e0ae8f4c8abb09ec2ae85ec9d2b0f5c75d4e83809e3a0a749c4ab094a117a746c61309fe10ec09883149d07124c15c4e69993232441618c929cab158c1d54e3185360cfc7384e2d84aa4002707c5011d6a37566ea81ea9c1b113422284b89c17427c75a4e0183d607b404e81949bcf004c04c81951d6937961558a428a7714f429d85ec9bbb157c2f6853d0759375604c81be9ba73c1c243856d009e3ad26e6c489032937262448dc7047606526e3c1a51e3136ae0a6807d021936963068eda9b2b0564105828483bf13e40bb81de9b1f11dc25945598ab2155c22f4d69850a049434e86411a9135760ac8fdb1e51355e0ac8f6f01593536309852c9a93054c0704d259e823d6a670c5ff02b60cac21a4cd9822e01e40314cb5806a419a3afc7630ebd32c626682ee99470ad432c848f891e17b264dce890965322e17f809105f5321e7ee81ef0a161962640d057004239c402181ee98f726644428217136d31a60b681f080ab003c00b805498bb05643914c4f82b20a1260bc1590c02) (ReplayFast.packedGroup 6 0xc3446b832914f20b9c094845f09ca0be2094c41d0832106c094853b0c1a29ea173c41b083a20cc20f8a6905360b9c8558ea485cf107420d82a3006601bc52b41c18842107420d8a3f02163aa420f8a6900c20e841578833053600a4002800106661064173845f067a14f452b83390d6e04a453d860d096217b42ae89ad04fa2b144ff817713d504a620e841b083e29a419e8a57083215141e58a7d151a181c29d410b883a106c1da4061883610742108a3f053601841a3831480c3106c20e8833084228fc20f8a690052000409f8e550756178c2af830f05ce117a014c421083a107c20d802900c2042c5348a3f02520e5c1a3830e825300a40308421083a106c0858a3f1066107c534883503820004199841906620e7415783e11d5204e4098814311ae0ca453c81290682165c364412986a204a47528035022d04a60948bef06f22c5a094c36102510f8620d810b00c210741dac421147e0d1e27f85248683107420d896714fa104c3684331861e0c442f1813f075904a61b28b08821700a403081c10252042a196c30f09fe234c1948a7082530d4408e83e102470c3c18885dd1fbd04761fc83fb0bba3f82085c1c106a20184014800500020ccc210841f083628dc4088813065a29242a28a470ab61acc08583f907f60a7c09b84870759042e1998005083e106c2108061146e07041968a490a8a291c1a886b3123200a41d783450842106c4098811021625647b485a31d2630d2085c4130182048c08e81291e86042a196c061038200a400283330b360fe41ff813b06a2107c20d8421146e0d141cc859b1026204420c86b308fa15fc2de83b50bd9070603083af000a107420d81c1065a295c1ed86cc865b01840e083af000a108420d832d145e0f6c48c84c7148d0cb601481c1065a3aa41878139072e0fea196c02903821774196833b07f10cb62ee8001005201840e0841b103e2084281834507f10706030841f0836294c20f841b00c200a42108a37062627a420e8a69000a000408d8ea9061e026c04f82bb089a121c7b18a09038206b45ce411b883e106c4138421146e107453488290bba140c1a083f880c3108420f806102360f7c196833117ae28aa198c11b000a1ae4199432d80c20d1a16ec60905b9046e030834700522edc03083af000a108420f85cb1475018601483af000a000419983dd02360fdc20b833908e201841968cd70966113419888c2865b0ccc1ee811b000200141d7802907b20fdc20b833908e201842108fab0c2610ec0968feb07fe0fec2d183970662246c4ad8a4f0182104c1968bf7057e3042238cea9061e04c4157843b0c2612ca20bc3330002001401483dd0236105c19c4061884210740304417a19a16dc2878065176a2f3423586bb0b622f121fbc41920960ce4098847107ee105c75443f78842107452084c7122d0b763a189d4853f167c2d1845e82370f741ec800508420a7c08d8bd71465046e00283af07b20f7414f842117ae171206fc4ff1d5100a6210841f0052037c172800502360fdc16e45cb898e24521fbc41f084222ec19486231471046e20f841b0842037c1728029146e203414c800507ee0f7c3078a2b1eda22ec4aa8329082628e451e8aa502350fde20f842105bb106c51b8617141a0ebc2e5811d0dce28ea014c0df05ca000419984210832190c01483f707b20f742388a33149e0b741b98377082616c4196895b17fe3eac57c8d8e85bb190c21080df05ca0fdc1ee881707b228cc01482eb00020ccc20c8a8f0d9e30f416e861311850fde014864301be0b9417580010666108420c841b1022291c1ed857f145e0fdc54782dd0da330f4367c36516410b7614c82dc87ef108420d80df05ca190c52383db145e00a42bf881105d60a64000833308320dcc1ae8377065a2a245f782dd87ee0d1416e40298c86037c17280050666316c01486b308420f7419c8a328c87037c17283af000a0ccc210864318b600a419c85c4805300141a8833b005230fa359c42108360ce4517464381be190c00286b28d93181c2f646b388360b9421083af098e2462321c0df05ca0bac14c83af000a10841ec83310b8b131c4894331800215ac00283330a8a131c1984471a09618242cd8133219e326a198c421083224743c4904b0c12166c03381330bda2a9464d40df875e00140008421083a04741a386c90da2185c198829f01be245c49989090dde08d439a890681bf0004210841d0d9e2904377847101be1b4a238ce8d14fe0ca446d40df8c2e107450f84211482001400083330246047409485c505520abc23884b301be3eac31f864311b625a432586b31aba0b5405283731fad1bbe25d84b9090e3a32369c23514011b3e00284c688e30ddc1b28b2d18210a7e1ec83af083a0a7a198c3470da20f6436483af000a0ccc20e8339053f296c263892080530014199829f0662319c36782f105ea1aa45fd8aef08e200a2368c41d08361b241d780050d9b24c420d841d098e29ea364c347000a0ccc20e841b07b60f7452b86b98b0a0ce235bc41b083a149653c832911ad0ce619c8c5a8237183427685bd02361492311cc5b156e12c402c4347875e00141998421083a106408e8129083e106c51a8a690c4629ac7d58e8d09fe184c4b282a9087604cc49486b714da0f7c52880c101ba190c35982d506c20dcc61e853b068d))) (q (q (ReplayFast.packedGroup 6 0xd4c36c83a70ba604bc756879286cf13d420b4353875e116c224845708a220841d9878d10520d4c826882d105e0f3c40d4353875e0a5414d837f07661eac22b84510892116c3c682950536206c06083671b0e0d4c6c143b3875e20b41d9482188b6112422b84510772236a3ccc5f71aad1e2e15589ce87670f041d9878a8f270ebc410879307a60f5c4204793875e20843c983d10f31236e1e9878c8d7b082c03e8b6a838f071c49b447188e234840e78dfc88e3070c0e48d34878711d485d42e391b60b8c1e188d7052e0afc16681a71d010f0e46b82971cfa0b0c23842e391ae00441e14007800e1af417148db852a0a5c73388d70032004402b81a71cea0b1c73643c98bea0f2246bc295052e1b52469cc97033632821b1cd9106c63a2a292c20b0a49074e0e9807911a313644bb48bb9a5e0fac6994355875e0d5244cc087138522261178194906b3ccc5c4482d852a0a6c1bf48218ab61b6240fc29505360e1240bcfab003e0a540088299010e0bea409c1ad0f11203627f830e8f133f447c78b2a862f028418b47439d363fa239dc23709751ce629d834c8e2714ac29684871e391c3e27889c28d831b044e742d787a2128c16b44c98992132c2f640a380d6028a07bc1e301ee2a42379d0a31b9d084e10988aa8de323a422f84cf03d91bbe45a820511090fde1fb8d668dc338b414585ec8da7156c37046d19cfe401a367cc7b0d9e085410988b48d9f23941088a268d9b2dc48578bfc8d93232c4d1821114351aee10a821713210e4606683bd01c23b541c846b98d7207f40fd88aa8d73272c108888e8d6f07bc75a807b80f634fa30dc4cf0c351ace45883bb1159087e29a821e8c87181c29646238ba6178c296461b952206ec03881ee8b9713b429545c7899e2e8a2b3c4ed0c0e3c9206ac56701a917163048eac8b4712ac2ac459f889e111c259455d832a3c1402381ec8a4b056403e8b60898f03a408644b588163bea158c4ff05620c52238c1a71d0d119e2388ae716ae119c5ab847103aa2b9a238d06b172a2d5c0e18bbe88cf314483481c91729060633e81690a6a02cc38386190302087220fc4271f91107619d904e882f085c191872287ef0fdc1bb836b1bbd0fde6f183711bb10f862fb80eb08162daa1e5cf5d01d2404a1dac66f0ce9093e2e3824e874307dc04580aa86db2be4773436192923c1429643478bfe33841958fc2868b05347cb434385f632c4180434191121a6219cc46712810cce226844509690cb6226844509650c360b78c6885db09f430985010bd90bae27c861a855f0abc5af42e7884e10a403042af855e2e640e18bc6855f17a40a2842708520abc5e381cf15da403c0f782f71e3e2fe461982bf18250ace2398b3d124d0abe63081d1178d070605a83650a660cda094c6150a4d048e2ad83a4823b09f428485ec823739dc296406f865228c2030c487056900a6098843a800b141c1578314800300a40378437000200a4030806f0246174c094811d0c260ccc210811b14620ca445c40018052018403781230ba604a408e80011d4a00240078439025e0eac00282b882530c348024123805201bc210841f023a10dc3098a39065222ea08ec06f17ae018208dc11b06da0da45fb411b97a62fca037c06100520004210841f0836046c51b881110260474159806f03820a9c19d8563053e04a4091845e83832acc1628aa880df00a420d842102360474159841f146e01840008333204628bc153806e82530d140e0411d8836108408d8811083e28dc0148005023a04a40e0c55f0e5900160308029000a00042b1848703822ae41538033200a04dc17641298836108408d88131022107c51b806100020a7c22f811d02470bac1fc411d85720024818806100020cbc19d8ea502522ac208dc11d00c2046c1a2833b053600a4000812305663a94172800f0a060c3a159c2b317e60afc60642b3858a0b2c5f3412380c20b9408d82af023a01841a2833b053600040918ea5001e140c14f8fe282470c4c08d82af023a0e84030833b0536000420d81c105ce0b2c0948123065a12cc25b82b3175d0cb65448419065a0822173c1c10626046c157811d0742018414d8029000210645468ab302460b9c19681a709710cb630684b10bda015414f42e7883612cc25b8bc10567091439d412389fe069c7fb411b80c200a4172812302360704243907105cd048e20f841b0659046e03082e502460184172841f0836209c08e800500020acc15d800900923a9408d8ea885670a6c283848705663aa455c809b054e00cc1a1411d80c20b9408e42e7956604a61658aa6823b0474030c333005201840948381083a106c52b8931079a30ec1b28b1a825300a420e841f05ce04a424d8a6c8253107c20e812905ce29bc0148061066615141c08a50866328742ad90d285cf0b9c014806107520c36097843885cf00a42e9843685073f4c14141298052042e304843680c3018401480010842107420f8129021610dc21c85d50c1e184c09782e70966121c72a8eb885cf00a40028c4d03820b141518ab91f7a30520e0c029000a31341658bfa821701840148333083a10dc30786130c12042a094c029026210e2085c10b0652296453f85451501042e46388db0a8a2372030c29b005200041998421083a107c20d8a69147e20cc03082b1055e042c0e081430136) (ReplayFast.packedGroup 6 0xf6c36944758f1e2a62158c09f05610ce623a833885db108c176433187ba0cc23dbcc41015d1eae0368e2c80030004589479f80022ee23c9c00117251e360008ade8f0b00440ec80af1ce1000e01280028aeb0f042ba476b82961daa1a9c3b906a51d8622790ac83b7113c0ed4737889e362228cc3d30a311c3e6de8bec8db30c9c7c946c989da0c02352c1ad04be1fba2e7c16f1119169e0b785a71bf112f607684bc8aab05b406580cd0f6e03543de44f382ee32721f7c1590a35089e33c86770256089c2e743b78fce03a43d143b58ffe1db419087f6861b02bc0fa81f70ed90c26186841106110c363d684030f5d0c262058832860f16242c6858f012d0a0e1438c4f0ef109be2fb8c4f1f161d62126c2350fb908960288ca483f707ec0a78fa8833f1174225845902da114c06a8237076d039e0b6892a819f00740b7800f113102f61c58774815f02bc12680bd0d921d8419086d90ef502f6126819f015e02f40b6816f20ae3a3c3ae84f30ef608fc0b7876d02ba08346fc8daf03961c8a05ec0cf033e02bc0b6816f1d1e02f43dd844b003a11640b7800f04ca099c043870e817b02bc06790570bc6340c0b7816d0bba17a42ea8e8f04fa112c05e87dd048a0ed464d81a8817b0934067823f04861e1c05e8808819f09340ad841b015e0c340b6816f01ce033c10b82870506415c0f485e309e6022468182250fbd033e3b086d9011a056c0b6816f20ae07a42f184f30bba04e409f8d030fc6180c13786a51d3e3edc35083af0d8a0c2418382a905b60eac1ff882b106e155406783ee81cf02bc126873702da05bc82b8e8f03d2177407387f08ec30c340b6816f1d1e205239bc15b061a085c7a7828705061fa407d880f0806098440c4283842e2f82126c283015e0c34408819f0f821b6441d84f5084205b40b7905703d21de436485e30bba022409c8d0304ae1f843f78225047e1ffa112c27302da05bc10b860102b238446fc8def0496093411182251dbd1b660b6816f1d1d067e057816d02de3a3c0cf4695a0aa23c41b343c7878e1a5225bc5f71b29067e057830d0db2067c364877b064220520cfc44b08a606640b684b7033d1b660578199050605b40b7800f10761de410a86c91e4e32ea364c283015e0c3436c86c90ef11b6614180af061a0cac19188108dab3e147a786c9863e1dc235dc16f1dd918fe41987af01d62daa1bfc16f06fd149640e87a70ff20fcc41244b587be10da1f9c07d07c10d9e3bb80fb0ed10c36050850b06190a0e057816d02de415c0f4813113e5093e0b789c30896116427840af849e1f241418367096a0ebc29280af02161f54143842d0d421a5c1f940af8506149427680af02de25ca292c7d70a4a12d41d78283064a042c3ea4525849e1f2431f879f0fae1d843008524896b18fc3cf8367015e1d8403e84b50fae0ca469844b5850612d43ea8761015e005c225845302de003c276830112e62294752831d07b21f3415d8e8c896b0d9c25a824f0f921cdc193876087e70a0c2768607015e0bfc1578f170b7a2e7c16d8aa10b12166c3e383f30fa518fe13582828b4f34c40e48dae86cf0a0c057824f0f9205bc106851309da1f5a141c24f0f920a0c105876085070a0c3ea87db049e1f242fb84b5050a1a8438087851ff61d82141c3670fa60a0c07a80af08b50d9e14187db015e112c22c845302de0d9c20184070faa1f3c7d58b7f0fae13c43ec84b309ba127c46043678fb6093c3e485f7096a0a143508697050623c426c836704be1f1a1b3c7db0b1a02bc1f982db05fd0a0e3ed824f0f3e09b407d824f0f9217dc3e980eb08161af43b040af801e0074043826b049e1f243b0820b00f212d43ed82830bee3654350863106ce1f547e887cd015e169c74c40af849e1f242fb87611b2a1a84318820b0fae0cac0574367896a093c3e48fab17ae1f5c3e684dd06cd12d612787c902aa1e12141c7db0fa6093c3e485f700f212d426e87d70c7e1e7c075840b0506043231fc7d3049e1f247d587610faa082c20185a5864e3d3a25ac24f0f9212d400b800f0ec2082c0298cc4896b01e412787c909b216943ed85f70c7e1e7c136814f01f612d43e9463f849e1f242d287db0bee112c22c84f105ea01e47d587610faa082c62786a10c623f443e684ff1d52169e04483271eb116962d2826b0f3d169600e800f01fa021a14bc64b0d360a02127c2410f0a099c13287db052e1e7a114c24f04510a5e14b84110c2e1f5214bc29704661f1214bc2590f8e1f642f8814b206a163c074863d0c7e1a2c32587271f6204340e685b481f703ec14b445b82be045a218c151082210c21dac00f002e014a1b1c88510fe0eec4404359872e3f721abcef9076a075a1aac35706b20d541b144578daa112622482cb05823352228c0110b421694749444999920b1466544178812104c2078a7c853713fc50b429782de169c12b4213829e05343b6405785760c3a00fc6c90d76084c43e401986563eea008c01f048600640088057052e235c00f858505350f3e34f8280876701f40d68d16874f0aac66a437f91aa229a171c5f9093e3a5214cc32b041e147200fc297003e0b8a14ac5f51b163bd47ff401f803e207c1f3401f902e0a5414c82fb1716007c0088fcf010d04062518100868f056c1a3435389f239ba14dc29510b50a5e14b829b075e)) (q (ReplayFast.packedGroup 6 0x15404b81df0f1e1e8a0efc5a9015e0154101878f03bd05de04b80550a1e02bc3ac877102ee1e041348263100e077c3b481ad0232288c2c4859505b63da43bb41778a1e07e4403817683f302bc12d884082ef02bc27b876d09ba1c8c0aa8756812f015404b81770ee21de43b480e9015e13dc0fc89db035a1e0459586090cea19cc346871704a216fc2c4851d09b216f20bbc09700aa05340bb807d105d05de02a809702ee092c305801708a60ae413b814d015e022c10181d90a1e143427b845d00fa0d141d087ef0fd218a431884230d7e1c847a3885f0fd61fcc84a855b07ba17b42cd8646849702bc1a287e682ef02bc04586011039025e02a8097017a02bc045807d20b2098412c880a817b03f428780af003a05bc007878104ba021c403876d11a23dfa04bc0fb00aa025c057805509ee080c0458edc812f17cc05787770b1a102c26e87190e990156057824b011605dc05e879500aa0d4c210815b012e1e8c0fb8bdb050d025e0ad80af04e207dc03e83a10c5e1bfc34f8f49050e202c3f3859d012d1086057808b0fde1ebc3ff881d0bde17dc421859d219d0d4e1258177017a015405783530fde1ebc03e80fb04ba05341d08833108618ac0758309071b192c6d54353803a02f40078087015e092c0bb816f02b60d4c3d081f701f609743d687b511a23dca1a9c15b015e09c403e83a10c5e1bfc7a4835304ce1fd21a9c0fb04ba20e2138c15b015e01f441a83a0849705dc05e80550eb21de43b480fb0eee101412c830d1e9e1db20bbc0bd003a05bc00780870f92007405e800f010e0154057835304e2092c0bb87af035a21b48214177815e06b40578b2b02ee19e21a9c0bd00aa02bc3ac87710ef2054407481ad14462cac16d86790cea1c043628fb30d1a273c7d085bf0b12165421984350eee103c1c683f90ee60cec3ba4271817a0154057827110221ebc0d6814d00fa2cac7c783a084e302bc045801d017a003c043827106a61e943fb860310390d4e05781ad0f122cac03e86731eae1e8a138c0af04ce092c40987b4849702bc0b783b30f4902f613280bc82ef056c3188ec4817b1ec402a80af02ee1dc43bc876d084213e430187cb050e3d3c35086990d8a3f1c4e782db044e1e0420684030ee61ddc07a80fb07f61da419d80bd04e1089e0578263121e1da44f6877682ef02bc0bb81df044e210c40882630fde06b45118b2b05b619d4487868d1ef620ca0efc0af0fee202c13187e7035a288c59582db0cea243c3468f7b0ff905de057816d02ee077c0ad85f5044e1fdc3ee80d506a61fea113c8d7015d077e057816d0ffe20443f085f701aa313c41386a10d8a1e2a0bbc0af02ee1ffc2fb88d5189d05de05788d702b602bc3fb81770fce03ec3fe90491ee61be437f86730c5e2cac0e68fd082ef02bc27c83070bea056c20d808b04ea05b40b7867b1012090c3dd817703be37ac6f6824b044d19ee05784f9060e17d420d82750aa61d2c33d88608f630994186479580aa02bc3bd87df0f6207dc3ca826510051e5641d881510b6211c05787cb050e3d3c350840d08061b1441188371f8e03d416d83fb06761e5242dc0af04d2098c40187f1050e06b458347df815e1dec02a883b102a1f7c42d8847114e200c46bc28711ab1a8431886e8914f02bc12e87f1102701f4409485b80fa402a3efc77b0b1f07dc0574055815e216c02a877b0fbe07dc423877b0f62053405788a7106e03ec3f8858f01d201f47d0902b0741229e3bd87b1015e022c075858d0816229c40185f71039229e05782590fe201f47d08ee90d251f7e02a877b10b61ec40a68815015e07dc03e83a10c5219cc59581ad04c21fc202ac85b00aa00740b7800f010e13b44b940558fbe01543db8cba8fbf08fc186885b047e1f7c3ac82130eda1e0400e816f001e021c13680fb0eee163420589811f5102ae057808b0f46202c3fe814d00fa03ac20580ab1e6636aa3efc0af03ee216c00e800f010e169a073c01d001e021c057816f00aa1f7c07387b90f3a06b403e8c7690b73eac3bd881504ca200c453807910b5230633981cd1655229e0578fab0ef607dc00b844b08b205bc00789c309e2098c3f88053114b06b465248998ef60c7440a485b815e022c0fb8f591f4a17dc31488470ce6098c59581ad0fe121064ed8768905f02bc1d08f910c621fd4390874c905b02bc3b687fd097a1f9a415c13b02663362414c47709e120960268c009043102c530481f841a1c8a40ec07d04163d62078c0f1022d135603a84d50379206e05585c31f9618a240bc09f00411f8e32e83131d050cde05a83368fbf114c22584b88de3107c15a41f583ea3bda247c3d91d5a04bc802448b8916123a008c0110de11f6e0088fec8b4700442d1429f80220a7a033c01100cd046e008811a8fb3004464040f1802203c23ebc0111441156600885588fab004474945038022140a3e9c01111d1138e00884e28f9f004473b4605802218122cbc0110b2d1f360088ea080430044010445f8022117a114c69d0d321a1c34582288f931f240e18d1e8f93367c0e28d068f8b1f1468847c7839e07446a347c5839e07446af416b816614d40b547c182aa24b23dec5dd0a590f260a883c88f1f085c60b41018aa604023b0c59b0b79077e0fe81de8aaf155c3b041db867a076a39bc55f0e6d12d630784b48da7) (ReplayFast.packedGroup 6 0xedc3d187e700fa06b40558ac91a32344c09582230499025e0ac814d0f45015602b805502b2053440582650f69015602b858f00aa1fd407d825f04b21ed4057808b0e7e20e43da80eb00fa202c315862f0c961a7c0868b89189e102442185fd0a4a12d4424405580ae163c057808b01ce00640d6809701d203b43da883904ca202c02a80cf0c5218bc339869f03ba170c6ca40559016163c00c884700aa3d6a067c0af0b1e022c27f80a700f20b941274097815e06b4045816f01561e4c05782750256025c11a87e4815702bc0d686790d2607742e48fa0812f032c3cd405597ae210c195805480af039c02b823f0619015e073809700ae1dec2d480af089611640b784f109ba033c701825f02ed015e11f876d003213fc2d4805700f202ac0bf877701f60b94127826c82ff17dc141869b0e4e1a84328877902ba1d54057816d02de16344f684030ed21a547898d850b66097c26d81d5039a067c3ac8d931b321d9442e817f02d502ae02b8079047e1db42fb801902de3eac5eb875904de1ddc34d858d08161c9c1014057847e1db400c80570ef23eac5eb875907c21dda02bc23f0eda006427f80af0bea07d40ae86a10d361c04337872700ae1dfc30684b11d9e13640eb8695035a100c1b3405782ba006400b8453078e0f443b98f130862100c3ac80570eed025e073823f0b5200640ef81f9012e02ac13680fb061102ae12f84ff015617dc0ac82850d321a2c27f80af044e08047c080790b4d093e754824b827204c408b420184020c9c419422782b202bc04580170896114c00782e501ea0fec18782bb0676322c752807905f23e0426c83271fea1fba055c01708a61ffc201840d0ffa1fe402bc2e501ea0fec19d8056812f077c0fc8019015e05bc055809701f63f947ce8589044e1ffc3f381ad064e3822113c01902b23ea426c8eb6812f02bc1138097060e1ffc3fe825f0bea1f9c0768fa10d261c041938432844f089c2d28832844f05642fb82850d321a2c478825f040202bc0b78f8100f22602100c0af064e3dec3f740ab83f202ac3d185a50f5d02ae2d4826d01f608043ff83270155080603e80fb015e022c2fb881d064e18fa0fcc019003a003c7d580870c262f5c7d584ff03f21e8c3fe80eb081636ac32486e51ece0b6c0148ea883f316a4136816f02b217dc142869b0e4e07e43d682010d7a080c072858904ad080e46885b48403184c2d4801708a6104c74684371e6e14920fcc1590bee184c00b845303f223c441084071d1a10dc79b87a683f305bc46841df8b520064057844b08b205bc27889c3019e173c03c80fd03be2f5c7b68efd0bde1aec0fc84f709ba20b46dc8e171afe397433683ef01661fb4234840716e907e60578803106e1fc40ac83410509077e07e80af011605bc0ef88031076097c0ac87f1035a3fd46b68d971be637fc26f80b3081a2dd20efc0af09ba0cac352835683a701f475140e783a6039c3e141d38f6e1d74057801d02de003c130826b0f72021c1d9879c81cf1e0c00b800f00a21edc057816f01ce1e7412f88a50f71039e3ae81530aaa1edc057808b04ea007400780fd00fa021c3c680e704b2195c3dc40e781fa16a43dd826d07c203ec3df40bd857629ca04bc1530f0d015646a80ae8033025c02a88990031025e07380af012e022c00e800f017a0984135808703a61e943fb87e9029a01f47fa84d9002e003c029837e83a7025c18e8018817b039c04b801903a6097c0ef881910161fd41908159017a210c2f78f6c83bf077c7d5881100320c9c04b41df9f56006404b8321076a1fbc0ac85f70179074e04b801901ce0c7404b80af0fee07fc13680fb0f4a20643fb83f3101d039e11f825904ca025c12080e6812f02bc3b880970f02074c0ef875904b21da482181ad0d2219dc595823f0f6d077e13281d383a61db404b87810ee201543bd81df02ba07e20efc76d0bee02f43b480fb0d761ddc2e885dd03be100c0fccfab0ef1077e3b685f7061a0a1434d872720a21a520e9c76d012e1e043b880af0eb2084c136830d01f609bc3bb869908160f8446088f0812f1dc400c80970ee6074c085904b0c2e1d5c1ef83d902921db43bf87750bfa162a04bc0190ee2025c0e9c3190ef102f6057830d035a2c1c142409780aa1dec2768351089600740078fcf1d4a021c180405580320ca418d8770803302bc02a8097017a080c0e988d70031074e0ad808b04061b1c31980ac803302f402a801903be2e9404b80af040617fc27b81d30e42147c164834683bf02bc40c87f704d209743d283450fd1074e057815b0116080c5ec40bd80321e0405e82670ed902f600c87810ee2025c057805504020a1c35086990d8a19cc7e38b2b05b6089c3ac80bd02ef06b43b4401980aa025c2ff841b015e13dc13a80190ee205dc10086d50f960a1c0ae8723081a100c2d683af0d421a643b987770e121b142a789cf05520e2c811877482ef02bc3b681f90eb23d2437f871d0e99006604b815b00aa17fc05784dd003201e42d4850f049d025e04b80af02ee0154101850f0896116427885ce812f02bc0bb808b00aa080c04b81d90a1e14340e9827704d2097430587af0f4a1e8421184bd035a1eb45118ef90b360b6c33c85ed087a0fe436283991e8e1ea20e9c0af02ee022c02a820309ee05bc0ef87f718ba074c82c41df82ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3425d405d83362eac01581cb0e5218e4392867d0b62059c04a8351016614d481480c7018a05f40bd810301d6186402e80e681d7108c213828f10620e4442240e7884a10a438389f1097e130c1778b8e81570254015835102e6198c38a80ab0b6231145f2837d016614d462a8ec115a61522055c09506a2152c29a8be503a22eaa049cb03155600e40a285e903de039c0498423085230d449d40938072177c2eb8b0301260bdc2de80ab01f62d440e88c368157108c2148bbb179e14442d88af0812700e4049809506a202ac59d8acf033a23bc0828b7501662eaa055cb030156073c2118429186a2d42073cbd516de073c0e18afd174e07448078c70816306cc1e1405580aa28ba055c423085230d457040958162177c2eb8427084a10a42de80ab19620bc400d8349012a039c624835b1809039e1ae816c812b175c2ef80b10b7a02ac21482db09b213b42118425012a295c5168a5901ce231a04ac0950bae177c05885bd09da02ac16d842905ea03ac2118405145e043402a88c8821b108c570807d119103ae26c84230852257c4a9896101ce219a058c095016205dc4b140b18846109420b80b10802101c4b740b1884a108c20b896b081a259a055c0950846109405580b1021a03ac08c8171082e103c2768a7882e3108c212831912cd04662008407081225bc276896c81d703ac2048423084a10a44ab840f147d043605580b108461094214810d0812103c18d8a3e821b02ac0588095063603ae2118425085225642008956816330e41bb80b08157136404a8423084a10a40bb896309da03ac055895f12a6258418f84f5012e099c4a740ab812a05dc4b184ed09b21094055840502a2043452c85ff084a109c52881190e421c0421a83bd124104662128429145a13d42ff8299118d02ae26c809502ee258c21184ed14be109452b83ed0852108c51784f50bd20514133826114322814106814f02321d141e5851b13c20c140d580aa81d702540bb896309da13642f481450846109c20c842508522a2c0b8826704c2257c5178a5714a6297c50c8a0501d613d41068bb1029e18042ca83cb0a361a8434c811903561a5c38489e107ea0e3c0554177812a108c212817712ba257a0bbc423084a10442058a5682e313b40b88405021a307a0b8c4ed012a10a44b08953063e307a073c4f5063e17fc7a58ea7053102c60b880e6812b02540584171965e0d741b98b190dee2c2a073c369163902c60b8813d026a045c04285d70bca15ac2c380b11602039c597847306d205e42a487290d5640dc8338b0a8163175c2f285870ad603f40bb836b016205fc5b7802b018e18dc354819f036230120cfc5d70bca161c09e8135022e0214833417f81620dac09e8135022e03f40bc817f018e00b40158a9d20ba2d120bfc6370c721aa43948ecb0a92151c2398b1f16d102c6213842501620d245bd41798a6214cc29a8f0b17b905de62c8b5b17be0ddc239802b016614d45d6417184ca03f421184270762316458e8b5b17be0ddc239802b0166031c5ba8635033219f41238221043905b61b98bf082d7292418e88e282cb231c20688dc821b10942148a63145903ee2118429186903b607d80ed16ca2a5c55d8b6881db2c540ea80ec81f72bdc5618ae503960fac56540ed969a0fac5aa40e791de161458e40cf8e660b4a055c1f102ea02e204bc15d103d024e232846916dd023e0658f8c811717d4786407f89ca13ac22f405586420c8c52f401d80623cf200cc2770c2a14ea00bc48308f2196415c89d70ca9003e08a805a800f007400380af003207f40cc801702da05bc0078051194a32cc6478c9d035e05c40e581c902f2331463c8cc7190a0bd40b582911971007600380af003207f40cc801702de003c02a401980fe00643c0800703321edc057801d02de003c0d6876901f6097c12c87770eb2021c3b6858d081623440fd407f800e06643db801702de003c1124019800e06643db8019000e0664057801702de003c130826b00aa1e8200cc007033203f413382610f6e084c00c80e9076e03b43b440578c5e0f3a00cc007033202bc00b816f001e09843db80190ed201560d682248033099c13080190c6202bc045800703321edc39f4019800e06643db80af0d42006404580ab05021f9a00cc6a10d26001c0cc87b7015e1db400c8768800f02bc02b80550f02099c130826b0eda1da43ac814f01d20c3400386930d4200667a28fa0800f19440578097011e024c092805500ae1e04133830d04d61d64130876901d206b43b6814f003a003c043875501ce05940b7823505021d9434d82290cde086410d800719fe04340838d2703ae00ac30e8748800f015402b878104c21da4135875901d202bc133876d029e0c3414086990d163e842c98f7b0eee039c11a8765012e04941148219011e024c0d6875500320c0c0b2816f00fe001c1728df6812f015402b878104ce0c34135875904c21da407480af035a1db40a780e704ea02ac11a82810eae1d9434c80cb0ce604ac2e681dc80ab163c057808b01ce006400e800f00aa099c130826b010e033c04b87a1035a05dc62786990ce61a2c0ee8f7b0b921eb47d080e51ec905de13585fd04861eca04bc0e700aa099c130826b003a003c04380cf012e163c076c2810d4202bc04586310e7d033e04b858f015e022c13a816d02de) (q (ReplayFast.packedGroup 6 0x61c000850103b202bc13e85670a5a3c842e982a3036a02ec29f43738a020bc429683130c263a0c1f382090db9035e0d481e30002140406b8d4d048608fc0b1838706ae09f405c83e507360e12047c85711c2023c45040d781ae090c1adc0010a0235341f38209071506162dc82551e41035e1ab823f0352078c0c381850312000428081d9015e09f417b87ab00b6003403f852d0ba6184c29f81630172035c1d18a728607051c1c242c391720c7c46442b58ca61b72129cb4705f1083e129811304d90836107820b041a239a139c17f057109262b2856108bd000611f8000843f021471840018486000206dc703021a1d3a000c00104923f540328373034607bc04e80530066087c06d424986e6019473f803121321f62107c8b7041e28a210fc2cd1125036e3e38dc4816f39a40e882c2800308fc000408983ea02240e181cf1a460b3468d40898e1e0da2011c1cf1aaa350c1668d4a80030e3c000830305ee0d6a000c243071e068c032836f04c20e3c0d1806503d6133c27884611fd207bc04e8af905721b3415683d700a6008c1b78249011206640ec823504be0ad41a9876706ce09cc06580e10c7a1a147428be30722087c05980b70002036a1c8c67f0d0219ac331818302e61c3c6e5438f847e0dce121837286ff3ce4741837e871731f40e78c9686ff39a40e1832286e706a40c281750d9a0ab415ac3d7056a0d9c85e9033019622cc34486451a910dbe30d81ea86b7068c1ad81eb04c2186a1b5cf39186a1f221b4cda3038a34320fdc47103f50d9e44f820f13e90d8e6e78dc1059a376a15ac20b041a0ad21adc47b007a29540f681390262045c12b8f2086af094c0398a9086a7082c106808f11450d3e0e78d5919f60de46a143478b7216ec06143458afa160c06143418a0a097c0df42fd89aa0bf2063c935018d0b0e6798cd105863372191cca719520b0c657432183c60c3675482d48613016c0f5430789222222156c307041a0ab2183c853041e2432181c24300c90b9e00a87d8840b0734102820705c31cf418c88a885af325464882cd19310b567418a7285a70b4c1058207132a26641dd899285a71bbc1b182050d650ad682d88a281570bd405542af80663ef214cc02b05650a4e766867085233b34803428f807e27da141c5970b7909d627a888684e336ec6c68e6484df36b46da8db1004a3402134ce5d1c7a34ec0128e4e84c7224c4488e46849f342c6f08db4849b16e409e407780ee0082117c4a700fd08a614f83f8844f174c2f1852a844b00543a742238bc20ffa0e5cdb51bfe072c72e421d87b60eb42e985db0bc6179c295816c843711cc7da42198d061382109c4b51869080e14782931c55024e27d8092840311c46d981fb9a1207146d041f99be222320facf8300f21f246d781c91bf105ae0b581f1864e1d020efc1fd0422273201cc27908a2030a012c0b5020a009401c8635018d02ee05d802083bb13fc7fb41d785563e1c35782d4839b15c418e8327133906ce402836f120506c61e983270f9506be2fd815b05ad004623d8010835b11dc509404b8096011c05c419f89fe3aa418990a0803309dc117822d02f201cc05c40038006006200ec003003905fe001848a81ef000c07b40a38006028a0bec003099105ee001873882f3000c370417780063aaa08ec003023905c60018ddc82db000c64d41698006382a035c00300d5051e001853a828b000c651413d80063a2209ac0030c4104660018a4a8177000c05d410d80063bca081c0031e1103ee001858081db000c30240eb80063b22073c0031dc1030e00185ec8173000c0a340ab86263f6204ac003104a0ae2049c4e50a55000e00182ae80731ad436582e0800702540018175012600e454f838703460a8c78840398126000c04a80ab01720a846e38039058e0b2461840b9812a024c1c340ab812602541c382a30006090c78880c30486025404983870546000c61882c51e222ad2049c003012a108c21384250126068c31d804307ca0f541c2834f089e08dc0ca4093815600e4001817501720b1c557405d81fa016a001c05d0006024c0558ab501870b14557405d985a024a001c09300ba030c17382f7183a2d2c5bc8c090156303c21680e705ce302456c802708e605cc33286390c4e2b6404a8351084604d409e8429161a045c082876f0005030e0618b4b16f230742398be9012a0d4481b86ad0cce00bc83f80e783362eca061c2e701250176061805d01260b9c58640c588e62e82061c09300ba030c04a83870157108c21380aa81872ca404a85d70bbe16f421384250852030c1be8b2f0b6203146f28a6e818b2c641f580e71621030e2eb85df0b7a03142d880c31639039e17980ec8187108c21380c314ea0f4c49740c3884610a41dc82ab1491017602e8b6f16662da42358169018603ec0738b4d16ca2cd45a08b4b051e120432d86ab039a3b2c56182f31689039e5b780fb02d22da407580e681f714d459f40eb884e10a423f8481056a2d2a073c29101862dbc23587072101030e26184c5169a2d9459a405d80ba11bc2398c7080bb01740618c70818b31641628c38818707445ea405d81260254211842700ba0cbc055838080bb01740618b8280bb024c04a8423084e01741c380ab8b0a0f9202ec5d70bbe16f4049809506a202ac0cc819b179e16c402e854d0ad6) (ReplayFast.packedGroup 6 0xf5c6f44089847e022206dc03502c902261298065000206940f581cf065a2e8c0448fe9055a1b3413e80db075e409c0f8c001092e08d41308353041a0d9c2f88e9511520c6c459408984a60c340e781f1087a1b3415683d7011106de0db8321849208c2186c253000206947f481a7039e30d48134253839e432a10ec3790a71073e00081a7039d07c613e80da839f073c0f886131db507c60e7901f1d5e000425881cf095a129c0d28eb51fd225f4747813f0ada0c341f283e703e20df410e41f187ce0f943d581f11ce6094a0f8c3e503e2094a186c001039e06947f484a71d6a15b425880651cfe001c0e880350a56174c2bb8088839f073c043c001185a021a174c4d708bd0b9e25684a70bb61f5c05d826c810f14dc832806d09aa097c043803505f103b61b685bb1dde09dc076836c85ab16e43cb80c2849b11dc0f040ed849a3b9a01cc4a5007203b413642d38b9214620e1cc95038632aa15fc14707050a5623b8d8f15f216ec2dc816c8527381c0e18dce82ef1eac036889d02ed09ce13e8f390a16096e3d5817684af2b740fc41d1a0fa0744771402388f2008a0f8c3e708fa1074758826c81cf121c72a40bb84f2030c07380ba8283179c0a083aa832b01fc094c129083d022664b81d119e1008e84e81d119e233441658ce88033168412b400f8046022415f81f48003003c02c800f0002006412180650a5a176406dc03121363b3406d404586f60f4410f4001803214a400780010526003c0fa819503e20b340228cdb0111082e1f3887505f507c60ca8023058e07d20f0c17d09e106d626981b4839f144c26a82fe8047008c0e181cf1a390076018909b003906e627784e7049104d602d806d04be06e2007c1350a52000400788730482003c032813500023e9c43940898112070c0e78d1a836b09540dd400f847e003a0cac3690386073c69140c983e20c9c45e831908060a54454408f85d23aa2007c13509da0004121837b00ca02a40d4823502ea2b1400784d9026a06d40ca83d704be13541ab84cf2142067c6a681631ec6087c39780b901923c3404781e103e20c6438d88a881af082c06b421fa0da082c822400f8352000411a907705ee003a0f2c25704d907162e887bc836b00040d49075032904d60008897003308fc00c40b78012426c02540518096063a00cc00113a5003e0008e69016e070c80783228003000402c801904ce003c09a40198032003e0078e8f00a20dfc17b819586b6073c0e28c8c80330064028c00f0a6d00660008135001e08cc00c404f8032182c2dc827d03d607b4023805080332be403d8e00801f000402c800f009e3aba007c1950f56003c11d8065201200647f481b503c900660078195047601940f182890031003e0ca800f036b00d4132805a801f003c0da809d1fd21eac0f2c19504fa29cc1458272836b003c0ca82591da1003e0ca804f000209f40f18e9b001e00d405b400f80b6003c12d8113174602e42268d0e832b04d40278528815f14040ec80af04fa18342ac80c282af0ebc361405182060652027c04f04ce096454880990d6e0794009800b1e0600047d3803d08f60144186404f8002016402740f787ee073c6ac8cfb06ee354a027c0011dde140429685d30c1a013c19084cf00023bbc178819f1d06000477785010a5a18342e885d31a9a0764057827d048e0634116807f0a7e055c1d582d30db9013e000821f1dde1404296860d0ba600dc19080011dde14046a681d9015e09f416a90191fce013c74d81b504be0084116816301ed087e000806d026a140410f82e70b81087e09a85010a5a18342e98001043e0c8675a82b5827e23aa10fc50105ea0bdc190413580023bba044c9fd1b35008e68281c51b39000611f80010a5200040118e8f026a3cec0238f3900a63a0c3a78033011104d600084ed0002008c79d8e8f027e3ce428082431d0604d429685d30c260eac15a41358002140429680231e7200047478e83069e09b479d813f026204e428081d9015e09f42e985d10c2604d41f28117043e0eb21b1c0a506b731d40e18c76869f00040118f3b02720d3c79285d104ad0d3e00080231d1e062479d813903b202bc12b85a100fd04a626580bb8b42117a011c0010ace02ec0008501004604a41a78ecd15210d3e12c802285cf00241734339883e158c22f41e190d221ac438886308060a52011c0230a520002011c24303c2000428080bb1d9a2a4412f86d106a20d5c0cc827d1a9a058c086805300660d3c011833906b6073c6a082d11a890d6e6df82d11b850ce619c82cf05962d3c6e8402380460d8a1a7c0bb046a0d5c13e8ecd1522097c00085011a9a058c086835b1fd2014c01986d107ca107465882fa83c3090c05d8ecd1522097c00085011c5a09f46a681350412000427582a70a021b446a681a31fd207841a7836283c3061410586f303c21b7a1adc1891649061643388ab11921c6c467415782ae04d20b2c25f00b502ee00080bb0a51023e04788b1113e22d47df8852817702ec12f82430352078c0c480010a02076405783570b8e0d6c22d8165002214b47f385d30ba23a0c29f837d067a0ad20b2c0bb04be06a40f18f0303520004280830c81af423c0b284010806233a047cfb7011d02ee0008529048608fc0d480010a02035c1b980bb1a9a058a05dc18903b202bc0f18011030a))) (q (ReplayFast.packedGroup 6 0x3de0b88e5508bd03b61f2833d0759036e69e8dbb01af072470240d589fe06ca069cfa7048d03267148e1b05823902062c0011a5636a40e48df4817f0b2c1628e18816f0b1c64c409d80022b345e581d5167101ee000891e80cb09bc6b0404f859a02c46db4039a0d200e2022c9c51c3d00e60008b87202e2b32011c2d11c450076237893c801f0acc0628e128003000400e800f0046225c77780ed007208ec3cb804e8073008c0078001003a03b47778611112e09f423b8007099e00f42ac82d4804700040d38001001e00740118277048a0a52011c023001e000400e89d304fa3ce414a84a9034a16140f581e900f604c42b685c506d60bdc22b4023801e000400e906904860a52007c00f016e0162007c065007202dc0fa8363008a0a24000806500720074290852308ee001c04e80230b0a3c743898485001e0bc421d820b07ce0f9403bc137027e034406982a300ed008e0328039000200742918ead004607ea04ecf3b1d1e02746e4402380460f4c44a81f3110102de11f804481531cb409f8ea880cb0074000804504ee01941ab828902d201c412c8a9080cb007402282591f5901160228039003a000429184770152019479c8f3b1d1e07d40988f191a2a0812054c045000202a40d28e8e8153000425384b1008a09f400e85210a4611dc00384cf08be02a405b81a501123ad40b88131212102de0008007003a011405b84a708ee133c22f80a90a4609f4290814706ae12c46168039034a02241b78eb502e202fc09887db1d5a098412f865317ea0a8c07b8184816f011401c801d000202dc06480658a4211dc26780d504aa0dbc03282371e31035613e852308ee02bc09e8f1c816f011401c8001016e032679c8dd3001d02de00084a70962011413e801d0a42148c23b8007099e117c05480b706060f9c1f1843b025e05c205bc001000e007402284a708ee133c22f80a9034e115a054c27d0a42148c23b8dd301423f9c0948c86808b00e400e8045027604cc13c81170151011605b8873000200742908523000e01147d5843b05ce04b406b40a989da09b2022c001003a148c29080a9016e036c43984b106f60f5c02280d5094e00e423b84d9000e087c1f383e5083e16e4173829f05e20a8c0fa80c91d520ac409880f081b721cc00080a909620dec1eb8045003a1484291800701aa0c0c1f383e31f560b9c20f40d5838e21ca05bc873000202a4258837b07ae0114253801d0a42148c23b8007092e41a42678fad214206d426a845f01763aa40a3841f0a9e15841f186e3070a0a7427680b703ee26f44e481d7139902de45688a9116e17c42ba40458002129c2338039003a00040fd85210a4611dc00384cf0ce2428426a845f0016004c7668ea9028e3c1c22b8381012100e600e80010a46011406a80b70072036c0bc40b7890a122405b403981aa09f40e780ab039e0354000801d0a4611dc01c8f1d1e32121405bc0b7023900e600081cf003a148406a827d008a148c23b800704e605942bc81770072070c7d58204839f007400080d5039e148c21d8131034a3ad20e7c0010962007429080d505ee09f4022852307ce0c0c0e3c01d000206de003822e81ab000400e804501aa036c13b80ab0002007402280d501b60bd430b900f036e121c0bc41b7803a000429081c3061e073410381f305b222520bcc5851e39036e30b84b107ce0bdc2908007045e000e001838481ab007417b807900c60004439801d008a035400088730962011400e8523201e036c21d83e5043e148461684a7075e11dc26c800703860bd4276807f061e032414f841e81b714842918007025a045417380d789da079206ac2f70962148c06a843b07ce0f941cb838481ab129c2908523000e04c408a82e705ea01fc75486f0816f1eac74740ab80623b4c0e740458156007417b8001008a1484291805908ae090438940ab847e0116022801d000214844398e7f04fa073c17b84571ba602840558f38808b007400082f7185a01140d28fe91ba6115a022c001096200747598045201e0a4c00084b1003a3acc0228467043e0bdc25385210a4611dc003832705ea13b403f8147057e0d5411480d71155022609f852f03dd01ce0398516810f23dc47c4065837e383c2448de6803b022400e80591d5d008e06a820703e6213a00ec0890046021c13e8065016e0a2400e8536816f022401180871b4a3bba032c00104fa1eac07d850104823bba011c0230002022406d806502f207ac1448277016e08cc6e641798002022401180db203e071a06dc08900ca225c398802281ab23cc0fb884c8047008c044806510e63bbc00080590a6e38341239009000e2e8c06a830701b5035675a80d5027e0f940db86131d39008e044802304ee0a2400e81790a6e00040e3c33304b22e8a0bcc1d10046185c0328e7f051209dc000808903c602dc6e6830702f23ce40e38dd302ad078e00080891c1a008c0e882591c1d0746032802305160224295889681b709f43d581e301860bb43038753041e05a2011c08910e609f40328e7f039e0004011808900023834439827d00ca39fc0e78eef1fd23a3c7078dd301b607420e7c7030039008e0118f188113090c044416584fa096c0f54089847e0224289825300ca00040d281ef013205947f481cf055a1b341d7832d037e07c44494165847e02240e786cd055a) (q (ReplayFast.packedGroup 6 0x125c276854f10de1b9c43188b7081622ba12dc523087604cc30b8fab094e11dc29080070176030c3eb826c849f00041278d3703aa3972126c02d2029048e23b8af9024612ca0f3c5eb0baa178c290824c827b184c796407180e2066a093c30f03ce0c42091c57f0af2093204bc4f5063e025a054c53316ed01fe03f80a9034e12c4759865301d502a603f81a7024e148c2908477000e06dc27281470abe02a406740eb800232fa073c267048d033e1b183a480ff016403f80e708ad01fe759807e8113148c23b800701d604f42d184b880ff30b407382f704b62fd414e8477092e01fc0448f1903420bc443f8881110a20340e685fb019e21ea044cc2d01ce0bdc12d81270a42001c07d845105e2203409182370111048e0d0861b039a07d2044cdcd06ae0ba203fcc2d01ce0bdc09385230a4211dc04484a500fe048a044c0071c1a03dc1458089036a080212dcc2d024e148c2908477000e1394073825b01ee0d8c29783a5028e1f5446c800102fa038a12dcc2d01ce139417b81270a4211dc003865301f6114412d8ea5001606fc000817d03e9096e09385210a46001c27286530faa051c1c0417d858a32da093d06900022e1c0938b390392018a093c2f70071039e073827704fa21cc55140e7890e11dc25c857b0a46148400380fb02fa049c29e80a981520bc417e40a9890e0ccc05480e683d709040f541db834601620c8c1db0321045e0ac80a680e72e8c0398116833738b40f380c2824f1f5412d411f9fd2374a071c19b1975036610b83290615022e2fa808b01c6049408f812701b1031e29a80b3018d0d0e06683c11a910c2e0a983d70bfa35a46ab42938002008a12bc2570bfe284212bc9b30bf226d20bfc3790161047612b826281ab0cec2478ead0bb60e52067c3bf0aa20aac06740c588be0a4c5d1404f823a03140d18ecd01aa3fa433880010486066401183e706a2013a06ac3ad1d9a2b4400082430332008c1f38351009e2a4420e8342818b03540bf80c500020bec402830b068d03160d18ecd047e066457c839d1fd219c44e98805004641cc41e804f83ea013c062439d95f240c41d6417f846a090c11f80d50346001c2e985e3073a412c08584ef09ce04c40e881ef07c6274c0bf8804873b174c11a824301aa088c57c8569075a0e7421b43ad8002201206ac1c50c46184c061800101a90ea60008922830b061467a42c999860b2465b43a385660754699419b8336327a161c2c3128d0e464b88a82867f07441d64191997e0644677401d803a36e42318db685d725ec4d3898305d6267218bc125014d071e00d833f038d05fe2dc830302fd05560aa815910a900966988e371aea009472140a599ca029466041f7800207da0f9c00103e5074e00081d2841f0c5c1c8409d800e083a01cc0390139079e26881e686b708d402c43418682150a161c9b1080a26d202ac7d100aa0b0a195ccfd1ab60d946a7405586560152052c0a518fd079e0f390a083a3174c1ad413b889e04ec0e843a19d520c4428382ba8087010c812427384e6390a1b6c3130cba0db2012c0251c7d0e6e04d85031d510e66465831b11710e461878311008e0e4a1c7cd6d1bee345c6fd80251bfd0e2e7258d7b06ca397a1c1ccc719820d7465e429f801a4262047c0210136023a011c0231c820a7c70d436987ca11f41b4437f8c1e3db2166cceb19a60b3467a437b87b23fba0cdc19b19290dce4dd89b50822251a0e7c239039d0dbe0168c82864b0c9432e436d86220c3c04f8938864b08d483b4307a19232ea167c78503d90b2e18382cb064a0b3c66543258596339a168c327064a220a04dc09b102d0b2e16582d1199d0dae11d83e686d339e41fd436793361e3c43e43638ba6176c2f180c886b7176c2f185e701910d5e0098a9083a7056c0e943558e2219821a9c00d21150d3e6478ca5039231e203fc14700fd07a625a8ea481cf039c22f806703d10ce6280820486672b0403043238576321c806430d862a027c7b8430799c633bc1668ccc85fb00040fd42e989121572043c08707a60f044d3417f818605fc2b442e7998a0b6664781d518f10b5623c8a128583140c18742bf936a0cac442422388aa088a156c501000e139403f8249031a1252089c115022602e2149c59d0279083610682928047214415680231c350ab6165829f859e391207bcf5f01ed0836251820d144d0a4e10689968517050406442898e864062139cd7506ee3922138c2c71c65096e2ed85d10b0d095617e89c284a713544e1422f80720d1a111c44709e1087e2818314841f1f4c0f7420d8942127c4cc420b825e08c2008c0070021081e3e28270839700040e541af864e06ba102d0570fb507fe0a88ebe80ff001c03f40d181a21b4a081c1750205078e0f1857683f7244465f41f79ac235b40e48cf6837b06f410041f39b5238940ea8d2a83e300046b08d7f03aa33da0e1c007038507ae35c899110fa07fc4bc41db87ca076c1f341e9828e0ea20f1c70d07ae0f443c841d7875e212a0e8c1470451073e83b81a8838f1f341d441c38f9e0ba20d9c4e90c0e138c2cb841e81930ce406140bf8a022522022c0c9017e01120d0c8d3197d06460d08c96830b0b1c66f417782ea0644081cac5020504ee09d8222804b0d7c01241698bea3bfa0b2c60d00020354296412981961f0208ec0011205) (ReplayFast.packedGroup 6 0xe2c1af83771ca1032619281a8807300e4064405180720142091c0390245022601c8088819f00e406740ab807202aa027c039009d031601c80c483c300e40f041138072044a0fec039052907a601c8344809700e4025409580720252051c039014505ee01c817a82db00e40b6406b807201aa086c039021902e601c80b883bf401419d83fc80c314a43068eb700c20874071c585086d018629484b100b201842948da503be274407188fe83bf077c0308529096207a44ca80e311e907a60fe8cba83bf018429484b11162016442980e387a6161467140618a52125c2588da5095612943068eb70a56077c00387cf00c207a401a826280c312c402c84970b0a08ac15480610e6e038c47a8975131e26441e686c08457016422b41df80b202fc32e8193207e00240f4822b03be263c1d3899283bf248c0fe81df19aa0aac4e4422b911622a4456844905561b0210ec2e1064e1cf210cca5914ce286c1f08960815b054c056419b85a2220419489b2813b375404e40fb807203ea04cc0390c2a3ad404c819a842f066402c892a824f406426a8126833b13fc80c830c8303191431883171a9101be18e806e821f085c7c540dd829a043c326864f0c8218bc18b80dc82eb11ec1538cba829714cc1b280b5071104ae03e894481ff016448140b382a634946a44063950a32ea01cc00117a22ce4582802b158a11cc0598bc9033a1c7c3318715175214d401c854906ee2f0a01cc56b00c6119c01c80ff177a2b140598bc902ea09ec13b82470352050c5cd40ff958a2ce40598bc9033a2c14015871f0cca18e432f86cb0a660d9415983371d8e102c5e140b380c6119c5c88aa280c72ce4582847304f609dc1b88063179202cc10d86630e2a2ea482f856b1546069c12340b3985a11d2031cb39160a00ac562819d0e3e198c38a907b175100e603180790071017e1bc802d051a14d405982191e02087412685af0b561a9c354814b01fe19f438a9029205e417c0658fb10aa61a3c349868d0d0e04ac3a3822b00be13040c042798002331a12dc5351cf5094e2c2807e8493240c0d68922845f01fc25d421988d6152c7918f0080a308b40284129825232520e3c199038d07461b68c34838f0164642403b9ac203c401d8c2d1af900ee048847314ba35dc1538d7b06a2071c67b802702e60acc32f85b10d9635fc1788d73007635ba0e3c2f305ee35d46b98d7f0a22130c2d88219124d050e52e844320e501c60a18070836700340e341958ac214fa0c2c6131d6d03561ec80d4828313ac15640f7828203da0b8c22f138505be243833282a314b4001852a828b0b2465f40c382a206543048151036605c482581310c2e13bc267816f0186178c0e8824907c60d4483482610b8e3c0c0a48ea906fa05142d4899f016e31cc1238199056605e60c28cea816f325405b8c928187030c0bc416b89aa05aa061c60902a206cc0b890690186098427784cf02de06ec0a487d306fa0f120b8c61709de133c0b785db0bba16742cb81bb1e062a440b88313002612d41ec82b7092a06240c6824684530cac114809106be3542114c35d06ee33e20dbc951036e35ac1af8dd6836f0d741bb8d64836705448348295032b0f7c0bcc26102e3171c7818a9102d7002c64541518216133c414803d08f60b2a0a4c5c71381051e0d583ca814b121c00180a4819313bc2cb80c882772b7412a413384a60bfa094c02b191103c60cc805881771224052c17900fd02460008d80811f000c02785d90bd614b2033c20110b215bc06d4025816236ba001c07f075e12c423b85210a46136400381290006002c009801b09da06dc0478f0700ce0bdc04882f106fa02ec003813b0002009461688bd02d6029418c83270366054443240a5814a0c74435840b1c760c1471740a592b222fc20580a48177004c00580f118c604cc0b883e480cf01fc2918521096204a400181b7032a13b413b82790072020c1364003825212c403f83e7036e051c03384ed0a42148c001830304f209b2033c477094e0bc4003807f06fa08a4151835109ca04a425885210a460f9403387cd017605240df82b104f906ce2c6840302d1051e25381b7028e148c290807f096204a44e3825b05e206cc1a884e508ee001c1f28067067a02ec0df827d85ee04a413e81f5117a0004032838f039222ea13ec00100ca0e3c0e48d368367148403f880d1d520ccc1cb813902622dcc1c24149800e129c23b845f025212c4290852300fe052403c82f700c6065618183e6829304a4258807f07ce052400384a708ee117c2908523032a0cf419f82b90366096e415830283670a8c178905301e1065609484b107ca01fa0a4c129096201fc1f28007094e11dc290852300ce02ec2768f20828f04a425883e700fd04a6291843b026604a425884a70c2e3eac2908523000e01fc1f181b308ee06541364129825230b40008cc08253129c094807f07b2148c21d8131025a185c7d58477000e133422f8ee509da09b400c84d5168e0c8c80c412984b6176c2a78523087604cc09684770a42001c1ff827d09da13940db824902520bdc18141298a42148c21d8133036e051c0988ea90292185c7d5807f075e12c424b8001004a0a2c18e81290dc61cd4482412993f204a448d428b863a2854507840b129909f6291843b0bb604b41ff81490c2e3eac03f83af0962)))) (q (q (ReplayFast.packedGroup 6 0x3ea069c199006a3834067805b04be2e8a067cc2d032902fe0ee830e815b30b413c409980b20b2a04ac0991d1d024e10988c280bb000c0d4404d98523c1c2934017800e1f3c27f8f07009a005a024c0bf01a500de2948003800212c40568049006e082436b805d0c263ab409784ad094e000c00381850126054422f80f7002e0c0201bc4b1015a01740248003034a069c7598653000e089c0d98095006e0ce412a40959d66194c003822703660a8c19c8132809312c4001805d094e12b40568049044e033c10486d7030a184c756812f012a0eaa067c0030962017425384ad015a01241c34095a0622442024c0070dda0bcc7598a250ca601240e18455067a275c04a80ce80931bb47598653044e001c0d9803500da078c0108049006a001c329806d0f9a044c02d40ad815a017400181991bd2395c6d98d790a1e0bcc71c8e530986396406ac46f043616c41aa40ad80ba000c6f4805d006207ea04ac137025e04fc06f809480bb000c0d3807b00ba000c17c84d500ba00040d38923015a047a05ace1d016236c202ec0d701aa12b400180d90dda0d441be8035033200046bd8db51c9611bc05a8b7500ba072a06cc00301aa093a06bc0d50006000472e40d5834e12b406a86ed06a20df413c80d7033200046428c8f018f00ac06340d7800232f206ac1a700060312063c21b0cca18e432f86cb056607042058ec68153086c33187150cbe1b2c23980b50a660cd436d80a8818b000417340ad896212b46e340ab8c260542018c00700623b3484d8703021a0894010405f8206064a01dc03b00bd028e10781a8813f000406d404b80a2012c051408985ee022204ec11304d9024604f8f748113094c0b2407581aa174c2e881de80d3000c044403b80021e7a00ec01d007607ac121801c80c7054c37e86ff0c8218bc0708125015900ee01d89cb0482007201dc88f1202054c00e827f05021a7435086410c621a5c01d834313ba0f740318ec513b200741ee904d02162f5c4a5833113ce277c19783f080c7223c194831d13b2042c031403b911e24040d889e0803b2794480888f003a2764046831d00760004056862d0c821df411989be80772794447801d13b20c7448089cb004f0004185401d93ca00744f2802713c201a44f18091007601d44bc4091911e17ec82387050d461d7c14389ca80eb27944f0888f035e0aa408089bf0946056c2fd890107ce1d4476189dc80d313fc01389e1111e2794034861502a225e408089bf1f4e3adc1b5807e80d327944e5888f064e00045224027804e185c4e54027804e09fc034806380c6279a034c9e5111e056438586a11f9e252c447800100fa060448040639396278c4478fab17ae00044a583f313bd009e4478027139600ec4bc82150a1e12ec4f2849f01e2330a01dc9e5111e08e44df82e31201009e44789e501b2240200ec3d71201003e00e800f00020e2c1158d7706ba024200ec03b0c12007417882dd001e0d44013843706920e5c03482a705ee05ec1ee85b7000232140bc837718fd00ee304801d05e20b740078351004e10dc1a4839702f60f742db806900020a9c01d8c8506ee05e201dc01d09da003c1a88069054e030c01d81c9195900ee007835100d200041538c8e804f003c1a880690dd50076007835100d218243b08b9f0dd605ea00dc1890139003e062817500d23f3c0b086090b52003c25a86ed170a098401387610b7a2e7c121801d0035009e00784b5028d003e000818d018a182421b806305e20bdc2d4806902ea009c273800704c216e40738199001e030c0d4810308be14c401d837d06b2083c03881f4807731cc0cc85a900ca11a438f86630c3e331a007c03b14ba3b341378a9108d200ac0b986630e2a003c06b8d3c804f36dc7318e5b1a7211cc0138d7d1406031c70a40638c1210ec0988437018a05d40c68069000e3f3c0b085a90ec216f45cf828304c2166403a80ab13a604141a98b3119b605b4249818f033206dc0318d7d1b6e398c14c8e4c836f0df40bd416d8352039a082c6090b7a09842cc8075173e3c5c0b840e3858e34b203ac1bf0f5601d417f40c5820a182407180c4805300a410f40c580d218242cf832d000e30b40b680c5032b0bdc03d416d80d218240b6859d032a0bc478189c2832b07f417f418d80d2001c304843b025e06542de8f17050608d402c8231031a06d403d419583da08dc304843b025e10dc03481b7000e058427382f7037208d47778059018605c442c85dd04620e44246837d032a117a0f6c069036e08d439d41b7800e182427681751e2e0a0c21d8489041505d65528642828f01a47528009020a058430482f1170a10dc21d83dd02620e840388174820b182455285ca815714240f6407180de0e62034c00109de11e443c86090b7a16745cf8761054a0a84222846108863f3c0b085a900e2006c1a98b310b222e8c03480ab02f60b3c0c98217070607ba00dc589020a270c716801b02f606da082c105134626244a18991028e270a082c1c7042e010c6398c79198e330408280c7196507be4d18367132101c611a8070836f08ac0db822903aa35fa038c44308f213bc150800100e22e7c1528fcf13860d4c59882cf032e1d3c0d44071833218242de859d173e3c5c3b085a90f5606d471680711e06006c0f7817b034631cc10381f1045609a41d180648457) (q (ReplayFast.packedGroup 6 0x1c27280a500fe02ec129806901a20f941f388df012a06d402282f705e201dc43b409981320004022c0db035a044402240db80b2029449140d388f20412060c3dd093502fe1b0860d009101d61448047831e011c0894067835a02fa011c2410046185403f852d09fe3cb40008025087a3bc403a82f509aa01fc0334075804601fc03a40a39d9a04340de4023887a0004099802305e2034c06b80a28047036c21e8023000204cc277800705ea03a403a40a3818208e405140e98b3e037416040db804609740a4829301a216dc0b840a382660c4c06d80a2804710f40008133004634fc07a402381d2000423d802281eb03a421e800100460bc4189830f055e036e0e780c080eb10f411f80db000204d403a40e980fe20a40f384cb01f6021a06dc43d047e08cc1208001045e01d40998049042d030606d8075823e0092031c0c100ea220c031826504b22514095898b0c2e03a44d98ff90791018e00080c1110623ec03a89a3132e407425b805913661a8432880f5128a0dfc0318545198d03d6209807d1001030644188fb02a601d44d189b904d6251406080f5132e09844c58001025603a414b810681eb090403189b904d6251403a89a30c2e26cc15e88fa819b05340ff8eeb019901d6078819b00ea182407a89a907b210da07ac07500b223ec0b083c101ea018c1ef80ea81eb1b6c4cb40758c2e12d44cb806311f601d436d89a880eb26e407a807507b226bc676840b128903d60008059198101861cb806120c503be157887681bb121c06c40d1890a0362066c41100fa131a010c021030e0812063c35d018d02ce001819c80a304dc028409782be03ba017c02f113501d61ec8074811b0dec1c3403989ce00e2045c00110b101b60468a3080c7018c4da86170002025c03189b50116003c036408b9332022c4db8063136a043c47e89bb19da0ebc0598884812f022c4db83291109022e03189b501163eac4a3408b81fa2664000808b00c7018c215809706e626ec4a3888501ba074c7a48121071a1bea04bc063128e221403e80010856025c12b86d911f9025e4428063128e01f40008f5113423f44317869f050e099c4cc406380c609944cc815d000210ac44282bf04d626ec26e80cd0f96025c74b8f73134226944d882e507f60cec220406380c626da066c0f51ee626c2031c8fd000204fc066899900c6185c4da406387a6018a066c885000206c4045c9b5019a0342031c88502a6000409f894700fa0604350806305022662031c13f110a054c30a8617136a0c9c031808b085e26ec08482c2827f22147d589b5064e022c13589ba819b3acc1d783d911fa00044d580cd0f810376193888481a3251c4d2888501ba104c2048faf0c2e26ec4d8812d133213b400789d517ae0c0416d89a100f20c7406840dd934a251c47e861301ba03a44c684370c2e0ebc4cc82610c4a26ea06ec9a5128e23f430980dd1362185c4cc813f13760426276876081bb26944a388fd018222140a680dd137613b40b0800f13321b2417c807905b6042432486e50e5616fc35e40dd934a251c47e80c1110a051c4cc843d075e01f406e410f937626644a389b70286043c000814f13422f5c0a389b0829f0c6c13a41479f161a8434b814f081623c47b383e109b20b6c03c82fe828726644da8373028623647894143936e251c4cc89bb136a050c28a8af2828726dc4a38999137626d447e8373029e236408782d302d1043e4a389bb133222144db83290286043c3c786a1134218c434b8bd70dd226c44bf8f6705b60c4a059c6cf06521e6409280b28287050c24f88d904ae26d482386fd0c82051c24f89b50286083436781b0828f3ca41198986828723ec24f88fc827f3e2c7e9876a826b0db410b4133986a009208fc19b1f9a073208ec2f50625044e32e89490629043601982af1d9a078a078c0010049026e2d883e9082900960128e4880db01b461680f0804b32ec6d78473004a39046ba809b033200ac1b88c2d1c8a15bc08640f1804a008a036c1fb004b32ec078806d004a01b470d8d7506f23922036c27301e235d46d78e490436197c33481db1bde01b452e8143088a11ec714818303b20472036c0f100da390a012c0251c35043638f86630e2a417c7084105890e016a080c0e7185a121c1d440f7851e1d3a073c90b0486363a06dc21703a20c1a06cc47700b5035e1478cda81a30564046881b1eb102b6017836e805b00b40158c908137016465d4087889a111402d4073a106086a036ce3f1c9236bc0638d7480c300541a5405b8972000c259401b85e6006c02d80030486034a02dccb505e600d423c81dd017e3aa40b78f35000e026a00dc06d015a0bdc179808700b6006c25d850f0002390c71b8daf1c8e35d426180d48037016c04384791b8e018417b8035000612cc196859f00e6006c12f830880e704d40fc405b810e0184616806d196a0bdc01a80d100060cb402d811504be01cc03d405b80b601ea043ccb5096a01b412181cd00c20bdc07d87ab03f101860368cb505ee11e424180d7130a12e400387cf0a0212d40e68557048208dc03080871f6e0baa06bc4790006090c86640d181a214ac30981cc81a3084c25d409b81a2026a069c4790d623dac25940cf819e0c6c49f8a29150e20fc53b40cf923a2854527883f147901b60698035019e01b4716805b0682) (ReplayFast.packedGroup 6 0x270a005c1a5000608cc80f8f04801300b46b14005924a006400480630016286c0088a67001a0014009896080330024031800b143610f400488cb001a299400e801114ce17c40028961029a0ebc00c401d8012018c4fd8925001608cc50d40118012018c492800b04ce286a006c00d0482286a006c00900c6002c4924009848600040084005924a002450d800b00c6090c0048a1b000a232c0138a64801309ac533800d0be20022006c925119609041198a65047e27ec1c88e94801309045324005919600340048a1b124a002c03188cb06fe00143b18010800b09ac53388cb00de2f5c52c858d0012286c492837f14ca33b41f1823d1eda1754005806302be05640509019000a0e7c08c80b9140e03943858f8d0d32032c34589fb04a206ac80d4009803e091403188cb001210f40378111047601d410b400980c6002402c8055047627ec144801d008e13ca00fc8cb003e0584006401f94ce099453285f1119624940a98961002610f411f8233075e27ec00cc391095d004e4658a5f2126033412c8a06802308fc50d88cb02b2299457f869d0c82249400580630efa08d44fd400b91960844005801912c2004c0084019919608440ac8fcf14ce17dc142869d0d4219043188ced075e038409280a7000601e40cc805901890046465821102b2015c4658019042203f413f8117024a004408583af0f810066108800a802701f446540119436086408b8bd700d900361938a5e801706c452f40098482007a003c65d1245000e00680090032000c00380110759001e00c800900061404006808f1cfe002c00380850002008414f8902801b0bdc006401180320024001800d05be0322006c00b003200240018243011e188c0088013001a3eac12f81a3055e00fc020810d1db221dc1004011801200640478cdb001b002400c805d011e000c311824300163eac178824b18c6037c74181d710ee1b72005c00909da0064004800b011e0a4400080090016006400189028017002400c80030c460714003847b001a184c055813d0236185c21d8437025a07942a1800b1d4a0df429f400d85ee002400c80030c46090c272800d034600cc029829f00820ce407780a2801b0024272801904860bc417b80030c460174006819f1d0608fc078821d000232146608199016e0514859837d06d20d446638c6d015223b2006c001069d00260008025001a002461a8019046a008c008400d801230d41788313003208d400680d70352032410740238032069c02782f501ed0046006804f03520bd41899077041d003600c8243000e069423b80e701d203448668fe915f20bd426a817080130064011847b001e0bc452a84f11a7e2be401482a71d4a0024021800d002207a424d4011810e0f8c36b86dc801b006401182f7001e0bc430b847b09e200f457c8029054e3a940048a551a7e088c00680390182021c0d48235032e004409c81e480870aec15c80c10626021c064403986fe33b47b68f6918c6092c1f185d3069a3aa43ad40298046003c23d861709e212fc1118af91a7e00f417882f7000e00640cc8351054612d4043803919da025c1ec837d07362b1c0008065004a080c01440398046003c23d861709e212d40438351097e2be469f803d14aa0bc417b80190332079409681390872000475483d906fa0094563820300ca00a6067809302ce027c0fb808b093212742a0903b0435008e01180491f9e010c085904b0262030c00c804b0c1216a4022800704860f8c0288029000a3ce401c804f03522cc41c94051803206640388101075a04a416b82cd072e0acc0588e6a809700041ba404380923f3c00c81a70085012600c8af901ce013c018801915f2039c02481a91d060eb2024caf901ce01247b685d50032013c17a80910e9e0c4c064830e80932be4073801900860eb4027811d0191010e0218018808b08d400c402988ee048c06e859f0c1200a2011c4b500462be406c82230c2e0e1c1ec804500620bd4025843b0ba201247b4808d002a02f2024c04904d9012e097813102be0274024c3531ec60232022c4b500462be406c804f0031010e7669007009d008e00781fd0b723f3c3048019009e00c4598810b03520f6408180bc8033008c00c8001001e011407f40198086006400080230c1e0164024857d03c211ec1244049886e008a021c0190976000402182f701fd010e00c80590002092423d803d069d00660118fab09da184c30b8faf025a006405d81c51e5a017c009867103c9006601186171f5613b413680231f5e04c475a812f025a184c759861709d6139400380430b0a0f7c044811b003205ac33840438642091a011c0f100d201dc033807f039a085c3f1802309d613940e280af042e016402481570282062c0c8402380ce01fc0e682170fc601dc31184eb000e010c30a8023017e046c116823b01da0daa021c06700fe073410b807709ca012c02190a1037619c407c816300a202e2021c06700fe073410b87e300860bdc1d6404b80fe019c0e68077012a085c025804304be3dda025c1150095010e10b800105f6010c1a7409581fa085c2768001026e04e4079809d05f6071c0218e91198e32cc660837704b6088405f407f80ce01dc31184ff06da037c14d8fa7056901de0338c35033604d4034c06705e2000407f406788ee01a461a811100ce0bc404c40698002))) (q (q (ReplayFast.packedGroup 4 0x1c505400b998a30b402c81991afe39846dc802b210a3984012800b055e09c2005ce251afe3b2c7324007803200440058247000e003412c8f03000e000c17f400b80260d6c11980110016006401f88df0ca60f9407540138022007c0098007004d004630680170082004400c800b00360734078401b802e17742808047042d005e00880430032002c07881cd0a02177461680010b0a011c0d0801b002e05f200dc00700060952008c60d0065002e008801f0c26001c001802309fa002a008ceb30b0a007a005c0110601001e00c8059003e006c00c801f007216140018007048e000430a826500662cc40268922800f007c01c80450a5e002c00380370b0a0f9c00c800305f20e1423e83590039001e00c803f007a0bb400080068017002c00f4045807e007c01c8585046608c4022812f1f5d00e60008039003d011e00c860d046e05da022c0190101010e3068022802f11e400b40418006149a01fc003044d00f60018a24807711ac01d402f805e239c18e8a4c805f0ca418d88c4801302b401780088073006c0fd40378106058c035401d810e0074177403380063ada016ce611cc616c472d402980e610fc06a402780060c02011c0030a5500867f48132803f000c294401d816612ea00cc003006d004e23c8dc6802311e402d400d8006) (ReplayFast.packedGroup 3 0x2c471383510856002c710809b01190046663801120ce0df46428c8f1982031c65e4011806a0b62006c02503f6003406981fb004a00341218018801b05f465f4007801a001c481400d80060034007c00f018900360038011000601ec09380190486034a003c00303f601ec0068585000e021c09d4007800e0082002c0070009006600382d4802f001c2cf400f802e330c00c82f3004a000c0058511198e323c6608c850052066410b836d001d006600180190015005e17980250006002c15780d7001e005c163802c801f001c099800f000e00ba00cccc70b62330200bce350b6238ba009c007022100460038132801b)) (q (ReplayFast.packedGroup 2 0x1e003800980020012003c001001630b41578fd5004a038c0ea89ee800b00144818003001d001600380030016125c012800d075e1614009801703320044491846d191e00240b9865f0cca198c36586f50e2a0054030883d000a0ca411f88cd115602c405a81550ae6052c6b84015802e0d441ec9061002a) (ReplayFast.packedGroup 1 0x600040028031000e07cc4e181ab0002002c00480590332081c00681f102fe340459b803a801b00046d381d51a51))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23633 : (runProg 6 (evenMask 217) (s23633,get4 s23633 0) p23633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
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
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h4 h22 h36 h72 h76 h88 h90 h92 h94 h100 h102 h104 h110
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4541,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1191,Z5645,Z1191,Z1191⟩,⟨Z2349,(R Z6566 u122 122),Z2349,Z2349⟩,⟨(R u63 Z3273 63),(R Z7408 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4780 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5867,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u49 Z2610 49),(R Z6729 u4 4),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,Z7788,Z3559,Z3559⟩⟩,⟨⟨Z678,(R Z4959 u76 76),Z678,Z678⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z6104 u74 74) u82 82),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 Z2841 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩,⟨⟨Z937,Z5221,Z937,Z937⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6286,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u92 Z3115 92),(R (R (R Z7094 u74 74) u88 88) u122 122),(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4660,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,Z5747,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6607,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R (R Z7527 u88 88) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z346 79),(R Z4834 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1755 102),(R Z5970 u4 4),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2666 36),(R Z6774 u4 4),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),(R Z5037 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2039,(R (R Z6155 u74 74) u110 110),Z2039,Z2039⟩,⟨Z2886,Z6941,Z2886,Z2886⟩,Z3831⟩,⟨⟨Z983,Z5290,Z983,Z983⟩,⟨Z2229,Z6342,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z7197 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5830,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7547 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z472,(R Z4880 u72 72),Z472,Z472⟩,⟨(R u36 Z1820 36),(R Z6030 u74 74),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2701 49),(R (R (R Z6802 u4 4) u88 88) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3683⟩,⟨⟨(R u79 Z752 79),Z5058,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2115,(R Z6194 u82 82),Z2115,Z2115⟩,⟨Z2966,(R Z6994 u104 104),Z2966,Z2966⟩,Z3876⟩,⟨⟨Z1075,Z5439,Z1075,Z1075⟩,⟨(R u36 Z2251 36),(R Z6383 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3233 63),(R Z7252 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4753 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5848,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2541,(R Z6696 u110 110),Z2541,Z2541⟩,⟨Z3491,(R Z7564 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z590 u4 4) u28 28),(R Z4899 u72 72),(R (R Z590 u4 4) u28 28),(R (R Z590 u4 4) u28 28)⟩,⟨(R Z1896 u38 38),(R Z6076 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6863 u4 4) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3722⟩,⟨⟨(R u79 Z794 79),Z5175,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2144,(R Z6222 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1155,Z5490,Z1155,Z1155⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6438 u89 89),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3256 127),(R (R Z7288 u82 82) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1195 22),Z5694,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2355,(R Z6576 u104 104),Z2355,Z2355⟩,⟨(R u127 Z3293 127),(R (R Z7470 u104 104) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z300,(R Z4800 u72 72),Z300,Z300⟩,⟨(R u94 (R u92 Z1644 92) 94),Z5915,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u113 Z2624 113),(R (R (R Z6741 u4 4) u74 74) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R (R Z7831 u104 104) u122 122),Z3578,Z3578⟩⟩,⟨⟨Z693,(R Z5007 u76 76),Z693,Z693⟩,⟨Z2002,(R Z6131 u74 74),Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R Z6912 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩,⟨⟨Z950,Z5251,Z950,Z950⟩,⟨Z2189,(R Z6298 u89 89),Z2189,Z2189⟩,⟨Z3124,(R (R Z7136 u74 74) u122 122),Z3124,Z3124⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),Z5751,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6620,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,(R (R Z7532 u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z375 u4 4),(R Z4851 u72 72),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1765,(R Z5995 u4 4),Z1765,Z1765⟩,⟨Z2682,(R Z6784 u4 4),Z2682,Z2682⟩,Z3637⟩,⟨⟨(R u15 Z737 15),(R Z5042 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z2049 36),(R Z6164 u74 74),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6946 u88 88) u89 89),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3848⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5300,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2238,(R (R Z6350 u88 88) u89 89),Z2238,Z2238⟩,⟨Z3177,(R (R Z7205 u82 82) u88 88),Z3177,Z3177⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4730,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,Z5834,Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6672 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R (R (R Z7551 u88 88) u104 104) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z512,(R Z4885 u72 72),Z512,Z512⟩,⟨(R u36 Z1826 36),Z6043,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2727 113),(R Z6839 u4 4),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3690⟩,⟨⟨Z758,Z5091,Z758,Z758⟩,⟨Z2131,(R Z6199 u82 82),Z2131,Z2131⟩,⟨(R Z2989 u26 26),Z7007,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3881⟩,⟨⟨(R u22 Z1082 22),Z5456,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2255,(R Z6390 u88 88),Z2255,Z2255⟩,⟨(R u63 Z3238 63),(R (R Z7258 u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4763 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1542 94),Z5853,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2545 49),Z6704,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7740 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),(R Z4903 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1901 102),Z6083,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,(R (R Z6867 u4 4) u104 104),Z2790,Z2790⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5185,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2148,(R Z6228 u82 82),Z2148,Z2148⟩,⟨Z3068,(R (R (R Z7049 u74 74) u82 82) u110 110),Z3068,Z3068⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1176 u88 88),Z5495,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,Z6536,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4634,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1199,Z5728,Z1199,Z1199⟩,⟨Z2364,(R Z6587 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3297 127),(R (R (R Z7494 u88 88) u89 89) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4807 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5942,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6754 u4 4) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3594⟩,⟨⟨(R Z697 u30 30),(R Z5011 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z2025 u104 104),(R Z6140 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2871,(R (R Z6916 u82 82) u122 122),Z2871,Z2871⟩,Z3813⟩,⟨⟨Z965,Z5261,Z965,Z965⟩,⟨Z2211,(R Z6322 u104 104),Z2211,Z2211⟩,⟨(R u63 Z3137 63),(R (R Z7166 u74 74) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1393 u89 89),Z5820,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2477,(R Z6636 u104 104),Z2477,Z2477⟩,⟨Z3397,(R Z7536 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z406,(R Z4855 u72 72),Z406,Z406⟩,⟨Z1809,(R Z6007 u4 4),Z1809,Z1809⟩,⟨Z2691,(R Z6791 u4 4),Z2691,Z2691⟩,Z3654⟩,⟨⟨(R u79 Z744 79),(R Z5047 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2104,(R Z6170 u82 82),Z2104,Z2104⟩,⟨Z2912,(R (R Z6952 u88 88) u104 104),Z2912,Z2912⟩,Z3861⟩,⟨⟨(R u22 Z1031 22),Z5305,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2243,(R Z6366 u88 88),Z2243,Z2243⟩,⟨Z3194,(R (R Z7209 u82 82) u88 88),Z3194,Z3194⟩,Z4178⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4738 u72 72) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1471 u30 30),Z5838,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2532 113),Z6682,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R Z7556 u88 88) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z551 79),(R Z4889 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1835 36),(R Z6050 u89 89),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2739 113),(R Z6846 u4 4),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨(R u15 Z762 15),Z5145,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2136,(R (R Z6208 u82 82) u104 104),Z2136,Z2136⟩,⟨(R u63 Z3024 63),(R Z7026 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3885⟩,⟨⟨(R u22 Z1089 22),Z5460,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u36 Z2259 36),(R (R Z6398 u88 88) u122 122),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3248 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4767 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5857,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6712 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,Z7754,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z646 79),(R Z4920 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1956 102),Z6092,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2801 u86 86),(R Z6876 u4 4),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3745⟩,⟨⟨(R u22 Z877 22),Z5209,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2152,Z6234,Z2152,Z2152⟩,⟨(R Z3094 u28 28),(R (R Z7085 u74 74) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4018 u72 72)⟩,⟨⟨Z1181,Z5591,Z1181,Z1181⟩,⟨Z2318,Z6548,Z2318,Z2318⟩,⟨(R u63 Z3265 63),(R Z7380 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4646,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1247,Z5734,Z1247,Z1247⟩,⟨Z2401,Z6595,Z2401,Z2401⟩,⟨Z3317,(R Z7522 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z340 79),(R Z4811 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5962 u4 4) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2655 36),(R (R Z6761 u4 4) u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3614⟩,⟨⟨(R u15 Z726 15),(R Z5032 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z2035 36),(R Z6148 u74 74),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2880,(R Z6933 u89 89),Z2880,Z2880⟩,Z3827⟩,⟨⟨Z970,Z5266,Z970,Z970⟩,⟨Z2218,(R Z6336 u110 110),Z2218,Z2218⟩,⟨(R u127 Z3152 127),(R (R Z7189 u82 82) u89 89),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z88,Z4706,Z88,Z88⟩,⟨(R u92 Z1425 92),Z5825,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6652 u104 104) u122 122),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3418,(R Z7541 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z426 1),(R Z4876 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1814 u100 100),(R Z6019 u4 4),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),(R (R Z6798 u4 4) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3666⟩,⟨⟨(R u79 Z748 79),(R Z5052 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2109,(R (R Z6178 u82 82) u88 88),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z6956 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨(R Z1070 u86 86),Z5311,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2247 36),(R (R Z6375 u88 88) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u94 Z3212 94),(R (R Z7213 u82 82) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩,Z4206⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4748 u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5844,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2536 113),(R Z6688 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R (R Z7560 u88 88) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z569,(R Z4895 u72 72),Z569,Z569⟩,⟨(R u36 (R Z1844 u4 4) 36),Z6068,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2753,(R Z6851 u4 4),Z2753,Z2753⟩,Z3716⟩,⟨⟨(R u15 Z766 15),Z5168,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2140,(R Z6215 u82 82),Z2140,Z2140⟩,⟨(R u127 Z3049 127),(R Z7030 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3978 u72 72)⟩,⟨⟨Z1129,Z5481,Z1129,Z1129⟩,⟨Z2269,(R Z6416 u89 89),Z2269,Z2269⟩,⟨(R u127 Z3252 127),(R (R Z7283 u82 82) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4362⟩⟩,⟨⟨⟨Z247,(R Z4773 u72 72),Z247,Z247⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5863,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6717 u4 4) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3542,(R Z7767 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z658 79),(R Z4933 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6098 u122 122),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u63 Z2826 63),(R Z6895 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩,⟨⟨Z924,Z5215,Z924,Z924⟩,⟨Z2156,Z6260,Z2156,Z2156⟩,⟨Z3105,(R (R Z7090 u74 74) u88 88),Z3105,Z3105⟩,(R Z4034 u72 72)⟩,⟨⟨(R u22 Z1186 22),Z5630,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2342 u110 110),(R Z6556 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3269 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1192,Z5647,Z1192,Z1192⟩,⟨Z2351,(R Z6567 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R Z7409 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4781 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5869,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2621 113),(R (R (R Z6731 u4 4) u74 74) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3561,Z7794,Z3561,Z3561⟩⟩,⟨⟨Z684,(R Z4980 u76 76),Z684,Z684⟩,⟨Z1977,(R Z6110 u74 74),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6907 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩,⟨⟨Z940,Z5243,Z940,Z940⟩,⟨(R (R Z2186 u74 74) u122 122),Z6288,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u92 Z3116 92),(R Z7131 u74 74),(R u92 Z3116 92),(R u92 Z3116 92)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z35,Z4662,Z35,Z35⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6611,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,(R Z7528 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z349 u72 72),(R Z4835 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u102 Z1756 102),(R (R Z5974 u4 4) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2667 36),(R Z6776 u4 4),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3619⟩,⟨⟨(R u15 Z734 15),(R Z5038 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2040,(R Z6159 u74 74),Z2040,Z2040⟩,⟨Z2896,Z6943,Z2896,Z2896⟩,Z3832⟩,⟨⟨(R u92 Z1004 92),Z5295,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z7199 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5831,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2525 113),Z6667,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3436,(R (R (R Z7548 u88 88) u104 104) u110 110),Z3436,Z3436⟩⟩,⟨⟨(R Z480 u26 26),(R Z4881 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u36 Z1821 36),(R Z6036 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2706 49),(R (R Z6803 u4 4) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨(R u79 Z754 79),Z5066,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,(R Z6195 u82 82),Z2116,Z2116⟩,⟨Z2976,Z6996,Z2976,Z2976⟩,Z3878⟩,⟨⟨(R u22 Z1077 22),Z5443,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2252,(R (R Z6386 u88 88) u110 110),Z2252,Z2252⟩,⟨(R u63 Z3234 63),(R Z7254 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4757 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1536 94),Z5849,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2542 49),(R (R Z6698 u110 110) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,(R (R Z7565 u88 88) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R (R Z591 u4 4) u28 28),(R Z4900 u72 72),(R (R Z591 u4 4) u28 28),(R (R Z591 u4 4) u28 28)⟩,⟨Z1897,Z6079,Z1897,Z1897⟩,⟨Z2781,(R (R Z6864 u4 4) u104 104),Z2781,Z2781⟩,Z3724⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5177,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z2145,(R Z6223 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R (R Z7043 u74 74) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3992 u72 72)⟩,⟨⟨Z1167,Z5491,Z1167,Z1167⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6440 u89 89),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3257 127),(R (R (R Z7289 u82 82) u110 110) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1196 22),Z5725,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R Z7472 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4802 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u92 Z1645 92) 94),Z5922,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u113 Z2632 113),(R (R Z6748 u4 4) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7836 u122 122),Z3589,Z3589⟩⟩,⟨⟨(R Z694 u30 30),(R Z5008 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2015,(R Z6132 u74 74),Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R (R Z6913 u82 82) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩,⟨⟨Z960,Z5255,Z960,Z960⟩,⟨Z2197,Z6310,Z2197,Z2197⟩,⟨(R u63 Z3126 63),(R Z7158 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4682,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1366 u28 28),Z5817,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2454,Z6623,Z2454,Z2454⟩,⟨Z3393,(R Z7533 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z377,(R Z4852 u72 72),Z377,Z377⟩,⟨(R u36 Z1770 36),(R Z5996 u4 4),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2684,(R (R Z6786 u4 4) u104 104),Z2684,Z2684⟩,Z3639⟩,⟨⟨(R u15 Z741 15),(R Z5043 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R (R Z6166 u74 74) u122 122),Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6949 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3854⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z2240,(R (R Z6352 u88 88) u89 89),Z2240,Z2240⟩,⟨Z3182,(R (R Z7206 u82 82) u88 88),Z3182,Z3182⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4733 u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1464,Z5835,Z1464,Z1464⟩,⟨(R u113 Z2529 113),(R Z6675 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R Z7553 u88 88) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z518 15),(R Z4886 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u36 Z1829 36),Z6044,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2731 113),(R (R Z6841 u4 4) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),Z5095,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2133,(R Z6200 u82 82),Z2133,Z2133⟩,⟨(R Z2990 u26 26),(R Z7017 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3882⟩,⟨⟨(R u22 Z1083 22),Z5457,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u36 Z2256 36),(R Z6394 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3242 63),(R Z7262 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4764 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5854,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2546 49),(R Z6707 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z7748 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),(R Z4910 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1905 102),(R Z6087 u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),(R (R (R Z6868 u4 4) u104 104) u122 122),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5186,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2149,(R (R Z6230 u82 82) u122 122),Z2149,Z2149⟩,⟨Z3071,(R (R (R Z7052 u74 74) u82 82) u122 122),Z3071,Z3071⟩,(R Z4003 u72 72)⟩,⟨⟨(R Z1177 u88 88),Z5499,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,Z6539,Z2300,Z2300⟩,⟨(R u127 Z3261 127),(R Z7293 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4636,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,Z5729,Z1200,Z1200⟩,⟨Z2367,(R Z6588 u110 110),Z2367,Z2367⟩,⟨(R u127 Z3298 127),(R (R Z7495 u88 88) u89 89),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4808 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5955 u4 4),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6755 u4 4) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u94 Z705 94),(R Z5029 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2027 u104 104),(R (R Z6143 u74 74) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2872,Z6917,Z2872,Z2872⟩,Z3814⟩,⟨⟨Z966,Z5262,Z966,Z966⟩,⟨Z2212,(R Z6323 u104 104),Z2212,Z2212⟩,⟨(R u63 Z3139 63),(R Z7173 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5821,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2478,(R (R Z6640 u104 104) u110 110),Z2478,Z2478⟩,⟨Z3399,(R Z7537 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z414 1),(R Z4856 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1810,(R Z6011 u4 4),Z1810,Z1810⟩,⟨(R Z2694 u100 100),(R (R (R Z6793 u4 4) u88 88) u89 89),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3656⟩,⟨⟨(R u79 Z745 79),(R Z5049 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2105,(R Z6172 u82 82),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z6953 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3862⟩,⟨⟨(R u22 Z1032 22),Z5307,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u36 Z2244 36),(R Z6368 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3200 u30 30),(R (R Z7210 u82 82) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4182⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4740 u72 72) u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u94 Z1481 94),Z5839,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2533 113),Z6683,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R (R Z7557 u88 88) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z556 79),(R Z4890 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1839 36),Z6062,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2744 113),(R (R Z6847 u4 4) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3706⟩,⟨⟨(R u15 Z763 15),Z5165,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2137,(R Z6211 u82 82),Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R Z7027 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3886⟩,⟨⟨(R u22 Z1092 22),Z5461,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u36 Z2260 36),(R (R Z6399 u88 88) u122 122),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3249 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4769 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5858,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6713 u4 4) u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7758 u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z647 79),(R Z4922 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1957 102),Z6093,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2806,(R Z6881 u4 4),Z2806,Z2806⟩,Z3746⟩,⟨⟨(R Z888 u26 26),Z5210,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2153,(R Z6238 u88 88),Z2153,Z2153⟩,⟨(R Z3095 u28 28),(R (R Z7087 u74 74) u88 88),(R Z3095 u28 28),(R Z3095 u28 28)⟩,(R Z4022 u72 72)⟩,⟨⟨(R u22 Z1183 22),Z5604,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2319,Z6551,Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R (R Z7398 u88 88) u89 89),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1248,Z5735,Z1248,Z1248⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6599 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R (R Z7524 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z341 79),(R Z4812 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5963 u4 4) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2657 36),(R (R Z6762 u4 4) u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R Z5034 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z2036 36),(R Z6151 u74 74),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2881,Z6936,Z2881,Z2881⟩,Z3828⟩,⟨⟨Z971,Z5285,Z971,Z971⟩,⟨Z2219,Z6338,Z2219,Z2219⟩,⟨(R u127 Z3153 127),(R Z7192 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1427 92),Z5826,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6655,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3420,(R (R Z7542 u88 88) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z447 65),(R Z4877 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1815 u100 100),(R Z6020 u4 4),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2698 u100 100),(R (R (R Z6799 u4 4) u88 88) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3668⟩,⟨⟨(R u79 Z749 79),(R Z5053 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2110,(R (R Z6180 u82 82) u88 88),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z6957 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩,⟨⟨(R Z1071 u86 86),Z5312,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2248,(R (R Z6376 u88 88) u104 104),Z2248,Z2248⟩,⟨(R u94 Z3218 94),(R (R (R Z7214 u82 82) u88 88) u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩,Z4210⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4749 u72 72) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u94 Z1529 94),Z5845,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2537 113),(R Z6691 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7561 u88 88) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),(R Z4896 u72 72),(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,⟨Z1871,Z6071,Z1871,Z1871⟩,⟨(R u22 Z2762 22),(R Z6853 u4 4),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3718⟩,⟨⟨(R u15 Z767 15),Z5170,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2141,(R Z6216 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R (R Z7033 u110 110) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3981 u72 72)⟩,⟨⟨Z1130,Z5484,Z1130,Z1130⟩,⟨Z2271,(R (R Z6422 u89 89) u104 104),Z2271,Z2271⟩,⟨(R u127 Z3253 127),(R Z7284 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4366⟩⟩,⟨⟨⟨(R u22 Z259 22),(R Z4776 u72 72),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5864,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6724 u4 4) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3543,(R Z7768 u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z660 79),(R Z4934 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6099 u122 122),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u127 Z2834 127),(R Z6896 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩,⟨⟨Z925,Z5218,Z925,Z925⟩,⟨Z2159,(R Z6268 u104 104),Z2159,Z2159⟩,⟨(R u92 Z3106 92),(R (R (R Z7091 u74 74) u88 88) u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4038 u72 72)⟩,⟨⟨Z1187,Z5635,Z1187,Z1187⟩,⟨(R Z2343 u110 110),Z6559,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3270 63),(R Z7405 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4543,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u22 Z1193 22),Z5689,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2352,(R Z6568 u122 122),Z2352,Z2352⟩,⟨(R u127 Z3291 127),(R (R Z7410 u88 88) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4782 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1630 u30 30),Z5870,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2622 113),(R (R (R Z6734 u4 4) u74 74) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7795 u122 122),Z3572,Z3572⟩⟩,⟨⟨Z689,(R Z4983 u76 76),Z689,Z689⟩,⟨Z1978,(R (R Z6114 u74 74) u88 88),Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R Z6908 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩,⟨⟨Z948,Z5244,Z948,Z948⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z6292 u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u92 Z3117 92),(R Z7132 u74 74),(R u92 Z3117 92),(R u92 Z3117 92)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,Z5749,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6615 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R Z7529 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z369,(R Z4838 u72 72),Z369,Z369⟩,⟨(R u102 Z1757 102),(R (R Z5978 u4 4) u89 89),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2678,(R (R Z6779 u4 4) u88 88),Z2678,Z2678⟩,Z3620⟩,⟨⟨(R u15 Z735 15),(R Z5039 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z2047 36),(R Z6160 u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2906 u104 104),Z6944,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3842⟩,⟨⟨(R u92 Z1005 92),Z5296,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2236,(R Z6346 u122 122),Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R Z7200 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1438 92),Z5832,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2526 113),Z6668,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,(R (R Z7549 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z483 u26 26),(R Z4882 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u36 Z1823 36),Z6038,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2707 49),(R (R Z6804 u4 4) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨(R u79 Z755 79),Z5070,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2121,(R Z6196 u82 82),Z2121,Z2121⟩,⟨Z2977,Z6998,Z2977,Z2977⟩,Z3879⟩,⟨⟨(R u22 Z1079 22),Z5447,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u36 Z2253 36),(R (R Z6387 u88 88) u110 110),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3235 63),(R Z7255 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4760 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5850,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2543 49),(R (R Z6699 u110 110) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R (R Z7566 u88 88) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z618,(R Z4901 u72 72),Z618,Z618⟩,⟨(R u102 Z1899 102),Z6080,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2782 102),(R (R (R Z6865 u4 4) u104 104) u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3733⟩,⟨⟨Z811,Z5178,Z811,Z811⟩,⟨Z2146,(R Z6224 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R (R Z7047 u74 74) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1168,Z5492,Z1168,Z1168⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6444 u89 89),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3258 127),(R Z7290 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4626,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1197 22),Z5726,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2360,Z6583,Z2360,Z2360⟩,⟨(R u127 Z3295 127),Z7481,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4805 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5935,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6749 u4 4) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7849 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R Z695 u30 30),(R Z5009 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2016,(R Z6136 u74 74),Z2016,Z2016⟩,⟨Z2855,(R Z6914 u82 82),Z2855,Z2855⟩,Z3774⟩,⟨⟨Z961,Z5256,Z961,Z961⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨(R u63 Z3127 63),(R (R Z7159 u74 74) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1375 92),Z5818,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2465,Z6624,Z2465,Z2465⟩,⟨Z3394,(R Z7534 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R Z378 u4 4),(R Z4853 u72 72),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u36 Z1772 36),(R Z5999 u4 4),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2686,(R (R Z6789 u4 4) u110 110),Z2686,Z2686⟩,Z3641⟩,⟨⟨(R u79 Z742 79),(R Z5045 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2054 u38 38),(R (R Z6167 u74 74) u122 122),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6950 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3858⟩,⟨⟨(R u22 Z1025 22),Z5303,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2241,(R Z6362 u88 88),Z2241,Z2241⟩,⟨Z3185,(R (R Z7207 u82 82) u88 88),Z3185,Z3185⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4734 u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1465,Z5836,Z1465,Z1465⟩,⟨(R u113 Z2530 113),Z6679,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R Z7554 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z519 15),(R Z4887 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u36 Z1830 36),(R Z6046 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2732 113),(R Z6843 u4 4),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩,⟨⟨(R u15 Z760 15),Z5140,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2134,(R Z6204 u82 82),Z2134,Z2134⟩,⟨(R Z2991 u26 26),(R Z7020 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3883⟩,⟨⟨(R u22 Z1086 22),Z5458,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u36 Z2257 36),(R Z6395 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3244 63),(R Z7263 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4765 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5855,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2547 49),(R Z6708 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3527,(R Z7749 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z634 15),(R Z4916 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1906 102),(R Z6088 u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2793 102),(R Z6871 u4 4),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3742⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5187,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2150,(R (R Z6231 u82 82) u122 122),Z2150,Z2150⟩,⟨Z3073,(R (R Z7068 u74 74) u88 88),Z3073,Z3073⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z1179 u88 88),Z5503,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2303,(R Z6544 u104 104),Z2303,Z2303⟩,⟨(R u127 Z3263 127),(R (R Z7307 u88 88) u89 89),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4638,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z5731,Z1201,Z1201⟩,⟨(R Z2369 u38 38),Z6591,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3299 127),(R (R Z7498 u88 88) u89 89),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4809 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5959 u4 4) u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R (R Z6757 u4 4) u82 82) u104 104),Z2645,Z2645⟩,Z3596⟩,⟨⟨(R u94 Z711 94),(R Z5030 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z2028 u104 104),(R (R Z6144 u74 74) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2875,Z6930,Z2875,Z2875⟩,Z3823⟩,⟨⟨Z967,Z5264,Z967,Z967⟩,⟨Z2214,Z6330,Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5823,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2479,(R Z6644 u104 104),Z2479,Z2479⟩,⟨Z3412,(R (R Z7538 u88 88) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z415 1),(R Z4857 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1812 u100 100),(R Z6012 u4 4),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2695,(R (R Z6796 u4 4) u88 88),Z2695,Z2695⟩,Z3661⟩,⟨⟨(R u79 Z746 79),(R Z5050 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2107,(R Z6176 u82 82),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z6954 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩,⟨⟨Z1063,Z5308,Z1063,Z1063⟩,⟨Z2245,(R Z6371 u88 88),Z2245,Z2245⟩,⟨(R Z3201 u30 30),(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4186⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4744 u72 72) u76 76),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u94 Z1482 94),Z5841,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),Z6684,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7558 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z557 79),(R Z4891 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 (R Z1842 u4 4) 36),Z6063,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u113 Z2745 113),(R (R Z6849 u4 4) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3708⟩,⟨⟨(R u15 Z764 15),Z5166,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2138,(R Z6212 u82 82),Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z7028,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3895 u72 72)⟩,⟨⟨(R u22 Z1095 22),Z5462,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2261,(R (R Z6400 u88 88) u122 122),Z2261,Z2261⟩,⟨(R u127 Z3250 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4771 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5859,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6714 u4 4) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z7760,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z648 79),(R Z4926 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1960 102),Z6095,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2814 63),(R (R Z6882 u4 4) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3747⟩,⟨⟨Z917,Z5211,Z917,Z917⟩,⟨Z2154,(R Z6240 u88 88),Z2154,Z2154⟩,⟨(R Z3096 u28 28),(R (R (R Z7088 u74 74) u88 88) u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u22 Z1184 22),Z5605,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2321,(R Z6554 u110 110),Z2321,Z2321⟩,⟨(R u63 Z3267 63),(R Z7401 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1259 u26 26),Z5740,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6600 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R Z7525 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z343 79),(R Z4826 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1712,(R (R Z5964 u4 4) u82 82),Z1712,Z1712⟩,⟨(R u36 Z2661 36),(R (R Z6765 u4 4) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3616⟩,⟨⟨(R u15 Z730 15),(R Z5035 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z2037 36),(R Z6152 u74 74),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2883,Z6937,Z2883,Z2883⟩,Z3829⟩,⟨⟨Z974,Z5288,Z974,Z974⟩,⟨Z2223,Z6339,Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R Z7193 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1429 92),Z5827,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2505 u104 104),(R Z6659 u110 110),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3432,(R Z7544 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z450 65),(R Z4878 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1817,(R Z6023 u4 4),Z1817,Z1817⟩,⟨(R Z2699 u100 100),(R (R Z6800 u4 4) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3670⟩,⟨⟨(R u79 Z750 79),(R Z5054 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2112,(R (R Z6182 u82 82) u89 89),Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R (R Z6958 u88 88) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩,⟨⟨(R Z1072 u86 86),Z5432,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2249,(R Z6378 u88 88),Z2249,Z2249⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z7248 u82 82),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩,Z4230⟩⟩,⟨⟨⟨Z194,(R (R Z4750 u72 72) u76 76),Z194,Z194⟩,⟨(R u94 Z1530 94),Z5846,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2538 113),(R Z6692 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R Z7562 u88 88) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R Z587 u4 4),(R Z4897 u72 72),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1892 u38 38),Z6072,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u22 Z2768 22),(R Z6854 u4 4),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3719⟩,⟨⟨(R u15 Z768 15),Z5173,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2142,(R (R Z6219 u82 82) u110 110),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7034,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3982 u72 72)⟩,⟨⟨Z1153,Z5488,Z1153,Z1153⟩,⟨Z2274,(R Z6428 u89 89),Z2274,Z2274⟩,⟨(R u127 Z3254 127),(R Z7285 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4426⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4777 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5865,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6726 u4 4),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3553,(R Z7777 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z671,(R Z4935 u76 76),Z671,Z671⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6100 u122 122),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6897 u74 74) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩,⟨⟨Z926,Z5219,Z926,Z926⟩,⟨Z2164,Z6276,Z2164,Z2164⟩,⟨(R u92 Z3107 92),(R (R Z7092 u74 74) u88 88),(R u92 Z3107 92),(R u92 Z3107 92)⟩,(R Z4040 u72 72)⟩,⟨⟨Z1188,Z5640,Z1188,Z1188⟩,⟨(R Z2344 u110 110),Z6560,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3271 63),(R Z7406 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4544,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1194 22),Z5690,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2354,Z6571,Z2354,Z2354⟩,⟨(R u127 Z3292 127),(R Z7469 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4783 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1631 u28 28),Z5872,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2623 113),(R (R Z6738 u4 4) u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7824 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z692 u30 30),(R Z4986 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2001,(R Z6130 u74 74),Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R (R Z6910 u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨Z949,Z5245,Z949,Z949⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z6294 u88 88),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R Z3118 u122 122),(R (R Z7133 u74 74) u110 110),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4678,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1357,Z5750,Z1357,Z1357⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6619,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R (R Z7530 u88 88) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R Z374 u4 4),(R Z4841 u72 72),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R Z1762 u100 100),(R Z5991 u4 4),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,(R Z6783 u4 4),Z2680,Z2680⟩,Z3632⟩,⟨⟨(R u15 Z736 15),(R Z5040 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u36 Z2048 36),(R Z6163 u74 74),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2907 u88 88),(R Z6945 u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3847⟩,⟨⟨(R u92 Z1016 92),Z5299,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2237,(R Z6348 u122 122),Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R (R (R Z7202 u82 82) u88 88) u89 89),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5833,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u113 Z2527 113),(R Z6671 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,(R (R Z7550 u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z484 u26 26),(R Z4884 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1824 36),Z6042,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z6805 u4 4) u88 88) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3688⟩,⟨⟨(R u79 Z757 79),Z5071,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2130,(R Z6198 u82 82),Z2130,Z2130⟩,⟨Z2986,Z6999,Z2986,Z2986⟩,Z3880⟩,⟨⟨(R u22 Z1080 22),Z5450,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2254,(R (R Z6388 u88 88) u110 110),Z2254,Z2254⟩,⟨(R u63 Z3237 63),(R (R Z7256 u82 82) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4761 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5851,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2544 49),Z6703,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7736,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z619 15),(R Z4902 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1900 102),Z6082,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),(R (R Z6866 u4 4) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5183,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2147,(R Z6227 u82 82),Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R (R Z7048 u74 74) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4001 u72 72)⟩,⟨⟨Z1171,Z5493,Z1171,Z1171⟩,⟨(R (R Z2294 u76 76) u100 100),Z6535,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3259 127),(R (R Z7291 u82 82) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4630,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1198 22),Z5727,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2361,Z6584,Z2361,Z2361⟩,⟨(R u127 Z3296 127),Z7486,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4806 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5939 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R (R (R Z6750 u4 4) u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩,⟨⟨(R Z696 u30 30),(R Z5010 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2024 u104 104),(R Z6139 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,(R Z6915 u82 82),Z2859,Z2859⟩,Z3810⟩,⟨⟨Z964,Z5260,Z964,Z964⟩,⟨Z2203,Z6320,Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R (R Z7162 u74 74) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1376 92),Z5819,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2476,(R Z6627 u122 122),Z2476,Z2476⟩,⟨Z3395,(R (R Z7535 u88 88) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R Z379 u4 4),(R Z4854 u72 72),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1808,(R (R Z6004 u4 4) u104 104),Z1808,Z1808⟩,⟨Z2688,(R Z6790 u4 4),Z2688,Z2688⟩,Z3652⟩,⟨⟨(R u79 Z743 79),(R Z5046 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,(R (R Z6168 u74 74) u122 122),Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6951 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3860⟩,⟨⟨(R u22 Z1027 22),Z5304,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2242,(R Z6363 u88 88),Z2242,Z2242⟩,⟨Z3188,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3188,Z3188⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4736 u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1470 u30 30),Z5837,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2531 113),Z6680,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R Z7555 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z531 15),(R Z4888 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1832 36),(R Z6048 u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2733 113),(R Z6845 u4 4),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩,⟨⟨(R u15 Z761 15),Z5141,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R (R Z6206 u82 82) u104 104),Z2135,Z2135⟩,⟨Z3018,(R Z7023 u110 110),Z3018,Z3018⟩,Z3884⟩,⟨⟨(R u22 Z1088 22),Z5459,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2258,(R Z6396 u88 88),Z2258,Z2258⟩,⟨(R u63 Z3247 63),(R (R Z7273 u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4766 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5856,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6711 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3528,(R (R Z7753 u104 104) u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z645 79),(R Z4917 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,Z6091,Z1923,Z1923⟩,⟨(R u102 Z2796 102),(R Z6875 u4 4),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3743⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5189,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2151,(R (R Z6232 u82 82) u122 122),Z2151,Z2151⟩,⟨Z3085,(R (R (R Z7082 u74 74) u88 88) u89 89),Z3085,Z3085⟩,(R Z4008 u72 72)⟩,⟨⟨(R Z1180 u88 88),Z5505,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2304,Z6547,Z2304,Z2304⟩,⟨Z3264,(R (R Z7313 u88 88) u104 104),Z3264,Z3264⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1202,Z5733,Z1202,Z1202⟩,⟨(R Z2370 u38 38),Z6592,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3300 127),(R (R Z7499 u88 88) u89 89),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4810 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5960 u4 4) u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z6759 u4 4) u82 82),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z5031 u76 76),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z2029,(R Z6147 u74 74),Z2029,Z2029⟩,⟨Z2878,(R Z6932 u88 88),Z2878,Z2878⟩,Z3826⟩,⟨⟨Z969,Z5265,Z969,Z969⟩,⟨Z2217,(R Z6335 u110 110),Z2217,Z2217⟩,⟨(R u127 Z3151 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4698,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5824,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6648 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3417,(R (R Z7539 u88 88) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z423 1),(R Z4858 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1813 u100 100),(R (R Z6015 u4 4) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),(R (R Z6797 u4 4) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3665⟩,⟨⟨(R u79 Z747 79),(R Z5051 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2108,(R (R Z6177 u82 82) u88 88),Z2108,Z2108⟩,⟨(R u49 Z2930 49),(R (R Z6955 u88 88) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3864⟩,⟨⟨Z1064,Z5310,Z1064,Z1064⟩,⟨Z2246,(R (R Z6374 u88 88) u104 104),Z2246,Z2246⟩,⟨(R Z3203 u30 30),(R (R Z7212 u82 82) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4747 u72 72) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1499 u89 89),Z5843,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u113 Z2535 113),(R Z6687 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7559 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z562 u76 76),(R Z4894 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z6067,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨Z2750,(R Z6850 u4 4),Z2750,Z2750⟩,Z3710⟩,⟨⟨(R u15 Z765 15),Z5167,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2139,(R Z6214 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z7029,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R (R u22 Z1100 22) u30 30),Z5463,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u36 Z2262 36),(R Z6410 u89 89),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3251 127),(R (R Z7282 u82 82) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4358⟩⟩,⟨⟨⟨Z244,(R Z4772 u72 72),Z244,Z244⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5861,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6716 u4 4),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3540,(R Z7762 u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z656 79),(R Z4931 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1969 102),Z6096,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),(R (R Z6887 u74 74) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨Z922,Z5214,Z922,Z922⟩,⟨Z2155,(R Z6244 u89 89),Z2155,Z2155⟩,⟨(R Z3097 u28 28),(R (R Z7089 u74 74) u88 88),(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u22 Z1185 22),Z5606,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2338,(R Z6555 u110 110),Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z7403 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4658,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1260 u26 26),Z5745,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7526 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z344 79),(R Z4827 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1737 u38 38),(R Z5968 u4 4),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R (R Z6772 u4 4) u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3617⟩,⟨⟨(R u15 Z731 15),(R Z5036 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2038,(R (R Z6154 u74 74) u110 110),Z2038,Z2038⟩,⟨Z2884,(R Z6939 u104 104),Z2884,Z2884⟩,Z3830⟩,⟨⟨Z977,Z5289,Z977,Z977⟩,⟨Z2224,Z6340,Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4714,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5828,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2518 49),Z6663,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,(R (R Z7546 u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4879 u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u36 Z1819 36),(R (R Z6027 u4 4) u122 122),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2700,(R (R Z6801 u4 4) u88 88),Z2700,Z2700⟩,Z3680⟩,⟨⟨(R u79 Z751 79),(R Z5055 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2113,(R (R Z6184 u82 82) u89 89),Z2113,Z2113⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z6969 u89 89),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,Z3875⟩,⟨⟨(R Z1074 u86 86),Z5436,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2250 36),(R Z6382 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3232 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4751 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5847,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2540 113),(R Z6695 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R (R (R Z7563 u88 88) u110 110) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R Z588 u28 28),(R Z4898 u72 72),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1893 u38 38),(R Z6075 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u22 Z2771 22),(R (R Z6855 u4 4) u122 122),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3721⟩,⟨⟨(R u79 Z788 79),Z5174,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2143,(R (R Z6220 u82 82) u110 110),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7036 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3983 u72 72)⟩,⟨⟨Z1154,Z5489,Z1154,Z1154⟩,⟨Z2280,(R Z6432 u89 89),Z2280,Z2280⟩,⟨(R u127 Z3255 127),(R (R Z7286 u82 82) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4438⟩⟩,⟨⟨⟨(R u22 Z264 22),(R Z4778 u72 72),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1606,Z5866,Z1606,Z1606⟩,⟨Z2594,(R (R Z6727 u4 4) u110 110),Z2594,Z2594⟩,⟨Z3555,(R (R Z7781 u104 104) u122 122),Z3555,Z3555⟩⟩,⟨⟨Z676,(R Z4955 u76 76),Z676,Z676⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6102 u74 74) u82 82),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u127 Z2840 127),(R Z6902 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩,⟨⟨Z935,Z5220,Z935,Z935⟩,⟨(R (R Z2183 u110 110) u122 122),Z6284,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3114,(R (R Z7093 u74 74) u88 88),Z3114,Z3114⟩,(R Z4042 u72 72)⟩,⟨⟨Z1190,Z5643,Z1190,Z1190⟩,⟨(R Z2345 u110 110),Z6563,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3272 63),(R (R Z7407 u88 88) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23633 ok23633)
