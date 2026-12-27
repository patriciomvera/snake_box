import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s18791 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855274910680699322396) (lf 90117) (lf 90117)) (node (lf 11745419407) (lf 105014769811498) (lf 11745419407) (lf 11745419407)) (node (lf 70925010313249) (lf 1062950674377441336) (lf 70925010313249) (lf 70925010313249)) (lf 3457327)) (node (node (lf 702640716170477700) (lf 98967723868206) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16376045746) (lf 91266444738568) (lf 16376045746) (lf 16376045746)) (lf 13429788193594314358828) (lf 3441009)) (node (node (lf 14698127515) (lf 102261024522298) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 9003001976861882023948) (lf 35738221912093) (lf 35738221912093)) (lf 139104664576181) (lf 1080958479508570156)) (node (node (lf 1368103) (lf 122607894986760) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 1062950674377408548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105591) (lf 13087014996))) (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (node (lf 105564794618000) (lf 129755190755398) (lf 105564794618000) (lf 105564794618000)) (node (lf 1892547) (lf 1098999263142838332) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 9297978767246163886132) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 101162049536008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449731119) (lf 3391869)) (node (node (lf 87971467575436) (lf 1135012667535818816) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564847) (lf 990883183660941332) (lf 1564847) (lf 1564847)) (lf 135805928259766) (lf 878304194132918326)) (node (node (lf 3825508361) (lf 134155384815624) (lf 3825508361) (lf 3825508361)) (node (lf 64327135043605) (lf 990907372917112868) (lf 64327135043605) (lf 64327135043605)) (lf 8658067521) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 6641611587432091074604) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 76970377445384) (lf 133603213631667) (lf 133603213631667)) (lf 7852564517) (lf 3293511)) (node (node (lf 12013756563) (lf 12080578612) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1098993765584617480) (lf 12953526455) (lf 12953526455)) (lf 1657386792662171752) (lf 864780748316999696)) (node (node (lf 1319055) (lf 786518) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 134148203773972) (lf 1728707) (lf 1728707)) (lf 16980599003) (lf 1080966176089964602)) (node (node (lf 102816082649227) (lf 122610311200788) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 8117369124431514189862) (lf 120410684874907) (lf 120410684874907)) (lf 3293443) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 864785694508711980) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 93461307228168) (lf 64324987412517) (lf 64324987412517)) (lf 7181262891) (lf 3408225)) (node (node (lf 5838921751) (lf 12214796342) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 6567788564747913576460) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443662547) (lf 107212853379100)) (node (node (lf 10805813393) (lf 8053850198) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 1098969576328445988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139105067180253) (lf 1597526)) (node (node (lf 59927477723149) (lf 14965850148) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057693) (lf 990883184466690086) (lf 68725987057693) (lf 68725987057693)) (lf 3490077) (lf 98966515908636)))) (node (node (node (node (lf 1106053) (lf 864776895999770652) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 105015306682418) (lf 131403384971431) (lf 131403384971431)) (node (lf 12987084341976450695200) (lf 990893080071340088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227955)) (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 93463052107784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1135039063399416036) (lf 3539313)) (node (node (lf 14698111115) (lf 113262583201856) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 101158828146708) (lf 68723570810925) (lf 68723570810925)) (lf 138554908754100) (lf 11678277678)) (node (node (lf 127005338427527) (lf 12818350088) (lf 127005338427527) (lf 127005338427527)) (node (lf 133055068520594) (lf 111055640952868) (lf 133055068520594) (lf 133055068520594)) (lf 2056431) (lf 1135026965952036954))) (node (node (node (lf 2483101701) (lf 85768350105628) (lf 2483101701) (lf 2483101701)) (node (lf 131954281644176) (lf 122609640210514) (lf 131954281644176) (lf 131954281644176)) (node (lf 1925283) (lf 115455700910148) (lf 1925283) (lf 1925283)) (lf 3473729)) (node (node (lf 1224996691971784712) (lf 8855274923874838855732) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 111055640952840) (lf 35737953558581) (lf 35737953558581)) (lf 16175194287) (lf 3383707)) (node (node (lf 120956816408716) (lf 1080969471202164800) (lf 120956816408716) (lf 120956816408716)) (node (lf 96718788228421268288241696) (lf 97860561813524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 113643749955258445950943288) (lf 981884785264377910)) (node (node (lf 1333122668064718884) (lf 105012756545548) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 12618104422856248672278) (lf 1098999263142838308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8657969249) (lf 9297933711458680799248))) (node (node (node (lf 1188959098322862084) (lf 810742496564248620) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929043885775664726162) (lf 2416082952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892455) (lf 3490127)) (node (node (lf 46732801187861) (lf 1135006070466052148) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487979) (lf 134148204068872) (lf 33539064487979) (lf 33539064487979)) (lf 16175194349) (lf 774708756574732316)) (node (node (lf 1564827) (lf 138553095848026) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 120953259130900) (lf 47834057990151) (lf 47834057990151)) (lf 16846250203) (lf 12885426211)) (node (node (lf 8633913990596238000266) (lf 134155384815636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9224371956933029675162) (lf 828753597881057318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457291) (lf 6641602571436743295004))) (node (node (node (lf 1155085) (lf 11543429164) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 4563697672) (lf 64325524332597) (lf 64325524332597)) (lf 15906726059) (lf 3514795)) (node (node (lf 12282159251) (lf 1135007169977974838) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 6789167508031340363788) (lf 35738222026797) (lf 35738222026797)) (lf 16846315731) (lf 1080953531236483100)) (node (node (lf 12953329809) (lf 1135039055815180400) (lf 12953329809) (lf 12953329809)) (node (lf 13893197967) (lf 93465468026916) (lf 13893197967) (lf 13893197967)) (lf 139104664527069) (lf 16107462768)) (node (node (lf 15906218125) (lf 120959097602084) (lf 15906218125) (lf 15906218125)) (node (lf 14832844956) (lf 8707691958588081111082) (lf 14832844956) (lf 14832844956)) (lf 3178789) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597573) (lf 864776898415689756) (lf 1597573) (lf 1597573)) (node (lf 11745468561) (lf 122609640030268) (lf 11745468561) (lf 11745468561)) (node (lf 106994141370981130044981282) (lf 6979878972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 5301985295) (lf 131953073193006) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 97860561813512) (lf 101717107957927) (lf 101717107957927)) (lf 1135037413930598572) (lf 3375481)) (node (node (lf 33537050976269) (lf 12885688384) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 120952453365780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8121147479) (lf 864790095440904244)) (node (node (lf 1035927981061849222) (lf 111063492804616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672045651) (lf 129749620326436) (lf 64327672045651) (lf 64327672045651)) (lf 2023615) (lf 138549404860536))) (node (node (node (lf 4630618117) (lf 85768350122012) (lf 4630618117) (lf 4630618117)) (node (lf 32439284424723) (lf 129757338239080) (lf 32439284424723) (lf 32439284424723)) (node (lf 7315726437) (lf 129749620686916) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 1187981) (lf 864790090944610356) (lf 1187981) (lf 1187981)) (node (lf 66524816023607) (lf 134148203708424) (lf 66524816023607) (lf 66524816023607)) (lf 16040911023) (lf 3539327)) (node (node (lf 270351) (lf 1135012667536113728) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 101162049536020) (lf 17248559289) (lf 17248559289)) (lf 13872528070710125199416) (lf 100066497855542)) (node (node (lf 58827831894059) (lf 122606955347988) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357961242) (lf 765703200144965670) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050817) (lf 9297969740255699828752))) (node (node (node (lf 5033517067) (lf 100067101294636) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 4026695688) (lf 33538930286643) (lf 33538930286643)) (lf 135255904018598) (lf 3424599)) (node (node (lf 10182981059645083369476) (lf 9298239976024551850036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67623924949035) (lf 747674506507878412) (lf 67623924949035) (lf 67623924949035)) (lf 2105585) (lf 819744752848519196)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 801731996492808228) (lf 58829979639883) (lf 58829979639883)) (lf 2072701) (lf 927847087293972544)) (node (node (lf 24741897609229) (lf 105015306240036) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555817045) (lf 1098969576328626214) (lf 53332555817045) (lf 53332555817045)) (lf 3375377) (lf 9297933718055750565916))) (node (node (node (lf 9887652990688889487364) (lf 11543707692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661720085) (lf 6979616776) (lf 33538661720085) (lf 33538661720085)) (lf 16846250155) (lf 3309923)) (node (node (lf 12349341846) (lf 8855301948771138011194) (lf 12349341846) (lf 12349341846)) (node (lf 33539064504349) (lf 828739301277106188) (lf 33539064504349) (lf 33539064504349)) (lf 66528306159701) (lf 810742501865848876)) (node (node (lf 417827) (lf 12817956872) (lf 417827) (lf 417827)) (node (lf 1695889) (lf 97861098684452) (lf 1695889) (lf 1695889)) (lf 1139548161054703836) (lf 16912769148)) (node (node (lf 61026049810447) (lf 129755190755364) (lf 61026049810447) (lf 61026049810447)) (node (lf 16913244316) (lf 93465468239914) (lf 16913244316) (lf 16913244316)) (lf 3326245) (lf 819740899725983772)))) (node (node (node (node (lf 1204363) (lf 10469687324) (lf 1204363) (lf 1204363)) (node (lf 12953428113) (lf 12818645060) (lf 12953428113) (lf 12953428113)) (node (lf 1876163) (lf 990907372917112892) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 11745222795) (lf 1135002771931168814) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 101159096745992) (lf 135802102669479) (lf 135802102669479)) (lf 7584211047) (lf 3539321)) (node (node (lf 85837127663781805736280084) (lf 105558888316992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 91263491948564) (lf 516143) (lf 516143)) (lf 7986798647) (lf 98966986031156)) (node (node (lf 7046750245) (lf 12818645000) (lf 7046750245) (lf 7046750245)) (node (lf 64327135158293) (lf 6979878948) (lf 64327135158293) (lf 64327135158293)) (lf 2105473) (lf 702640712344371216))) (node (node (node (lf 1147013) (lf 85769960816668) (lf 1147013) (lf 1147013)) (node (lf 92487031319405306755432466) (lf 76968229961736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852630117) (lf 9003002015344788996178) (lf 7852630117) (lf 7852630117)) (lf 3293509)) (node (node (lf 5570207763) (lf 12080300084) (lf 5570207763) (lf 5570207763)) (node (lf 8120639541) (lf 129749620391944) (lf 8120639541) (lf 8120639541)) (lf 62129856946281) (lf 878287698908119056)) (node (node (lf 221199) (lf 786516) (lf 221199) (lf 221199)) (node (lf 581699) (lf 134148203708436) (lf 581699) (lf 581699)) (lf 8255332411) (lf 13087752250)) (node (node (lf 102816082665643) (lf 14965833748) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510733439131) (lf 765703203097755686) (lf 121510733439131) (lf 121510733439131)) (lf 3187075) (lf 864770299735310352))) (node (node (node (lf 11476770955) (lf 105564659515436) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 120952453234696) (lf 33538661834789) (lf 33538661834789)) (lf 8121098345) (lf 3490139)) (node (node (lf 3691175955) (lf 864791190456238134) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 990868890009763852) (lf 138001260109979) (lf 138001260109979)) (lf 7986896947) (lf 10469269532)) (node (node (lf 4362346513) (lf 8053850196) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 909818389160312868) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 114852675792889672658288700) (lf 1135012670153392192)) (node (node (lf 59926403964941) (lf 14965768228) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 7748542329347709157414) (lf 51133398294557) (lf 51133398294557)) (lf 3277077) (lf 7600842270470639566876))) (node (node (node (lf 86321394720901) (lf 1135001672419541036) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025331) (lf 828753594659684360) (lf 134702591025331) (lf 134702591025331)) (lf 68727060930605) (lf 3342701)) (node (node (lf 6107389979) (lf 12483035194) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 76972793757708) (lf 68723570860061) (lf 68723570860061)) (lf 66528305913909) (lf 11544059948)) (node (node (lf 3557138469) (lf 105014500835336) (lf 3557138469) (lf 3557138469)) (node (lf 1728595) (lf 101159633616932) (lf 1728595) (lf 1728595)) (lf 1007727) (lf 113262784675918)) (node (node (lf 11142328850567594819598) (lf 801731999512805414) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778327) (lf 97863514685490) (lf 778327) (lf 778327)) (lf 3260715) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 155653) (lf 837755300651417628) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 122606955855914) (lf 16040452263) (lf 16040452263)) (node (lf 1585337444088922204) (lf 1098979471933276216) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3506479)) (node (node (lf 774698310208405636) (lf 810743596075876398) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16376070325) (lf 1062940778772611080) (lf 16376070325) (lf 16376070325)) (lf 139104127639725) (lf 3457393)) (node (node (lf 12550627475) (lf 102262635233338) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 1098955282677825548) (lf 68723839311917) (lf 68723839311917)) (lf 139104664461493) (lf 94568939716652)) (node (node (lf 3691372583) (lf 4228349960) (lf 3691372583) (lf 3691372583)) (node (lf 133605361344659) (lf 1098979471933243428) (lf 133605361344659) (lf 133605361344659)) (lf 2105583) (lf 119857706909782))) (node (node (node (lf 7158066364012550996100) (lf 138548935098396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281660588) (lf 111063493050442) (lf 131954281660588) (lf 131954281660588)) (node (lf 1892515) (lf 129749620686908) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 1187857) (lf 7084387492795500675124) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1098979471933243400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175194347) (lf 3416479)) (node (node (lf 990879889489084556) (lf 105559559422016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 91266444738580) (lf 1581121) (lf 1581121)) (lf 66528440393833) (lf 864791194952532022)) (node (node (lf 7046897701) (lf 122604942032908) (lf 7046897701) (lf 7046897701)) (node (lf 12544308438262509879316) (lf 115455700910116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8658034801) (lf 774698306382430224))) (node (node (node (lf 11208417415) (lf 95669054717996) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 990868890009567240) (lf 133602945163411) (lf 133602945163411)) (lf 6778560549) (lf 3342663)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 120953259130888) (lf 12953526453) (lf 12953526453)) (lf 1657395039200723052) (lf 10939924496)) (node (node (lf 1826977) (lf 16912449622) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 990907372917112852) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980598971) (lf 102265521111098)) (node (node (lf 6862972516324592599178) (lf 12818645012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 138003407790235) (lf 801732000116785190) (lf 138003407790235) (lf 138003407790235)) (lf 3318163) (lf 79171280338960))) (node (node (node (lf 13624369291) (lf 9298023798844391161900) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 97859890610184) (lf 64324987412501) (lf 64324987412501)) (lf 16040960235) (lf 3440993)) (node (node (lf 1237139) (lf 138550679928886) (lf 1237139) (lf 1237139)) (node (lf 1126004372998013082) (lf 747674507984289804) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443662515) (lf 981874339434151964)) (node (node (lf 12953329821) (lf 1135026961187078234) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 828755793682972708) (lf 1695823) (lf 1695823)) (lf 141304224719085) (lf 14631329882)) (node (node (lf 11611234445) (lf 111063492804644) (lf 11611234445) (lf 11611234445)) (node (lf 68725718556701) (lf 1062940778773151782) (lf 68725718556701) (lf 68725718556701)) (lf 3522845) (lf 810733700471226396)))) (node (node (node (node (lf 1138821) (lf 8043645193033766928412) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 122607492726834) (lf 131403384938639) (lf 131403384938639)) (node (lf 1585337444088922144) (lf 1098979471933636664) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3277107)) (node (node (lf 3154255887) (lf 105564793733166) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 990885382684229640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9298240007368016167084) (lf 3277173)) (node (node (lf 14698373275) (lf 12885590080) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 4026826772) (lf 68723570810909) (lf 68723570810909)) (lf 134706416615604) (lf 13087653934)) (node (node (lf 819750800901554310) (lf 14965833736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970752647314) (lf 115454224334884) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056415) (lf 131952334995552))) (node (node (node (lf 4630585349) (lf 1080949679992766492) (lf 4630585349) (lf 4630585349)) (node (lf 32439284441139) (lf 1099000918718709842) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990851) (lf 1098993765584617540) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 1224996691971768328) (lf 9297996781644673400884) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825655861) (lf 120952453562376) (lf 3825655861) (lf 3825655861)) (lf 16040943823) (lf 3408255)) (node (node (lf 120957017759884) (lf 105561170116672) (lf 120957017759884) (lf 120957017759884)) (node (lf 11806492703664705601568) (lf 97863514603540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13872528070710259515448) (lf 981891933365026870)) (node (node (lf 1400875) (lf 122604942589964) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 129749620686884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8657969217) (lf 95667175669776))) (node (node (node (lf 2885787659) (lf 810742497369554988) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 91262015406088) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047274567) (lf 3162451)) (node (node (lf 10182836931262867980292) (lf 981883681256456244) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064422427) (lf 76968230027276) (lf 33539064422427) (lf 33539064422427)) (lf 1974511) (lf 878296495806578716)) (node (node (lf 1826971) (lf 16107044960) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 1098999263142838292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846250171) (lf 12886237248)) (node (node (lf 8633913991695749628042) (lf 105014500835364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029609626) (lf 990883183661121574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244301) (lf 7084324429206577840156))) (node (node (node (lf 15944059559947) (lf 119858310889516) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638464533) (lf 111055640756232) (lf 31339638464533) (lf 31339638464533)) (lf 16040943819) (lf 3539297)) (node (node (lf 12282159239) (lf 105565599039546) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 765688906493804556) (lf 35738222026781) (lf 35738222026781)) (lf 16846315699) (lf 1080971123422527516)) (node (node (lf 1335331) (lf 14965792788) (lf 1335331) (lf 1335331)) (node (lf 16040714383) (lf 1062942977795899428) (lf 16040714383) (lf 16040714383)) (lf 1153060609606975724) (lf 16107724912)) (node (node (lf 129753983303820) (lf 122610311200804) (lf 129753983303820) (lf 129753983303820)) (node (lf 138553297944732) (lf 990885382684377130) (lf 138553297944732) (lf 138553297944732)) (lf 3227941) (lf 9297969746852769595420)))) (node (node (node (node (lf 1138823) (lf 9298023790048298139676) (lf 1138823) (lf 1138823)) (node (lf 16174669997) (lf 12818645052) (lf 16174669997) (lf 16174669997)) (node (lf 1892581) (lf 134148203774012) (lf 1892581) (lf 1892581)) (lf 3473719)) (node (node (lf 9731956875) (lf 11677925422) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 945853783786012680) (lf 101717107957911) (lf 101717107957911)) (lf 1135039063399366828) (lf 3424633)) (node (node (lf 51129237020685) (lf 131954281152576) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 6979616788) (lf 532543) (lf 532543)) (lf 8121147447) (lf 12080930868)) (node (node (lf 8486322024707295297670) (lf 122609640030216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995624981) (lf 134148203708452) (lf 51132995624981) (lf 51132995624981)) (lf 1958111) (lf 6641530507245635469328))) (node (node (node (lf 2483200005) (lf 981870487116922908) (lf 2483200005) (lf 2483200005)) (node (lf 63225610002451) (lf 134153237332072) (lf 63225610002451) (lf 63225610002451)) (node (lf 7852597349) (lf 134148204068932) (lf 7852597349) (lf 7852597349)) (lf 3195205)) (node (node (lf 1319057) (lf 8855301945472603127860) (lf 1319057) (lf 1319057)) (node (lf 8120639543) (lf 115454224400392) (lf 8120639543) (lf 8120639543)) (lf 16040714415) (lf 1597475)) (node (node (lf 516129) (lf 13825212494) (lf 516129) (lf 516129)) (node (lf 1153027620231119008) (lf 1098979471933243412) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2056315) (lf 1135007172595253302)) (node (node (lf 90068884532267570048622626) (lf 122607492284436) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 104576584825608357357895706) (lf 765703200681836582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17248952513) (lf 102264245534736))) (node (node (node (lf 80396297311661228071944203) (lf 819749698234925100) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579237) (lf 4563566600) (lf 31339638579237) (lf 31339638579237)) (lf 7584161895) (lf 3490135)) (node (node (lf 83418980840616371454885892) (lf 102266795671606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 765688905285795852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990771) (lf 878301993364799516)) (node (node (lf 2214830097) (lf 113256140800078) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 828753594659684388) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727329366077) (lf 105564055797824)) (node (node (lf 59926403964965) (lf 122607492284452) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725987057755) (lf 945847186716393510) (lf 68725987057755) (lf 68725987057755)) (lf 3457297) (lf 6641611578635998052380))) (node (node (node (lf 9887652997285959254020) (lf 138550008840236) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325524299813) (lf 129749620129800) (lf 64325524299813) (lf 64325524299813)) (lf 15772246187) (lf 3178861)) (node (node (lf 1269787) (lf 864793391090106426) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 828739304229896204) (lf 68723570860085) (lf 68723570860085)) (lf 68727597867093) (lf 819749701120606252)) (node (node (lf 1368227) (lf 14965440520) (lf 1368227) (lf 1368227)) (node (lf 16174932113) (lf 97863514603556) (lf 16174932113) (lf 16174932113)) (lf 1153060609204256988) (lf 16913031292)) (node (node (lf 11142112669538808283150) (lf 129757338239012) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1826911) (lf 828760191998033970) (lf 1826911) (lf 1826911)) (lf 3424553) (lf 8043600157037493141532)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (node (lf 16174817453) (lf 14966128708) (lf 16174817453) (lf 16174817453)) (node (lf 1876131) (lf 115455700910140) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 13892706443) (lf 7084369478396991160372) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 101159633616904) (lf 135801968418983) (lf 135801968418983)) (lf 7584211023) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 105559559405632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 91264028819476) (lf 1581247) (lf 1581247)) (lf 7986667575) (lf 1080962877555081268)) (node (node (lf 3825524745) (lf 129755190755336) (lf 3825524745) (lf 3825524745)) (node (lf 64327672045637) (lf 129749620391972) (lf 64327672045637) (lf 64327672045637)) (lf 8658067577) (lf 702640713149677584))) (node (node (node (lf 1105927) (lf 1134992876326617116) (lf 1105927) (lf 1105927)) (node (lf 102816619602099) (lf 747674506507681800) (lf 102816619602099) (lf 102816619602099)) (node (lf 7315693637) (lf 1098993765584797778) (lf 7315693637) (lf 7315693637)) (lf 3342661)) (node (node (lf 5570453523) (lf 119858847760436) (lf 5570453523) (lf 5570453523)) (node (lf 8120705081) (lf 134148203773960) (lf 8120705081) (lf 8120705081)) (lf 70926084186217) (lf 810737552788455440)) (node (node (lf 86441664369572614215221262) (lf 16107044948) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 115454224400404) (lf 614467) (lf 614467)) (lf 8255135803) (lf 927848738104918074)) (node (node (lf 96218878664843) (lf 14965850132) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003542139083) (lf 8707628905994274553894) (lf 138003542139083) (lf 138003542139083)) (lf 3219847) (lf 9664364560))) (node (node (node (lf 13624254603) (lf 864785692092792876) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 6979485704) (lf 33538661834773) (lf 33538661834773)) (lf 7315742795) (lf 3539291)) (node (node (lf 5838659603) (lf 864791192066850870) (lf 5838659603) (lf 5838659603)) (node (lf 138001260044443) (lf 76972793561100) (lf 138001260044443) (lf 138001260044443)) (lf 7718199347) (lf 10940022812)) (node (node (lf 6509830161) (lf 138546787385428) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 990883183660941348) (lf 981897982089117834) (lf 981897982089117834)) (lf 114852675792889672121417788) (lf 13826023502)) (node (node (lf 33538124849165) (lf 12818350116) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718605853) (lf 8707773021182350671910) (lf 68725718605853) (lf 68725718605853)) (lf 3293461) (lf 783712102706954268))) (node (node (node (lf 95118293082253) (lf 94566053838892) (lf 95118293082253) (lf 95118293082253)) (node (lf 12349513906) (lf 91263491948552) (lf 12349513906) (lf 12349513906)) (lf 13429734148749317144620) (lf 3285391)) (node (node (lf 10537361555) (lf 131953878499386) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977645) (lf 1062926485121630220) (lf 35738221977645) (lf 35738221977645)) (lf 68727329169461) (lf 13087637548)) (node (node (lf 3557072901) (lf 122606686879752) (lf 3557072901) (lf 3557072901)) (node (lf 50033618231379) (lf 945857082320945188) (lf 50033618231379) (lf 50033618231379)) (lf 974959) (lf 1080977171206242382)) (node (node (lf 11745452199) (lf 105014501376038) (lf 11745452199) (lf 11745452199)) (node (lf 778319) (lf 1098976173398392882) (lf 778319) (lf 778319)) (lf 3309867) (lf 102265050841116))))) (node (node (node (node (node (lf 90119) (lf 9297996768450533867548) (lf 90119) (lf 90119)) (node (lf 16040452239) (lf 1062972119015325738) (lf 16040452239) (lf 16040452239)) (node (lf 1585320401457348640) (lf 101162049634360) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522863)) (node (node (lf 774704907479523466) (lf 9297969756748374245422) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 1098969576328445960) (lf 1499191) (lf 1499191)) (lf 139104396091565) (lf 3482023)) (node (node (lf 14698111123) (lf 9298239979323086733370) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 91262015537172) (lf 68723839311901) (lf 68723839311901)) (lf 138554908754148) (lf 1135001675037114412)) (node (node (lf 100617059360903) (lf 12818284552) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055538421954) (lf 4563894308) (lf 133055538421954) (lf 133055538421954)) (lf 2105567) (lf 138551552344150))) (node (node (node (lf 872488965) (lf 927827290917290012) (lf 872488965) (lf 872488965)) (node (lf 131953073684624) (lf 122609103339594) (lf 131953073684624) (lf 131953073684624)) (node (lf 1990891) (lf 134148204068924) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 1224988445433233416) (lf 102266661453876) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 4563894280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194343) (lf 3539325)) (node (node (lf 120957017759898) (lf 105561170034752) (lf 120957017759898) (lf 120957017759898)) (node (lf 70922862567457) (lf 1062940778772611092) (lf 70922862567457) (lf 70922862567457)) (lf 70926621122665) (lf 12215148598)) (node (node (lf 7046733833) (lf 1004403881369075724) (lf 7046733833) (lf 7046733833)) (node (lf 47834326425623) (lf 1098993765584617508) (lf 47834326425623) (lf 47834326425623)) (lf 8658034785) (lf 774698307187736592))) (node (node (node (lf 91269532598407) (lf 7084360466799689891884) (lf 91269532598407) (lf 91269532598407)) (node (lf 6863008549520194945170) (lf 76972793364488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16443613413) (lf 3162443)) (node (node (lf 14161436819) (lf 98962489638964) (lf 14161436819) (lf 14161436819)) (node (lf 105565532897460) (lf 1098999263142838280) (lf 105565532897460) (lf 105565532897460)) (lf 1657395039200723048) (lf 13087408144)) (node (node (lf 1269911) (lf 14630518874) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 115455700910100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315739) (lf 1135009371618508858)) (node (node (lf 8633913991695816810658) (lf 14966128660) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9224371956933029675210) (lf 8707664934791293583398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529) (lf 1134986279256752144))) (node (node (node (lf 13624500363) (lf 113261241024556) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 101158828146696) (lf 33538930286629) (lf 33538930286629)) (lf 16846266603) (lf 3473761)) (node (node (lf 1237127) (lf 100062001266742) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 7453232280287582666764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577880275) (lf 89620667432988)) (node (node (lf 1319057) (lf 131949449314400) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339945998) (lf 93462515236900) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141304224719069) (lf 1335392)) (node (node (lf 15906218155) (lf 122609103093796) (lf 15906218155) (lf 15906218155)) (node (lf 139103053766813) (lf 1098969576328986662) (lf 139103053766813) (lf 139103053766813)) (lf 3473695) (lf 8043591149838238384156)))) (node (node (node (node (lf 1204357) (lf 864776896805077020) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 1099000916571226162) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876645) (lf 115454224400444) (lf 876645) (lf 876645)) (lf 3309875)) (node (node (lf 5301739535) (lf 11677630510) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 93465468026888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1080994218402152620) (lf 3309941)) (node (node (lf 8043618171440365453450) (lf 12885606464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 4563697684) (lf 68723570745373) (lf 68723570745373)) (lf 138554908639412) (lf 819754099167117364)) (node (node (lf 1035927981531652258) (lf 12818366472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 120952453562404) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056383) (lf 131952335061104))) (node (node (node (lf 1409392645) (lf 85769960718364) (lf 1409392645) (lf 1409392645)) (node (lf 63225610018867) (lf 122610311299164) (lf 63225610018867) (lf 63225610018867)) (node (lf 1990819) (lf 120953259130948) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 1187983) (lf 105565196386356) (lf 1187983) (lf 1187983)) (node (lf 66524279136309) (lf 6979813384) (lf 66524279136309) (lf 66524279136309)) (lf 16040943791) (lf 3473791)) (node (node (lf 270363) (lf 1135012667535917120) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 1098976173398310932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13872496543863466164280) (lf 100066497658934)) (node (node (lf 32438747504683) (lf 12818087956) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398278219) (lf 134148204068900) (lf 51133398278219) (lf 51133398278219)) (lf 8657838145) (lf 98965710602256))) (node (node (node (lf 5033271307) (lf 8855247897879028072492) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 97859890479112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040911015) (lf 3424597)) (node (node (lf 10182981046450943836164) (lf 1080962874132398132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67624059232299) (lf 747674506507747340) (lf 67624059232299) (lf 67624059232299)) (lf 17248952557) (lf 878297595318222876)) (node (node (lf 1237135) (lf 983136) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 134148204068884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846119099) (lf 12885450816)) (node (node (lf 1417261) (lf 122606686879780) (lf 1417261) (lf 1417261)) (node (lf 9224371956382669815962) (lf 91266444918822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293453) (lf 94568469331996))) (node (node (node (lf 24740957921293) (lf 11543511084) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 115454224138248) (lf 64325255864357) (lf 64325255864357)) (lf 16040943787) (lf 3162467)) (node (node (lf 1515671) (lf 864793388674187322) (lf 1515671) (lf 1515671)) (node (lf 68723839311931) (lf 8117333081340843999244) (lf 68723839311931) (lf 68723839311931)) (lf 16309182643) (lf 89620667629596)) (node (node (lf 303139) (lf 14965792804) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 828760191729549348) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1153060609606975708) (lf 1335416)) (node (node (lf 1433647) (lf 12818645028) (lf 1433647) (lf 1433647)) (node (lf 138553297944732) (lf 93465468174378) (lf 138553297944732) (lf 138553297944732)) (lf 3260709) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (node (lf 12953444497) (lf 14966128700) (lf 12953444497) (lf 12953444497)) (node (lf 1925349) (lf 6979895356) (lf 1925349) (lf 1925349)) (lf 3506487)) (node (node (lf 9731956871) (lf 138550143057966) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 990889780730806280) (lf 135802102669491) (lf 135802102669491)) (lf 1957999) (lf 3449251)) (node (node (lf 51131384569877) (lf 12885884992) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 134148203511828) (lf 516155) (lf 516155)) (lf 7986896983) (lf 13087703092)) (node (node (lf 3825524773) (lf 120959097602056) (lf 3825524773) (lf 3825524773)) (node (lf 64327135158341) (lf 115454224400420) (lf 64327135158341) (lf 64327135158341)) (lf 1958079) (lf 7084252365015470014480))) (node (node (node (lf 4630683653) (lf 9298140883638609985564) (lf 4630683653) (lf 4630683653)) (node (lf 63225878437907) (lf 134155384815720) (lf 63225878437907) (lf 63225878437907)) (node (lf 7047258181) (lf 990907372917112902) (lf 7047258181) (lf 7047258181)) (lf 3227973)) (node (node (lf 1204243) (lf 9298023803242437673012) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 120952453627912) (lf 4362543157) (lf 4362543157)) (lf 8855513644349823500462) (lf 1335363)) (node (node (lf 778273) (lf 704596) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 120952453562388) (lf 1597507) (lf 1597507)) (lf 8389615707) (lf 864793393975787578)) (node (node (lf 90068884478223274941366282) (lf 12818284564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825607806998102042) (lf 7453250308979743342630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304157569216) (lf 105562780467216))) (node (node (node (lf 9597722763) (lf 9297978762848117375020) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 111055640625160) (lf 31339638579221) (lf 31339638579221)) (lf 8121032807) (lf 3359067)) (node (node (lf 10182981059645553156100) (lf 105565330604086) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558541550600218) (lf 828739301008506892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852679251) (lf 837759151358033948)) (node (node (lf 4362346525) (lf 113256140816462) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 91263491948580) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727329235005) (lf 1080969474624847936)) (node (node (lf 33538124898317) (lf 122607894986788) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332555816989) (lf 91266444984358) (lf 53332555816989) (lf 53332555816989)) (lf 3490065) (lf 7084333436405832597532))) (node (node (node (lf 86321394720907) (lf 94564443127852) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 134148203511816) (lf 64325524299797) (lf 64325524299797)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 3959660571) (lf 9298023806540972556346) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 8707691942095406694412) (lf 33539064438813) (lf 33539064438813)) (lf 68727597867061) (lf 837764099630121004)) (node (node (lf 1400995) (lf 12818087944) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 1098976173398310948) (lf 1974417) (lf 1974417)) (lf 1056887) (lf 113262784593998)) (node (node (lf 11142328850567594852390) (lf 134153237332004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 794719) (lf 9002839868166017318962) (lf 794719) (lf 794719)) (lf 3162411) (lf 819740900531290140)))) (node (node (node (node (lf 1597579) (lf 10469769244) (lf 1597579) (lf 1597579)) (node (lf 16174653585) (lf 134155384815684) (lf 16174653585) (lf 16174653585)) (node (lf 1925351) (lf 1098993765584617532) (lf 1925351) (lf 1925351)) (lf 3277117)) (node (node (lf 13892706439) (lf 100067638165556) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 945857082320945160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7584210991) (lf 3219847)) (node (node (lf 121506572230797) (lf 1080969471202066496) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 909818389160312852) (lf 1564859) (lf 1564859)) (lf 16577880247) (lf 1135006073083625524)) (node (node (lf 7046897703) (lf 129757338238984) (lf 7046897703) (lf 7046897703)) (node (lf 51132995510293) (lf 134148203773988) (lf 51132995510293) (lf 51132995510293)) (lf 8658067569) (lf 6641602564839673528336))) (node (node (node (lf 4764803079) (lf 9298239962830412316700) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 828739301008310280) (lf 133602945179827) (lf 133602945179827)) (node (lf 7315693605) (lf 1098999263142936668) (lf 7315693605) (lf 7315693605)) (lf 3162439)) (node (node (lf 12013723795) (lf 12080382004) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 990902974870536200) (lf 106115288719541) (lf 106115288719541)) (lf 13577380161132323242088) (lf 819744752043212816)) (node (node (lf 1319067) (lf 983124) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 120952453627924) (lf 680003) (lf 680003)) (lf 16980599027) (lf 107214866661434)) (node (node (lf 102815948431499) (lf 122609103093780) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510733373595) (lf 801731997163995174) (lf 121510733373595) (lf 121510733373595)) (lf 3227907) (lf 9664462864))) (node (node (node (lf 11476787339) (lf 864785692227010604) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 134148203380744) (lf 64325524299827) (lf 64325524299827)) (lf 7315742763) (lf 3318163)) (node (node (lf 3691175943) (lf 12214501430) (lf 3691175943) (lf 3691175943)) (node (lf 855786745484361882) (lf 1062926485121433612) (lf 855786745484361882) (lf 855786745484361882)) (lf 16577896691) (lf 13087506460)) (node (node (lf 6510092321) (lf 1135039055815114836) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 91266444738596) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139105067245805) (lf 1597524)) (node (node (lf 59927477723173) (lf 14965833764) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057749) (lf 945847188192903206) (lf 68725987057749) (lf 68725987057749)) (lf 3326229) (lf 6862999529118679597084))) (node (node (node (lf 95118293049477) (lf 1135001672419639340) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152768102578) (lf 91264028819464) (lf 134152768102578) (lf 134152768102578)) (lf 13429788193594314407980) (lf 3375473)) (node (node (lf 10537361547) (lf 12483231802) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 76972793823244) (lf 35738221977629) (lf 35738221977629)) (lf 112434676557187077582389332) (lf 927836092177694764)) (node (node (lf 6778429477) (lf 105014769303560) (lf 6778429477) (lf 6778429477)) (node (lf 63228026216531) (lf 990893079265738788) (lf 63228026216531) (lf 63228026216531)) (lf 115457138689183988937637950) (lf 1135020368882270286)) (node (node (lf 11745452175) (lf 1099000915765919782) (lf 11745452175) (lf 11745452175)) (node (lf 1827035) (lf 1098976173398753330) (lf 1827035) (lf 1827035)) (lf 3359023) (lf 837755298235498524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105563585773596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 122607492366386) (lf 96218744414351) (lf 96218744414351)) (node (lf 12987084341976450695200) (lf 945857083797553208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162419)) (node (node (lf 774704907479523460) (lf 819750797746552878) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633258007) (lf 93462515236872) (lf 65424633258007) (lf 65424633258007)) (lf 139104127590573) (lf 3506545)) (node (node (lf 12550627467) (lf 1135009369001230394) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 97859890610196) (lf 33538661785629) (lf 33538661785629)) (lf 1135041812513980596) (lf 878301994572759086)) (node (node (lf 127005875364007) (lf 14965768200) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860928987282) (lf 4698112036) (lf 119860928987282) (lf 119860928987282)) (lf 2056439) (lf 119857706958938))) (node (node (node (lf 1409359877) (lf 981870486714220572) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 115461539561554) (lf 131954281660560) (lf 131954281660560)) (node (lf 1925315) (lf 990907372917112900) (lf 1925315) (lf 1925315)) (lf 3440961)) (node (node (lf 1224996691971784716) (lf 837768493180338228) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 4698112008) (lf 1515577) (lf 1515577)) (lf 16175194319) (lf 3359103)) (node (node (lf 990879889489084556) (lf 981890278326222912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601592) (lf 1098969576328445972) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13872528070710259515496) (lf 13087719478)) (node (node (lf 7046897673) (lf 1004418175020449804) (lf 7046897673) (lf 7046897673)) (node (lf 12618104422856248672326) (lf 120953259130916) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8658034753) (lf 774698308798349328))) (node (node (node (lf 1140924423) (lf 98967589650476) (lf 1140924423) (lf 1140924423)) (node (lf 8929061901273753084066) (lf 1062926485121237000) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16376496357) (lf 3293515)) (node (node (lf 945853788618670227) (lf 1080962874132299828) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 129749620686856) (lf 1531963) (lf 1531963)) (lf 1657395039200706664) (lf 89619862323216)) (node (node (lf 1269903) (lf 14630715482) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 1098993765584617492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315707) (lf 1135014320964337722)) (node (node (lf 8633859947400709554314) (lf 129757338238996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191345281055680184474) (lf 9002812839971183280166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326217) (lf 79172891050000))) (node (node (node (lf 7453250302387237781643) (lf 11543412780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 4026826760) (lf 33538930286613) (lf 33538930286613)) (lf 15906726091) (lf 3490145)) (node (node (lf 1499287) (lf 100062001283126) (lf 1499287) (lf 1499287)) (node (lf 35738222026805) (lf 747674510937079820) (lf 35738222026805) (lf 35738222026805)) (lf 16577880243) (lf 107212853477404)) (node (node (lf 1581217) (lf 1135039055815114848) (lf 1581217) (lf 1581217)) (node (lf 16040714443) (lf 990885382684229668) (lf 16040714443) (lf 16040714443)) (lf 141304224653533) (lf 1597536)) (node (node (lf 130303739125901) (lf 122609640030244) (lf 130303739125901) (lf 130303739125901)) (node (lf 16913244378) (lf 828755793951522858) (lf 16913244378) (lf 16913244378)) (lf 3490079) (lf 810733701276532764)))) (node (node (node (node (lf 1335429) (lf 8855301932278463594524) (lf 1335429) (lf 1335429)) (node (lf 12953444525) (lf 122607895019576) (lf 12953444525) (lf 12953444525)) (node (lf 942181) (lf 120952453627964) (lf 942181) (lf 942181)) (lf 3359031)) (node (node (lf 3154239495) (lf 11677728814) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 1062942977795899400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1135039063399415980) (lf 3252619)) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 115454224138260) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 2023543) (lf 837768497676632116)) (node (node (lf 1035923583015338118) (lf 14965850120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995625029) (lf 6979813412) (lf 51132995625029) (lf 51132995625029)) (lf 2023663) (lf 1135039058432458864))) (node (node (node (lf 2483134469) (lf 1134992876326518812) (lf 2483134469) (lf 2483134469)) (node (lf 63225878454323) (lf 129755190755432) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929278100447367282850) (lf 1098999263142838340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 10805715085) (lf 864790090139303988) (lf 10805715085) (lf 10805715085)) (node (lf 4362543159) (lf 129749620326408) (lf 4362543159) (lf 4362543159)) (lf 16040911055) (lf 3506559)) (node (node (lf 270359) (lf 9298239982621621616704) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 101159096746004) (lf 12953526433) (lf 12953526433)) (lf 13872528070710259417144) (lf 1080963977066709046)) (node (node (lf 32438747488267) (lf 14965571604) (lf 32438747488267) (lf 32438747488267)) (node (lf 67626206978123) (lf 6567806593440074252326) (lf 67626206978123) (lf 67626206978123)) (lf 17249050865) (lf 810727103401459728))) (node (node (node (lf 2885804043) (lf 9297969755648862617644) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 101158828015624) (lf 1482805) (lf 1482805)) (lf 16577781927) (lf 3408215)) (node (node (lf 10182981059645553156114) (lf 1135006070466150452) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 32439015923739) (lf 76972793430028) (lf 32439015923739) (lf 32439015923739)) (lf 1974509) (lf 810737553593761820)) (node (node (lf 8191210140627507527822) (lf 16912449632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 765703198936973348) (lf 1663051) (lf 1663051)) (lf 9298289549712696230074) (lf 13087801408)) (node (node (lf 33538124898341) (lf 105014769303588) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810525) (lf 1062940778772791334) (lf 1810525) (lf 1810525)) (lf 3326221) (lf 774704904257503260))) (node (node (node (lf 80999653353768227677749252) (lf 131952938975276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 120952453365768) (lf 64325255864341) (lf 64325255864341)) (lf 16846250187) (lf 3195235)) (node (node (lf 1515681) (lf 864793389479493690) (lf 1515681) (lf 1515681)) (node (lf 33539064504365) (lf 8707628891700623392780) (lf 33539064504365) (lf 33539064504365)) (lf 2007157) (lf 1134996726765027356)) (node (node (lf 352291) (lf 122604941836296) (lf 352291) (lf 352291)) (node (lf 1974479) (lf 97860561813540) (lf 1974479) (lf 1974479)) (lf 1153060609606910172) (lf 1597560)) (node (node (lf 25841409253391) (lf 14966128676) (lf 25841409253391) (lf 25841409253391)) (node (lf 138553297944732) (lf 1062942977796046890) (lf 138553297944732) (lf 138553297944732)) (lf 3309861) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 10469670940) (lf 1597575) (lf 1597575)) (node (lf 16174817455) (lf 134155384815676) (lf 16174817455) (lf 16174817455)) (node (lf 1990885) (lf 111057654333500) (lf 1990885) (lf 1990885)) (lf 3522871)) (node (node (lf 11745239183) (lf 927837187193028654) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 97863514603528) (lf 101717107859607) (lf 101717107859607)) (lf 7584211051) (lf 3506553)) (node (node (lf 51131384569869) (lf 138551351017536) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 801731996492808212) (lf 516151) (lf 516151)) (lf 7986896951) (lf 107214464008244)) (node (node (lf 2617548809) (lf 122610311200776) (lf 2617548809) (lf 2617548809)) (node (lf 46734814781461) (lf 120952453627940) (lf 46734814781461) (lf 46734814781461)) (lf 9445859000902036996286) (lf 85771570872336))) (node (node (node (lf 4630814725) (lf 1080949679992864796) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 76967156219912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7047258149) (lf 990907373722501202) (lf 7047258149) (lf 7047258149)) (lf 3260741)) (node (node (lf 3422724115) (lf 12080283700) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 6979878920) (lf 66524816023605) (lf 66524816023605)) (lf 1974385) (lf 734172510832263184)) (node (node (lf 221207) (lf 14630469716) (lf 221207) (lf 221207)) (node (lf 565315) (lf 6979813396) (lf 565315) (lf 565315)) (lf 8389615675) (lf 12483584058)) (node (node (lf 90068884532266470469812234) (lf 14965768212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510733439179) (lf 8117333095634495160358) (lf 121510733439179) (lf 121510733439179)) (lf 3162371) (lf 864770298930003984))) (node (node (node (lf 10403029131) (lf 102266124582956) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 115454224007176) (lf 64325255864371) (lf 64325255864371)) (lf 8121032805) (lf 3391835)) (node (node (lf 1237015) (lf 864791189785149494) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 76969840771084) (lf 102816351084699) (lf 102816351084699)) (lf 7852679219) (lf 864780749122306076)) (node (node (lf 6509830173) (lf 131948912312404) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 91264028819492) (lf 129207314800843) (lf 129207314800843)) (lf 68726792364093) (lf 105564055994432)) (node (node (lf 59927477723179) (lf 12818284580) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605909) (lf 1098969576328691750) (lf 68725718605909) (lf 68725718605909)) (lf 3522833) (lf 95667980976156))) (node (node (node (lf 95118293049483) (lf 94566053740588) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 765703198936973320) (lf 64324987297813) (lf 64324987297813)) (lf 1941613) (lf 3309933)) (node (node (lf 6107144219) (lf 12482936890) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 990868890009960460) (lf 68723570860077) (lf 68723570860077)) (lf 66528306045013) (lf 864785697394393132)) (node (node (lf 1466531) (lf 14965571592) (lf 1466531) (lf 1466531)) (node (lf 16107815056) (lf 101159096746020) (lf 16107815056) (lf 16107815056)) (lf 1056879) (lf 981897981551394894)) (node (node (lf 11142328850567594852366) (lf 134155384815652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778331) (lf 990889780730888242) (lf 778331) (lf 778331)) (lf 3244331) (lf 819740902141902876)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (node (lf 16174817425) (lf 12818645062) (lf 16174817425) (lf 16174817425)) (node (lf 1990887) (lf 120953259130940) (lf 1990887) (lf 1990887)) (lf 3326269)) (node (node (lf 13892968591) (lf 819754093865517108) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 990893079265738760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449960495) (lf 3375485)) (node (node (lf 121506840682637) (lf 105561170018368) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 945847186716147732) (lf 1564855) (lf 1564855)) (lf 16577781943) (lf 837769597188259894)) (node (node (lf 7046750217) (lf 134153237331976) (lf 7046750217) (lf 7046750217)) (node (lf 64327672045589) (lf 111057654333476) (lf 64327672045589) (lf 64327672045589)) (lf 8658067553) (lf 7084324422609508073488))) (node (node (node (lf 4764917767) (lf 1134992876326813724) (lf 4764917767) (lf 4764917767)) (node (lf 133603213615283) (lf 76969840574472) (lf 133603213615283) (lf 133603213615283)) (lf 7852564549) (lf 3211591)) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 990907372917112840) (lf 12416639157) (lf 12416639157)) (lf 13577380161132323242088) (lf 837759150552727568)) (node (node (lf 1319063) (lf 16912449620) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 6979878932) (lf 1663171) (lf 1663171)) (lf 16980599019) (lf 102265520914490)) (node (node (lf 129205167038635) (lf 122609640030228) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003542139035) (lf 7453286337776762372134) (lf 138003542139035) (lf 138003542139035)) (lf 3285391) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 864785692898099244) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 91262015537160) (lf 29140480991253) (lf 29140480991253)) (lf 7449960523) (lf 3375457)) (node (node (lf 5838659591) (lf 12214599734) (lf 5838659591) (lf 5838659591)) (node (lf 1126004372998078634) (lf 6272640659568023879692) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16846332147) (lf 89620667334684)) (node (node (lf 1319069) (lf 138546787582036) (lf 1319069) (lf 1319069)) (node (lf 1053962173196812426) (lf 1062940778772611108) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 139105067245789) (lf 1335382)) (node (node (lf 59926403915789) (lf 12818366500) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555767837) (lf 9002956955159259398182) (lf 53332555767837) (lf 53332555767837)) (lf 3391773) (lf 7084360458003596869660))) (node (node (node (lf 6346382602072256233604) (lf 1135001672419835948) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152768102578) (lf 990883183660941320) (lf 134152768102578) (lf 134152768102578)) (lf 13429788191944845590572) (lf 3408241)) (node (node (lf 12550643867) (lf 138550948364346) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 8117513225325939146764) (lf 68723839311925) (lf 68723839311925)) (lf 112434676543674628493180980) (lf 94568939520044)) (node (node (lf 88255274414894044026257412) (lf 105015306240008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033618214931) (lf 101162049536036) (lf 50033618214931) (lf 50033618214931)) (lf 2105595) (lf 119857706909780)) (node (node (lf 16040452267) (lf 105014769532970) (lf 16040452267) (lf 16040452267)) (node (lf 1827023) (lf 101162049568824) (lf 1827023) (lf 1827023)) (lf 3440943) (lf 837755299040804892))))))
set_option maxRecDepth 524288 in
private def p18791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173e31085ce8b8f18842e340078cba001a2e6c65d0b99014e34280528d071a1434146018d0a1802326c6950c99194634a86508d171a8c35046578d46195a30dc6a30c35179e35485e68cab1aa432a46198d521862307c6a90c1d19ee33d868a8c3b19ec30e45cb8d1e172a2f2c69b0bc916de34d85b68c971a6c325457d8d5a15f2338c6b10af919be355857c8cdb1abc2be45e78d4e15f2208c66f0821179633684108b9319c4208413b8bce04ea2e0c5e50275014e2e48052800f170400345bd8b7a001a2dbc5b7000d0b4e18a82d285ab0c5416a43b587ee0ed21d8c3f707610e9e1fc83a687530fe41d443ab87f20eaa1aac33b06a90e0619e838099bb0fd4203440387ea100a202c3f50809335e0ba8cd699a305746684b11863a2c42323c3fd0c8d0cce18d833297430c745d0463d858618f266dc15b081131ae2d68c6a992311846484c7f867e31fa640c33f19010e36276838c98e30cfc6384c53866e314a62fc43d18bd31460bb8c5098d30c546344c7b867e31ea621c3e518850836190820c86db0ffc1b641c382ea070a0e3c175038d07160ba81c4878b0ff41e24361867e0d821adc33f06b50d6619f8358853f0c7c14f42a3863e0a8a152c31f05490e161a0838485cb0c7417242df863a0b7a16ec31d05b906460b98190831b05cc0c6419382e6064a0e4c175039109160bb8244849305dc124438786820e1a0c5c17303150a7618f829c85430c7c150424d82ee0932123c177048d092e0bb824a839705d40e5435d867e0d721afc33f06bd0e2e1a0838a879b0ff41e643c987fa0f221e3c3fd078d0f2e1fe83ca84af0cfc12b4ca9868232a264cc175193104ae0bb812a991f034c64783448be71a542f946538cd2194a308c6950c21336607f8120963f02dc5eb4a2b963e28aa66bc1fd00ba071a66ac12102020f9a346c5db0d19082e2cb820b029d0d1619b834499a7108400b818e99a30fd42d6840697a70bac666438986820e2258fccd1163e0e845e94cd187320e5458d4ccf860233361ef8cc099970e646134cc987420e646144cc78212024c0a74cc58b4a0fe465f837b0caa195c35486a30cbe193c203812f0751330e2d283df196e055c33581190bc718bc2f14cc182ba32ca65fc0f90a760dec1d84cbd82ca03c2588c54305bd12965888b95161a0e4c5cb440b87ea102a251c4a5094610ba65dc31f01ce0a7265cc6630d271a543494cb787ea055c1ef8406985f01ec0944a43955a29140888a5a946f30bc5218115022e28da521ca590222290a617ca51147e044c5554bdf969630bc1cb8c3897af0cdc01a80d1191e0d121c4c4ed07112c9e07e8077024128ae5938bdf072e2f5a50ec9c914560e5c50e4c13967230741cb8c12871303141c44cb590420f7c4a64cb387ea16b42038c6f06550b8618e82e0996304f40a280f0995f328c656c15f028a0492655c24d0046070408382e299530ff41c24ca7889e11342cb4ca583720b7a11bc171046d328e0af80f09743150c1704b1197422c3c1c78b1097430e741cb8ba091fb245441082eb11f9319e2d78c66866716c41994ca186820e2264fc0e7054518f618d8167066517f631e85fc993b022c0fc42e3863a0b8a64dc31d0a860b8a64cc47300ca072264bc4b1095a10ba64ac16f009606da1a9c33b08c20d4c6484c93863a137c27182de992305bc02881b6868f10ec1a346398cba18e2626cc4d01a1176e32e85da81cb05dc07280bd0322107c1244c8f8c76177631085dc8a9f107420f854e991b032408c4c8b8b6215ba644c49d0632022c0fb467f8d421a8c33f440987ea16a42044c87887a11740b7804b18be06d430485e8990b083402f809f06b918ce02881b48c0f1a6c303438d818a0e32146c317051917160158343009217143194c6b862631aa641c02b0685320602d835a98ff040407e835a98fb188c2efc6a90bf9021e35185de810b14fc29e842e801702140058086831f05cc0c74c7b80b60d7263cc31b066531de2a083e50add31d624e84c498e712740c181f898e3016c1af4c6f8c56199e334866698db0c5c1578c6b82ba0cb2634c53b01f20b4a2a5c31d0a96319e251859698cb0ff418e854d0b2d04ae27680c5049104a6094813d025531862088c6108fd1a7613183a1016e034a2e2c69d0b89318e33a85ea98c319cc34d866c98bf05b401781df02fd317622d847a98b705b413981cf02fd31661a18c5788fe315631a86758d1e19d22fac5f50d3618c2629c43f006a0e841a34c5189d615341254c4f81a631362f685d98cf61762323c5410791120619f864688fb1204206847c9897116c23f464788e601941ae4645885e12d426f85968c8301640fd81c68ae70ffc259836c8ae315c42bf85728c7f1974320463d8d5219f2305c69b0c8916e62dc863c8c131a6c2fa45c388960d2a2dfc5bf0c1516ee2dd863e86a70d4c2fd85c30c8d17de304868f0bed174e33284938d0a174a247c493082a123a624c0eb01d2008a623c0e501c6008a621c54102020f22286c6190d521a7a195c3130655142628684170a112fd615a82b90556236a12bc0fd02020d7a129cbf51886095c5c9825317f52fd65fa826904a209945ba4c4586f61d8212bc25704da2dba621cc4317eb2fd412e827316d92fd65c1825917e9310e5bb8bf304c2300a620c0410086053a61fc15d0651) (ReplayFast.packedGroup 6 0x14122ddc31d063e2f5c05a80b7049a27422c6c3a1163d08ce119824f131a27444d6825b13ad08ce127823304b2097c4da4233931a270c504422d845a08cc127898d0b1a27b41308a088b1b093c4c6858d13a2098c4d6458d849e263413089c2846708cc50c89db082306944c44233845a289c26b86430466277c0d28a210b1a10444c8845d1aa227fa119c643046627c40d2899a8467190c22584d702e20cdc18e831f064226a44ba803d0056062c0c68013083a072c4e7845d046617244f1863f0b760d724d4c4d7063a0c7c19081a5031606342088013083a11740e5897c8c8727b451789990c8626a46aa8c5e944f289c11a8a08944f289c11ac31d063e0c8469f818a845b0c7418f8321045a08d45138a331a7f00541268c4d883e0632519c31f0642062a513c9d1138706944bf498d863a0c7c1908247048a107c469c015032508d618e831f143227b45198a2f141200dc69f84e3048e0934513824f016a270c509839703ba3132116c31d063e0c840b88235143227b451783371332190c4d486690c6218ec2f88c5f045a062c0c68013083a11240e585e508ba2802321ca1f007a00dc18f83210c86288c0c6831d064210742248233140201640e54643943e00f401b8d511402074c50f831f0642063446986430be205fc12c8a1291a710742248c7b0b770d8c1a54235846a355c4c4899b0b1a00dc2e185b90c620d0a208c58d066e35640b884110b76170e18f83210316063401d8013083a26344c8835d06c6170a2c6c037066e35640b8834f08b61634469822d045e17226acc44b131916362c6831d0b2a0c7c19081cd1ab2107423a81930026070a469c03702fe17bc117c639068508b618e831f045e08b44694d59863a0c840e681d3038a25f26abc975046b0c7418f8321034a062c0c689db13be27c401d8013083a112401581cb139e08cc4f1835d06c6170c2dc86310cd108ce22e833702e20c7418f8051068618c42f285b7046a08cc4694d558bde18e43344d538162089a6a8c31d0642353e23980650395353622e85e49a97119c6384d49802602026a3c5ef0b9a01ca6a2c3b718e1350e0268072989b31340bf49cb876e0f9a4bcc9791395350601980d09a7f0c7418f8d3d818a13b41264d3b88ce1222000c001000606dc2fb82388ce318143384d3989c6091a455c2eb115534de025807293f7172c2f547df8fbe1f7417687ea92f327ec0d2897899eb12742614315862a14dc2f34cc782b2331a273c4eb09cd156e29b855a987f024467a46af87a614d42cf81570d5e0c2c61f43c9821615341e44d178b3e345a049c093012a008a69accab065934ce28f82a49a1b056c6864d3182b6102a345c51b01c20a3a337c30d035a1a2a30dc61b0cdd34be33186650d261a0c297857b097931b622c8c6c9a5b14442954d2b81f6048205fc0c3017e053a355c0c10d5534a618e80ff029d349e07f82e29a4b016423481c6993b057464e4d2381fe2e82680c5e71a0134862ce815b07ba33da68fc6af0ba7174c0534d039a06029a68ec1570d5d346e29a855a98a3161c62882a09a3308ac6344d1799ba30fe61f85588c2f185c33843c786820cfc1e343b181ee0ec268acc3f19b9344e04881ab19e534465578bcf032e2e42687c415084a142a2f0c6570cc10cae195811b0bc218aa686c08d014d342e67383449a1306e464d4d07893a31cc2fe84c29a0b03ec07e80229a07124c2e04d018cfa130a67fc0ff193533c624e808b0cbe19942ef84930d06322467880a699fb16042c3856e99f701cc67cc47f0b9e19e267bcce919b533d6250836489cf139c2cb4cf3894207da678c1d90985095e12b836c99df11c40e545d7811612742eb4cbf860a32fa676c08b014d33ae2c7820c99d3199434184930cbe177c045849d18ea1a540cf80a899670c14659468b81ea14dc16a46258b420cac2ad868b0c49320e64184c299cf17c431d4ce58ba6102a671c14d01e132ce0aa83e1196533862a683cc8757146c07083aa99bf039c1504cc7865632ac0534cc58d12130a2f1c5e30d4932fe2d0832a879704041e543b38a6a0eca263c5df03ed13062638577098132ae2ea862a994b05742d6832b193f18ac333840a993b16b41954c878d061312642c0f502351a2631686889907319c2054c6d89361312633c6670d0d316e25081f898b314d41d84c3f8d161982358c6390b91001e00385c88baf029c26185d70d111abe2cf83e119b91ab606284ed04951aae0bb8caa84170c8410546a9866e3162353c51119891a8e18f8c9e8b8b0cdc2e246a1867e3212203c5a5080d1a761fe8cc68d370fdc65f453f8a7e319a1a9c05106a51a5618c8c9c8d1f0c8465240e581ce03921a3c337068d1a160ef8c868cd30cdc641463388c218ca2e1c3390b8511062208c5a8cbb16b46364659806a1a72320c1750c810cb6189832c83ef0c640fb41b382de06ca0dbc16f036d06d60b781b4869b0ce41a6428f862e0a3a0fcc31903f107ce18c81f285170c5c1454289862e0a220fac31903e905fe0b6817e847305c411c462f862630fa194c31306510c9e189832686870cdc1a1434b86720d2a1d9c3f707650d961fd83648c5b18bc31646178c5e185a302c62f0c09175e31785d6827719a409d45e18cd21782324c6690c91188633486588bab19a42ea461f8c42187a2f8c6210be1)) (q (ReplayFast.packedGroup 6 0x50c01a8435045e0d1431885b9007a0d341d289b50c76171c2ee864b01720e3419c83f317ae033402481a5049e054c046896d050a274c0b884db070216dc2f2833d06a203dc02942858b16052c27182910492091c00a828488970d8405c89771a8209c44c343ad875a068c0d38976875b27540d28980871b0eb44e64285831607ec171422f845e112c11b8b1f072e06944c9422f889608bc11bc1a5131508be2258033086e0ff41d08a1d13fa0d041c683871952283405a8015083e134c12f822f046e0a140c8422f845e1832225c44b13ba0e844fb444b88962c7c4f3444b872e2772219c9e1034a263a1ffc29105890ebe4c6817e8287112c4c781a502850eb60cc81a512f50e9e222850a86930ffc267834886ff00dc1a14361935e03440d28972869302c41bb433d82de10c46a6403f807e289c01f80d1067a0dfc1b089b1086226e4018834906850dfe068833d007e0d844d889c1137211740ec843100621964354434988ba07640258031074d0cf64f983ad138e10cc01f8361075a0ebc068834906fe15544df89bb08ba012c017843702da0cf21bfc36106fb01a40f54349935600fa19ec33d07fa0ffc435886510d20dfc1a4837d000d10ce01f836113610ebe0ef81d114090eb6513803e874f0ff431d86350b9e19d4039847f021e34620a1c44b13c1048e0ae85ad065a31bc668403f99f603442c289bd139227044dc80690286052c091803f139227044dc839b1aa100fe2aa839b086600c41a286370cf618c42dc833b12d60fcc1fe83ad075e26fc1a0838d136605c426b84fd0a4614942f2845f06a219b43298825074e0ea401f834a904b0ffc4aa83d51049155622589ba89fb135c27e8555136d27be0d289e6938b02340ad882799ca02a2346c5a90d1a10123e8c3fd07b20f7c4a2468d98ce130a2c2cb1f00d2050c0a583fd138226f409189bf075a1614413838f137116162c289c08cb3155c4db4585822e26da27fc437005e05fa1bcc4430c0d045665c852e81a327bc50d8379145a0454514838f0fa22894068843b08b600dc1a386350cea28542ab81dd08fd04561bc8a2d01a2286c1fe8341071a282c4e28035073a02dc1a3863b0bba033408a8a1486f3034450d847718c6162c2c283fd07ce0fa408789c50ad600d462f8b1f068e24dc514863b06fe27fa068c3fd06f228a41a0838d070e32a458f8a0b138a02d42698a3504c613fc516839f01a2286a27fc26307fa32041f383e914361544087843f09fe1a3432c437987fa28c451a84d506f228b41f383e9143615440878a15087e0e544e28275006a33cc06a4379946228d43e88378946328c46858a2d0fa228941d68d51072627126a8c3fd126d342e2b48d0a99f701a4519c14302960ff45194c818742286a1bcc391144a162c1bc49ab87fa0ffc1ad8359003210941c547d187fa0ffc3e88c811355280e1608c788fa30d84501804b144e28c422e806907fa27bc21e81df005e07ac3e88d5107d21544518810f19f5354651881df1a161f4650a8a3100d2162c2c28143029628b42b781270aae045c3e8436187fa0ffc032847306c134fe271824a9a3315441f54d0b87fa0f9a67ac3fd145d33ce34684fe990f02446794c63926a318c50d4c6982ae313c66e4c63938a317e1d08397146a2c7c5144c4d989a0cb2629c5a919b6313e63384c48c3701c42e585bc8a7714ec30d8d18989b321c3144b1f89c232a2519c12107d128be1a0838c944f0ff41ff846706b1288e439886d07a621aa510c82f07a6209a50fc54d02160b8a50cc2e704c631a2509c3f507ba13cc2038cb90a55282605f8ca093db076c4f649ff8bba03321bcc379079e27fa500c541078927fe1e289f5875a24da4f8c469091927b61388111189e05fa4f4c46706b9278e20e818e93bf11cc1af49db809a01c24ebc0ef01da053a4e8c3e702020fc24e7c1010799270e0af8120936b112c01e834a935b0a440c849a98a8615aa4cfc5870b02266e281856a8c0f00dc0bf45f9805e00a452045bf8176096411c860702fd103e01982c9016e06dc2fc86090b7e17a411c840f02fd266600c80828c0f181c2f4432b82aa0caa4cac0b100150e0605d84db0701032e05b80ca9323342c0bf498d8bde176c06549898c5a1a624c2c5a70a5625fe34c862d065925f62d3832c8bb310542e0c4250a09014e02985c081a325f401a85d901a125f631b8c5292f3004c0414971801a0064040463f801a00642e4c0b10101170e631847a80030b2400045bb89c23282224c4250395104631f85c8846717d41a1422d845a08cc21b843513b508ce50c844313d908b64bc822d046616ec2088a1f1432266401e8037063e0c8418d818b031a08d4009841d089228242e184cf0445170e18e8321039628040e6817f142617a416486090b7232441a58a2306c60d72220c41d091110464bc85bb12e2104401b833702da0c7418f8321034a062c0c682351ab2004c20e897f0396135c4be84410bd216e42f284610b85110618e8321039625f4220898492e325e42dd822d04660c7c19081a5031a08d44cf8413083e26244bf850512e215a405b8995073a2f5a4bac4450a0a1094244464399ea17f434a45bb93b608cc4d6864313d20e742dd4643845a0c7c190897513ea11143214975935a276c11983a10b770c7c190818d083e16ea321c569189a) (ReplayFast.packedGroup 6 0x2dfe56d819f15a12d765d3819f16b52d4e5dc8197034a07445734169889a318c101816904452b066238cbc95432e7c0cf8b5895032d7c0cf8baa817302e41cb8bd694cb0de4673837e94af287c4834195958206545388a5f033a29920caca57034606545404a5794ae2a82560cac1034e066c0d08b5c95832b045a9819f16fd2b060d2819717912aee21d843517552ace589839717452a4e21b843d088630c253cc44d031d295e0cc8a78816f02dc05c8a9294a72acc5298a57072a2972559cab307420e5c5604ab395760e645594ba5872e2e925cecb9916ae067c5344a8d951a066453b4a7b973a2ab4533819914f52e765ce8b8f033e2d525cec197034a2f325cacb95161a0e645ce4c678b12160c2b5896f0a02128a631c2030446063415e833297732ee40cf81a5169d2ee65b481971771312e0188c4a98bf00cc5294c4b88ba07640258cf900e1310e5578c23034a2e425fec503088d2fce2c485830add10861b8842097df0f5449b4b438b12160c2b5827b0a02241a59ec93b07be207a57dcaf903be2e3a51acafb17de07445c84a3185d60c0442b4a2d85ea23aa514c0bf070d289e5a18395167928962d5832c91cf14444734a218b56130a4c8c991141b319c26049f5993e31aa4c0c5a919051fce3f883d10fe5241e4c0824c907f12c441f8501141920fe2c485830ad625bc2808c968c7b18f41768305100518f641f82eb120d05362d2863d00a5019e0a2814d00ce311a169c5950b2611b40e589f500ba053a146c28d026e0b4a50ec4f307ba345a50dc5010501204e17882f3102528162d38a04912f023404588968c2718043094a15931234b2509c4630911202e1e9880a94232cbc5f9825f16ed283e0ae840a941b118c505c487085d04562d285110229273611d89cd05c1191623686449413003c00d8080940f00246a44a058b3624b24ffc2f111e5156e1f0855a930316542c980bd130127d603089f491e30bb43fd480f89c60922213c427116623c4178880e93fb16942d38928812b025402249f588da072a4f9c91b07b2249a075c09501d601124f7c41313dd24be497880f05f223c2402c2e705fa0bfc40249ef882a12d2473c51311cd27b6491868b11b122a61ed89448fd30bf41738802884f109c3f482eb1151109e17e82e710011086210842693cb11ac1ae405780ae01540a749e188da071a4eac061029d0c562888314939b051415049c787a622ea4e0c479118508f615f823c937f107c21284b4853f0a8414f80eb031d183616f860d05c104661f18118884f109c25a49bd81ea0bc464649bb82e605dc14f498d997214b2320c5890b0615aa18ac3150a6e0be434f8558895f118c2464237895e08da2bac59b09e614aa154c2a9131914c61588640847b08f466f452d8a6215d429649b98142053a3cac1570f2926ce1ee88728bc732841e641198ab2178c08c49b189f623022adcd150ab526b618287ce87970f941e5431787ee0c5a4d5c5a50815263e00c8015014114ee07083a8862f0c5c29d438d871a263c5d6826304ee2dca30bc3170a36185c345465987c20c1432c44bd8b4612f24d3c23b174126960a282a493470bd4642499b8b52102a4c8c5a90805263e1c68b12851f1844147498d85fa192a4c0c0c1029d25ee0858103071525be2c48583133525b60648cc292d709dc1d0817092ab010c0c8487788f2245a350c0430d41209648e864b12ad1aa62cd84f50a551a8614b81908c970574325467b8c4e18443454027804e29a2194c6910d32183c316828f025e0ca232cccd118de11fa325c5ad193e11fa321c84910f213d443b4115822a102a320c5130a5d18f665c840a897b12f429786930d01082610484b48c6f13ec27c887e8c670584090462f8026071a306c061038d181e20b8413052226b400a824c8b7f136c2df45f9963e2822207c25b081d178621d86a8819b0f4406645dd8b36284a2e3c49d0c85162e19086a0868b055c1a24171888605c22c2c43b189515560ac8cec880f0fd42034525863231ca1bfc44306fd0fce0ec83f28a4700dc2fc44fd82aa32fa26bc16f0c6512ae0f1864088ff16b4317445f83ce3492225c5b10c7910ce1fe8c42880b10d433443f3809611740da43ad89c609e4285428d8a260a321d2c1b9143d02be00c800d015e047c040438d871a2ff413b8b2a871b098412f8b4c8703329c620819086a3139c125434587aa337219ec2e705d61f9a142c47300ca0f941af4237895610ba117c063077a0d7a0b8c0371321050e02c81c881a7058c63c40cd8d36178420240538b4a34b2024ca21105100fe01f89dd046e00fe21a80490286014c0d189d9134600fc0168111045e02e41338c8e80a705c41b08035086a08bc1a2863b0bba050c05c8049071a033402981a5130e27b44b74053817200d44d189d900a6034a0b8c9d50092269401f802d086a08bc0a180b913da283a069c11101a5050e0248435163e269c01f802d045e0d1431d85f1007e10d458f89e7142209c40ed86068093012458f89ef132501261b08049086a08bc01a83450c7617740a189f3034a112a0a1c22f028605c468589ea82e30ff46a589f513c9050e01a8435045e0d1431d85dd034a08bc2254049875a0d8401a8435045e0d1431d85dd00d2012422540cd84f20a12029c05313a609c4503405384be096c4ec40498866))) (q (q (ReplayFast.packedGroup 6 0x27c2b94b9b82be04925ccc4e907092dd60af8d2891570c143ef48058fbe20144554b2d87c62072594c2ed143926e64dc8a9384e615e24dcc9b9162a097458349b984b609d45ba49ab8ace15842cb49a9966230141cb8c0688cb0b0465d446388c611942cb492f80ae26e2482c82b123a255c32c895c907b24bc41e8801060a241241ec2eb1079110e5498443173610c45cc409986420264031814e91eb0c2c47a49558b6226a24a1c1c7038611c417044699626096c5b941e788d2079c0a1489b8566226a33fc15b135512fe33f84be91c7039c4aa487382ce2b4a1ddc46f07760d7a347c2e11a9d1976272838a80bf017c1b4835a84c309841398277165115e62bc825f04e22fea2bccb3904b22cb20fac1f510450ec661083a1181d07d62d68cb70cbe0f7c6668ccf17a6048c43988ff054e197447182fd1186250c11d86550bbe32ec66f81810b0e318c16f868f021606ac44a894903ea0dec2bc83b08cbb19ac316865c98c70bac17088fe8ff30f7c09140a5995602923efc7df100a204c3fc4c5b8146089a4f1c4e70499122620b8488895708040c740ab83f6278c25540a5814a04c40554b438b46189c31486930d062d0c297432b8b4203dc1ed832a989f066c0cf852e9897150c645462f831a062c20e862e941b283466d428d85e60a32620c10107ca04924eac1c300ba275261fc2bb18d530ee24e8c338b52313c5ae4c258b5233c45ae429f883a1094125829e97c71d3c3a5802295df119c1af44918852106c2484add95ba073c577427d984a09f24fdc1e115a901be017817f13f601ba587c175161d01ce6828120805b00b4088807293d70be4475499790a2216415888708d53205c49f83e11271195e4f580d1034a265a146c2ad0456144c29b828d0d221aa2146c60f0c320a321d8c3d90761193e32b864e89630c842588596821304245f1498982162f841c489889853042c4c4c54d05c114a64c48528984b106c2168504979b0cfc2228bcc97c704140114b3d967a10ba5f0c10b19c12f5e2a28549085d2f36233842e899313242cb4bab883a12321aac45b06a9035604880d493bf01944ef4999801a2662041c00f0036020a0c9cc41032526c627382468a1b13cc4d844e589d213942cb42d58a1a0b525d2c4df09ba165a50ac1590b4e2854196411b82a60c34036811a9743024462d4b698942060c34a49e98b5a27a2505c48314152d762d48d3092ff169415b897f00a517f622c85a3011631d42fe852496a7168c69886630cca1a4c3418527168715ec2624b3d80360d7a1c1c38307990e3622c838c961f05cc106467199d60a9206ac4a1187e03540fc43fb87f60c64250867103f12bae69a80a695a7039c0784ac1985a0e4c61445c1888a17042454abb89c20e12210c4211865033e24d80ce9507138c1264a43882610742454a3596d2075c5c74a31828e0492502c46f06b127f616180d293eb059c19949f38b4e27a60ae89f481ab1924301403f807e0342067c5ab198a0c9a001c0d50006033a4ddc5a918d1241e4e8863307e120f6176883c8d4f0f44353420988da0822221c443157523ee2d28a048feb168c4fe423d8a3a08f21e5c54107951fce18c8d068fab1fcc3ea89148fe70abc15d88e08fab0acc46a469d83be2d8a2cac071146912f648988fb05d6207a038c4bd00e1164e42c8a310f9912f60f081d703ba2b4a038c07115ae074c575407183be01c224acad103aa2d3a210cc3b072e2d32200c401174a2c52200c39507422c3a11bcc2517a206645c94025899600920dec459097904ce51b8133022e06945bf413394f6290c5e481111626065c59140258162009410884010266108411b81bc8803009409980b103d616242c1856b04f215bc0b2821101da0b4c5d08d2302160fa2099c025042216542c485930b06118c0998371096a329c0ca4133816200940b2821106e226fc15f89bb054e11dc10c8595092a03b4483856902521aac05685f90d3a04cc4a587f513e504ce5418131026610040ae815712261fcc68387d4920f02c4012816504220dc44df82bf03ca02b414089e919b2241a3fac6890b56130c0aa868110721fd434984590a6126ee108844c92df0bac47c46ab8d5619165ae81a5032e2f8211bc5890b0615ac280896f042229e42268043046d1136226818c846f16542c985830b1e26ec1518237089a19140f549f393e62032541c981167906f62c786a3016207ac0ba80ad02ca00e456081bd16851a263448a24841311341044a3b948a067451d416982d22b1c0ce8a8282d3069c0cd8be281672e0457a81d117d100960598025179901c60ec81e116c900960ff81ed0162154412780a302d200940388a71147229845348431189501c65cf8685151900965dc8b5317562dfc012804b07e617ec2e680709757065c0d2868515cd2d4e5dc8b5303b22dfa059c0b302d22a065408be31756065c5634a81950229cc0cc8a82950306945404bcd8896088a53fc4591321216e42d812310e91a263448a2094af076c0e78ade93d316242c1856d0502295c1f440b3895e140c05982828d5729fc5378199158502ce25780b100720dc40b480b313de025c2818419082e16542c48593057e03b40a780950d560a0234ec5950b120f1434e89e897932b6c0cb8ae697472e8c51c81d514c12e8e5cf81d115192e7e51d81991489) (ReplayFast.packedGroup 6 0x2f1c5e8825916c1172e0808b9a8b6f17f438644fb941207aa219c02102ee05cc0c184650e590bee1578cbb0e5900863b287090042025c1088b0f042a10cc27d82fb0dee1cd427e82ef004a1c4217dc5b705d20c0c17d8745004a1c3a2dbc6f505da0b9c38280250de110ce6528709004208543a5430984f6172a010c709086605cc0ba85b70caa19bc36087510eae056c2d2867f0cca124c341869b04261bdc01083091a191a6e63687548cdf05742d6840b0cd618b463582bb056a101c46046558b6e05cc0ca82a70c961d2a262c459098912b60b98175095909f60bb82c3089609f2256c4ad17460c260ea8bb8860f0c2432a86f5060e1b5232ac2ef05e21b22184c6f10e1e0bd436742f385e61bc438782f70e390bce32a82f306121bd232ac70505de1d12327c2bf0c9b05dc0b98cba8b970abc38645bd82e629ea2dbc70908662f222d5c6e505d61cfa2bac6c10d7e0bac35b45598ab21b2417586f48ab30ba418086d48a6f056451244fd8dee1d6417b873481030aec22c808089f705dc0ba82dd05be051c2c48b0e895b05cc23fcb7f173e28e2219c09f09662c3a215c64f0d35106624281eb043a2822203c177054e09ea1f5c5b318f104b6085812c878f05dc0ba8b10874712b41064345858614221a0c5870b0231a4170433f8966279219ac1fb04450c560a08a3085cb0bfc41142ad87b20f8c1ef8962833b0be445a413782ae05540a987b8825b05dc0ba854d05c9037e11084cf03d5036e06d82ff05fa20ba06dc8c9060a1f8a040c5ab189901ae28d8cc4805b04fc63c4021811a209a00ec5890ad9005e27c82b714290046096876f003a0cd4008833f06821ce43ae86b30ece0f1c5f08ccd0ec2008428881370d8a056c20386630ca2193400b83a90dba0fa404080db01be309c57f803100da01ac2de85b70b9618c460c8343005a10fc1d1413780421d843b383c7199a1dbc09b80170cc6318a00bc12d0e7203fc00b876f0a221d9c1e38ccd0b4a1d742158419068219443268693198a1c9c4d3850b0e2a13e460e852b04ce0e8a09bc0a30ede1d8428880210ece0f1c66685a506820cfc096873917c21b741f48345186a309c55f8663007a1714349843f086a149a010c75d188a0f1a00bc767004204dc0ce8017057e0ab200bc76f002e1d3c1f5875d07ba318c3318693057615d20cec0170e9e00843b7875d07d60f7463186630d2610cc2d28717057634b200bc76f033a0aec00b419d802e1d741f583dd0245005e09b80210ede1d741f583dd18c6198c3498017033a15d464782bd055906761a0813700421dbc3ae83eb07ba318c33186930866169421584190a0a0a9c156852719a6067451542ad825a1dbc2878511191e1cf411d8cde826f1dbc3ae83eb07ba318c3318693062a1c9a010c76f0eba0fac1ee8c630cd618b432f85df0cc61a4c2198137025a10ac010833f0682093c23f874f09f6092415687070e422f8439586af0da6344c45542ad8a260ab42ba44fb8ede1d741f583dd18c619ac316847f002e1d3c160816718f2160464f43eb88661dbc3ae8341067e04b43a38be10f120f4463186630d2631cc1538651195210ac20c85050f0a0dec61c83a907d6035c65144338ede1d742798772826f1d9c09b8772878f04b419f83410e722f843b141378ede1d741ee8c630b4a04dc603836f06e21c2c3b58cab0d8904de3ae812d0ede0cfc1a0877d0e761de45f083dd18c61ddc331865f0ca219543ba851106f60ea409b8c58862b144c159857485ab161c2b6428d8576048a096c28d062a1dbc27e86e70dc219bc3a786cd002e13cc27d859b0a6e10cc1e386cb05ee28742ac812d05a910ce18a876f09fa1b9c370866f0e9e1b3400b81ad0d960f1e10d82190dd6348435c428d8ece0a341e3876f0d4e1d72146c33f068210cc1f389cf0afe1dbc27e875d0ece19bc00b8021051a039c4fe82c118a10a3619f834108660f9c4e7857f0ede13f43ae87670cde005c393828d13fa1c52337c53702ba2ca227ec4330ee50c5621983150a6e1dca18ac433062a1e043b9431588661dbc3b9875d0b360be427985590d3e1a9430c862d09fa1d3c00b870b0cde1bec10d876b0eb610cc3b787730eba1d842cd84f307f20c52219ccbf068210cc36e8cbf181e0f3c3b7875d0ece16940ab8cb70cc2021c4de871508962f4a24aca57092933361e8875c998b0dec29d4bd397a6005a661c2b118d532fe3b7875d0ece1a9e3b186a70ec132ae0ad8ce893e70aec4f9497f82ba25fa4ddc49d13750d162d28344995314443c24c2582b6309264fc2c119a61a8a23fc2ff056e11fa647c5110e2d323611d827a990b0aec32c4c818b66034a639c0530f0917de2a1856c8177136c05d42398296165a05dc0bb059208e42fb8c90915703fc16e4805915620123adc49d09361c2c603875a8cd310ec0ec847b18aa19a25f1c5870ad5174e0ad85d319b91d3e5f182150e9d2f8e3a7821717c515e61308578986f30dc0904c6f853206425e4c21706ed2dfe5bf81a51791130e23b84c298d304f463c4c638b4a100a2abca810d56155c53d4c3781fe0932199c1630665303e19f8341140113ee27d878187c60f843c044fb8dc20f743734119819213ec08c4be3980e0dda00bc021002e00740088be2980f12cc19f809f06d92fee61b839716910f1e08083c68ae7)) (q (ReplayFast.packedGroup 6 0x1b5c39a82f10e220afc3268722805f01fc047800f02ee05d40008b1103de07e4017857483f300840f68c5a83df003c0bb817500022c44232871f08960c1a07ac021093a11dc641408f82ea000400781771622023c36a86d105ce193c367408f82ea0004007817716220bac17e871f0c9e1c3a007c0f50e4a0bcc03f8001004205dc0b9817505da2ef4115800f093a12840478323083200840f6877b06e2089a047c00104fa1d54025c44b0e35003e0bb817305da2ef402582d1059e008403f876503e20fd418c800f011e07e410f85a503de086c3ab421f8c06180409d82870af9023e03f80210116007a017c2190e95007e3a582190d85006e03f8175003e07aa007c17702e60bb45de8231009600840d7876500fe006c0ba800f043e022c04782fb02e62d540e6816b03d22b8c01786b50c35087e64e8c7d03f107c60ae815b02ae1b5c10c86b683df16942d4878c81eb1d940f7817702ea0004588873701ea1b6a0f7c4650e960b1c64e86230b5a0fd40b9804b004207bc0bb8bbd03e205d40008b1106321cdc168821f0bcd0b1e1fa846502ee05cc000802106321d2c0ae8c9d0c4e18ac349813b01ae0a7415282a70b02161c66083cf0ada13bc3af80530ed901fe03f86f8835b1194379407f809600840d682f28097012c163807f04361be203fc04b02ee05d40008b1100fe0bd439f86e5064e0cae178844b0e310c9e0b9817508662ec217ac04b02ee05d40008b110042086419387410d7e12742d48c890bbe19f426182f4864f0004010817702e605d4225846509ea0c9c0c1822b175d0c9e0ba8731060e1cbc22c8bec860f1b44178870c85eb012c10c817509f5012e3a5804b02ea000420c82f30d4e0bac17386cf0096006c0ba800f0dd20bd423b82fb8b9207aa17ac021093a1b940ae8689055e193c368427d82ea1064000404b858e05dc0ba8001162200840f686f70dfe088411185590b5a012c31185df04f90bce0bb817500022c4439b42c782ee05d40008b11039a0b1c17987350ab21a9a179c1cd00ff05dc0ba8001162201fc35342c7858e0bd435342ed83060082163c1cd02ee05d40008b110d4e0ba4183844b0dad01fe22583068003000403f81cd02ea12442ca80b1010501fe1638001039a01fc0bb817506060c3427e88ab0dad0b1e000807f02ee05d43ac85bd05d20c0434d874484c318a4341862b0baa00840ba8a2104c21552037c3f907ee1e0a000c00100fe1d2c03785bc84fb321c1b986fc843f143c096c0e7054901be3b882ed0e6d012e0bb8173064e327415382fa803f006c00785c880031dc40bb817505ba03fc283807f0042087c179818306a61b5c364804b000207a40bb817505ba03fc096827d07de05dc0b9817517822edc5ad832b08ba01442078b208003004417f8021025a1b240c1842d083610a421181e9167a04b4163842d02ee007c0b9817517b62d645da8bbf087a1174000838b17b1012e008807f02ee05d416e80ff043e141c1798353004204b40c180f305be14cc163842d083610a42118b3d02ee05cc0ba804b15a22b8456f8ae508c201442078acc80971b5c17f80210dc605dc0b98175071a0ecc01783e3176a2efc0258c95081a127c2df806f076a1a54302865a87c700bc0b98175192201345d98d4706f109f613e86e2876705cc0ba8b4f19222d621c6c6090bd217ec2e68173071a0de427f8bd4871b05cc0ba8b4f16ae0df60188d3686a701fc10f83050e950cae096817702e605d45af8bc517760cac5ed846100a2103c592432b802210b420d842908462cf2000c4db000216fa179c723060a1b4210fc07f00420bcc0c1821e85e705dc0ba82dd01fe0b7c2998507025a1c8c37987290da205541ed832b04c2189210fc07f058e04b40bb817505ba03fc0b98bb101e6008410f86d70dc6168415783270c56188c31085df174209f41a983b284fb0f5c36f421f825a087c1f183db0efd087e0b98bcb025a05dc0ba82dd01fe0fba03fc17702ea01fc10c821f04fa0b7c2bf865484fb01fc10c821f00420df40c1817702e61bd413e82f30de208ac5de421f86fa106c214807f043e0864245802102e605d40c184bf00420df403f8219083610a410f848b030605d40b9869f1502075c5dc437d80420e3424e841b085201fc10f8219091605dc0b981750cde04b445585070e521b4439986f307b60c342ce8479179e2e440cc837c8cdf0e3420d842900fe087c10c848b08ca1ccc37986a508f219ba353c17302ea2ec45b2819917d919be0b98d10871b106c214807f043e086424580210f1e1c041c681830e5e141c3a082f70b79141e0bb817302ea0b7c16e858713490e360bb817302ea0e343a088ab0dd20c3425fcbb116aa074c5e7438d804205cc0ba81ad05ee2ec21bec4bf1a35098623b837c80ff01fc10d827d08ca106c216850702ee13d41308791071a1e3a27ac6a70d750986010817702e626e411b84f504c219bc39846a780421c6c2dbc5b7118101fe01081ed044a16cc32a807f0b7911960bb817308c901fe03f827d05e51a9639982f70e3d1a7e0b9817514be073c53b407f804205dc00d817302ea003c45582df05ba01fc2c38145092a0a9434f81830e651a7e010830d03061b4234dc8ab0ddd19be0c18b548cab00842168177083605cc382816704fa31e438185070de20b0427a86f30306) (q (ReplayFast.packedGroup 6 0x256432c895e88670c24217c0bf194110b628f851d026110ae0e48425049910a623780d088471484068441b86e6031a20cc5210681105e2278c6e8823060411682f505360d4c098440f823e047401f440d980609dc597426f84de2e4a203c1ad007d0ff617a824887ef0b6c0e443e385b6072a1edc54102190f56081802287a7018c1af43b58282338a1d9c31f01ce00fa1c8ca1f145d025e0b28097007d07c62bc81f116150e3615f8ca2805b08ec016438383f60192021c043008200fa1c0c38107062d1c1cd8b3a87070e3c1c88b408703289c5a5437980c200fa144c16319b1000e001828886e7000c4d84099800602621b0c003125d0d4e001846286a3000c32e434980062dd21a0c00313550cee00189d68657000c4ea43298006278a193c00309610c960018a288633000c1a840578006015a184c00309c90c1e0018ba48327000c0c942fb80060e0217ac00309cd0bb60018d28817f000c05f420b8006082a131c0030a7d053e0018ca68297000c2a540d18006165a01fc14f00070bb4068814b0cae262c4b9826312ee00fc1fe83e9021e261c00185ef06f207741a4899c800700fc2ed800284c70e841cb89a1163e264a068c0d106c2069401f89dd086a02e44f38b1f19ea27dc13189d285e707ec0f54263887e098a177c2bb0c790bb60a58a330cad0ac620f850a807f00fc4c3897704e225ca01fc0d10562067c01f42b1856227dc50b827113910ac615889d904ee26da158c27304ea26ba131c2630b1908c611883e107a61f920a5c3cf02962e6c15842d185a225144a783d712710b4616883dd07a22522168c93f07a624da167c3d507c2252211cc23911850b364bf885885630ff415882cb85960f7c5f742cb90360f4440b42c7884a105c2464009801225e2158c81d0fa224e2151c38b09c214f42b642a185460a9415f824a853b12545d88ae303a22d52145c51b0a7500b615e8341139a0a842bf802c851313342644287943e093213ec10b0a9a287c170806504c304ac5f04239938e22f2118c7e707b6232a115c06d1a3d046e043811a843f042c2a683c907120b8210ec06d198d01960328473038d07e66a5835f08de15ba0fbc15f196204820f8cb9304c62dba04ec09d004506fe08083e5173501e600881bf133e04c203ac15f028a048403a8079026907be64c82131a9d06f6208834a800f169c00382b10a260ca2035c42b00d500460088a0a8363004441f41af80222f5a084c011021101ce0088072835b0044682417d8022319a033c01100cd024e008809282f7004464b41758022128a042c011010905ae0088c48826b004462340238022008a098c011085d04be22c8b4281eb10ec2e240df97722a3453040dd829208e2025c157009503660ac832c811f0c8c40240838b5a283a03fc2c110e501be08283828097167c2ad402f87f2185a00fc4e10bf1006e1738812801f027402240078b4e14c2000c5bd000e02c400084ad0df1000600d800f000e01ec000817503d611dc10e80a302ee2c440108737003e1da4173849d0d12101c389401b8042001c10c821d00361d5424e802f0262003c03d817503d611dc0bb8173009616a43f9872301ce0a943ab850f0379012e00382190ea5006e010815d0096127400d404b800e08743c5401b864a04c4007800700f600040ba81eb08ee05dc58880210fe604c40108a210cfa177c0fb832502ba04d418c817702e61cfc39682cd01ce0a942878d00800f006c003874a805f05dc0b982a719761c8c155827b0e21001e179817702e60b9c00382a719760a9c0bb8308800f1b0c010801b000e07b40ba802f18d618ac2ea855500d2037a017c6c30042006c000800703da05d4017872d0306088424281eb00d215540ac85d10926177c31486950aee0cb2017c00705e60ba417386c3003600042d7800f0dfe121463b802f01f21e1a017c06f004207b411081590042022c000831902ea12140f580690e32340c0bb817301ae0afc14e401b801e000400385af04360bcc010817302ea00bc0c1801b0042060c2168177083605cc4fe86f104562d44139850b178d00be0d682ef13fa1194386401b81061252003c01b000e00840bb817500022c4435f874108ca1c7c2fe8742800f0004007801b0b6227f400d802f000e012c232872e809700840bb81730456060c5a88271162d001e00d802f004205dc0b9800708ca1af4115818301ea2f0a003c00f0002006c0b18c41005e001c2328724800f0044010808b085a108c20d8429167a00040078333054e08ac025822b00420c640bb816b02e605d40c1852513f22ebc5a88bbf0bfe180c0d881af059605f40bd833b0c2204ec14580dd01b2146428b8006809700840458001001e0ccc153812f030614943098288805f008435d871b003611942db401b804207b4113400f82ee05d40008b11001e00bc00d873f06561b9200dc01b005e023c007817702ea000458887410dd20bc4025401b80fe006a07ac4590d8d01fe2d48021093a01fc0f8802f0646003c23b868d003e1b6c08b85d6805f1d2c047800f00fe05dc0ba8001162216ac0f885ad005e07ac0f780f50dd107be1758736805f003c01782eb05e500be058800f02ee05d40008b110042023c374849d00fe16ac017857504c2330c376408f84fa01fa017c00f00fe05dc0ba80011622023c017821b0e46) (ReplayFast.packedGroup 6 0x7de1bc81f686af0d5c1f44703810a15aa351c7cb13d21f3a216c42d0d451c061e7852e86f301f403b81351945017602e8378856f211c43882b710b11bfe1b4803e8bf317e443146fd922e27a44a744c78cbe06ac263453f8ab214fa37dc42918e1170e22e85c28df31e7c4f487a48def31541a146f59a4e287c502455b8b4a271228dc58708a1146628c851b0ab51bce0a380448de3301454d81a516f11bbe40b890b05d623da2e1c43d0b8605fa184c3090709043600a810c8ddb205c03687ba8c2f053c30b46eb817a09220c3c42d030e1a8a344c4c301a10fae0b383ea8c5f28f457981a515a90aae15c82ab10a5070e25981c2838b0dd400541c3813e08320cdca3b034e066c573402d83f614ec110802d038a1a240e145f78bee09ea29dc1fb0c5d0436009810d0085146e0eb81dd16c5146629d8b8087ab14641ea851b17011ba643b89128dcf02f412646e585ae0432370c2290dc20882371ca1f1a4e0fa2370c0ad041914661ea851913f51b7e19982288dbb1114163850a8db701640ff89e08daf1a0c36946d586360c8411046d388f21302206c40d16ed18f605e824a87ab2bc45bb81df18010b861f88cd50251070616f82e103820f52256c83d0c7a116425645759052246c175890089db289419687f512c90ab615683dd0ae912b625688f305f224c2111c0db09da22ba110c22106ea088a368c14d10b91b3e04f83768cbb23fc48b82eb104513fe27f8596847f08fc086463d907a116431e4107820e05aa00dc01b011e23b2200c401172903d621a8459120901ae46c8927124601ac477407180e203d224dc49d09361f62172c2e5115a1f8418288c2820f0064083803e83e326e40f842e585ca245c185880685cb0bf417244cd8d662e3a256c63d1021118e2b1855d095904fe0a2813e873f04241e643938b1e133205ec0bd0cb90e062318381073e0e4a083c2a5020e34fa366c80f09c615f606080bd0afa091a365c42906bd179e2d885e688d726fc183442988d610a2364c8c5024622ba193c16119b1082e19386a1041511062098440895b0c7c25646c782120fa2362c02514251b0e241842d004a0d02360c3e50251112616b844904991afe3db81230f85196640f8913129619644a8448d903e11644104353888a158c1a9848c8d7b24f422c893a8d77104c5d54489884a122235cc45910051ade47e845909791ad622c88708d671acc138825916551ace5fc825f166d1abe5b88b0d04b62e1209fc13f02410876180821c8543039c1504073800201ca2fbc4e3050d01d60008074836300040d8423f8a8e08fa272c5a309c9025e1908096871b039c1c645458b6217da1fec4eb07f901be2a2806e829f06040a746a7889e0342352c5a31a5d046618581188cd31174334417d800205f234fc86d13d2216234ec88b03062352025c8c3114a22f402587e08d37245448b84f3121519f61388273166519be050803e85ff19bc33e82ff060a1f9a346c91707c2201a232c4650bf60ae448a44658bf622b21c9c39308ca30aa344c41d0026063a33ec8b106162032337c83b125a0bf446744ed92420c2c40442a989da25ec35641d98cde076415c88e1122a0aa4410466f929a22f415b891087f70fec01f465d818200fa11fc23f05bd196e40882b30fd9195e4a688fd0c96245219ec657067a22c417888ee867b0cf417e88a68caf203419e87fe8cab27fc460419d833a228a327c01b11e9193603081ca8c0f181c140446397be118c66583808c531aa41ee83df104518964838c2e8c4316bc2b745d18ba2217a30dc4a908990d6e031835a8c2f010c0c7461389c20a02302c2a713d118062d284f9131a32da2fdc2b5057623022fcc87d10f226cc09145078a86141a2f3c54101a1175e4f4887a8ba326b443e45cd94ce299455245bf8b7e17262e28b8f03422ab22e2c1a3034e299a2dfcbff16ee069454c439987420e6460645bd94a22c640cb8b0a8b6f21b465288588b5706040c6814f845a053a0a5c41d084a14840a545a1971a2aac0d28c1e83ab2b640ea8b66839f076c0e78aec85d30ba418087fa8b3729ec5d18bb903aa2dfa1fec2d901820932081c2e302060ff416f41d197d62bdc0e88b8c82d70c7c0b58023007e030415243fb82120f4a048c09107f5165e61b82808b2b2a7c60481a516f9125611d849487b30b2c4a2893907b22072282c3070a0910d621a891e8b1b24fc4858817127a321449c457d863a00fa2bccbf503b115de51a81dd146a074c5f6453f8a7e29ca2bac3d1106914fe29f8a8e8ab72f9c5bb81d3180115662ac8a6103ae299a2acc1d303ba2a1a2a6caa114d503d62ca8add03aa076c5b5403d807a03d22a5c413083e141229fc1cf155d14f61de83e88a772fa40e78c008a6311c40e2452f917a149609188ac8a37076c57a451983ba077c57841d991820aec44d40b3816614640ec869c8a332b540e98ae88a2f29ec54081dd03c22dfc51c45078b5e15aa27fc30705ea0a0227ec93909f7048c48544f5885a337a273c5a30a5d13962d2859b12cd13362c384cc89b70f8440544cd88ea10b2264c3091941130e183850b0826148225fc043031512c64698248895b10b406844a38082064224ac2bf19bd12460a7819089170a640684465873a0e02231c38107422f7a063c0c7004511861f087e0887f10940e44435905a))))) (q (q (q (ReplayFast.packedGroup 6 0x102a233c467185900462ae85630a02004224dc8af11da0bc44044467834a2ad2231c8af0c96231221ac043052e19ba047c223011e04ac1c043fb86da0dda0a0c147028204821f2c65510210a4e149829505b30b6406e803e85f72b240cb8be484bb06940cc8a848487090c549825d0e362d440cf8b72833b0664525408f833a1f7c047864e85f3062c226804106d90676047819d0fbd0b561728a7a825b126c4c040eb9a56165a04ec4e50b3e16a44b4409b81360272025c2f9009500762c1801c8133160416a4013825a0b12003c007088a026428584e103ca0eb42848b110ac6120c170800103d20bec1978219041e0b04094801301d61c4423384a485f7137422282c508c6039c1528203044e0dc44df42e18ad225d204cc2c3000e0afc07780ed013208444ba800103ca157428085630b1600460a78010813307a401c84450002089c05689750d8a15a42808563025200441ed84510b2210bc04c83d90d55090e53d8a930e39036e11786fe819f0fc44e889c2800f033c06d8007041e0b120b5cb7316a2067c531400783d2033c06d803901da0b141988219065e001c0f2837705c205ac59389c300e60f945778147001e11341b6416b86ee00e407682c507b6003c38980eb8e2e2302067c0cf0422083c00081e503d203bc07680390b1606141fd40cf84860b04113800701b603bc07682fb03d200e416083cf054e13ac36481f1052a00040f28477015a033c0758b2702d50bee18f800103ca07a42e38d33054a16042c7851d0992004469583f084870c7c00381e905320b04113890706e2120c2b085670682053c25a40db8586036a0b0ca7d03322ada06dc00702c2036c11381e50b160ddc1f38573143e181c69d40db82c2001c0f284830ac2159c15f80ef044e0c8406d858b045e0bea0b0c007086a07a40b08d2b0002241c3198567004a090c0a484fe886b149400381e508ee0a9c0674243863e121c36140cf879e0dc41f48a1f019e048c21a82428b17136c113456d920624ac17588388a8f0a041c484fa8a4b079415f839185020e4427dca53080206941ca44eb94a628ac0cb840089d324441e8890e85b300fc16c863c87af07a409440bb957e2a545558a8b01762af21d8c8bb07a222f216ec20d044d04ae50f8a2f05b9001e0f281e9000e04a41c0830b0b8e07c409582ff917a0f7c3f0412b83ca001c1c0830b0b8e07c40f4812902560a9c1d8852505fd0b7616f82dd09d225ea17fc3d705fd0c2e15f830b05010ec61d88b3487af0f5c1c8828105890f5e15f85c716220cf42d0433f88b2130207ac45918e9006e41d83d71065001e09581e503d211dc153801b01ea0afc076812900720a041c8800704220cfc0c6818b083e0054143893904860b2c4f484359322116448f433f8002026449c82cb09f5026632386f30211001e0f2801b054e04ac15f81e9025203b4077822709b6060406d809915de0e9400389e90f6e247448f891902b6116408a4007923625642ba895711ca1164003424393d2247211ac4590d49033e48d857512ae033c4a940f58036093c09581e9039a0a9c09480f4820b08d438f40f581ea1aa46168171174d036e11380938ae60dda00dc12b03ca07a415382c50072006c06d81f107fe171c15380db025203bc073800114f61aac21a82430596287c3238105078a092c19f8093044d090e48d82fd1051024e18f82430482024c19e833b059603ac08444358a861504165833c803704a41538435003622bc46288c9190a1f8a00dc12903e20ffc00d44db83860dda06dc8af13d2231200dca7b0d56006c17f80db143e136c490412b858604aa185c391070104ae23b8219041e0c2c160858b06620cbc0f281e9070204ac2a385bd0ada15045cc430b841e0cc410c832f03ca07a4160831b061613ac0f845c78d5a28ba2dec441031a1aac53d82f9024e08e608082388b17227c4628883118e1ebc0c185a90b8d0c2e09481f107221c7c1c0858b146e1c8418585bd0e1e09dc0cb8bd08d5b287c356472192b61f1444c895f12ba116461d471f831a12fc1fe814e8a8f0b7c16e854712f60e0238eca75175a067c5b0471b94ea097453142f991861f8417c88a48e3328bc1d286ac8e2b2c4c13a8bac8dd71bac12389bf06e51bae1718103028e26fc375423f847e0e2a233c4670e291c5e440889d0f5a17f445f47158d661c5c38a44678d6609c4233471784be06645de471596320664585446784b2066458b43d388ce0f4a2bec57d04910fee190837707f615ca1c8c3911a790fee233836907f51c4e18d81f10e2613ae2b6854509d6091a389c12b00020fa42b08a1f02120dcc1b383cc8e2322343dd88dd127a17f449d458b905a20ac3f887db0bfa1e6219fc4670b16026419f470f971a2c2c0898ad68c2728bc309838a8e1b299455b470b9472069c56d423b847612542c382de8e1324444b7881c8e0f039c65146f7830208b408f811d00860d82237c46f18f50d8608f811d06c111ee37b847a87b706340a7854300270604116818d031612fc0a78013002a0f6a210c1a1034e2e9a1cac42119922d141ca8b3e87ef01841fb45e3883e178a32dc54107d10ba61748a2d100d174632d82bb055e1fda181c3030ba10c363de806d10390c0e181892d061a2032181c303060220ea115c15b04551c163148b2d129d0de611084cb0419) (ReplayFast.packedGroup 6 0xf6200ec0ed00260b0c1108097057e0a9c1ba8071003a09e404c83030d6a196204cc07116220ab200ec07104421b54140857107fa16d42fc85570406053c17a842280271b54009833106ea026400e821505820dc4083c5090abe11ac28589ef0d11026600e8013042a0b0436a80ed02ca0264195827d07d10266056801d00260cc410a82c102ca041c1f8809903e20f6c0c14107879e085416086d502ca0dd4038810703e20fb42cb410791821f244268841109611644dd401d80260cc410a801d0a1204242b785430a620074009850906620854084856f09be0b04060810682130dd436e41078a122c441ba856f00e2150414e8846803b004c1988215058205941ba801d0a760f6c0c6818b020a107c521801503e23284038826d11810076009821505821b540768165003a0cac13e8545015a0cec18b8230803b004c056801d013207c43558a7b0b3604cc3e44099858205941ba82c70af9007636a80ad0676004c00080ed0ae20dc401c84b3012a04241184013803a08840f6802101da025c0b280ad0daa0b1400985090aca157c0e8809903fe018408383070a16105401c8095038207220e8c203091502660b28671017a1b8c69f4013858a00741e780ed0442025c0b280ad0daa0a9c1ba8099066a041c0f88013118209bc0e884db0a3a11642178394820f018416b843f0c79026616280ad04421b54153809907fe080c14c81f104de01c41a083f0813307b401083a3041a19c41178589055200e41cf83e8803b03b4110809702ca02b41ba801d0a120b1404c833505aa004c28e83a719f9026600e82c50a1213bc11081ed004203b404b8165015a1b541538375007202640c2829902120d4c1ec8071059a109a04cc1ed0042083404a858f020d00760768221012e05940568375058a00740ff833505aa004c2c080990462117c17b42d580c2130c15483c8803b059415380ed0442025c162803903da008405686d5003a0ffc0c281f1021209bc0e8832509f50076106801d05a90ef62c08c78862f0b5c2cb42cd90d221b4166887083b3230c23088bc8167076405982ac85e31acc23484cc853b0bc44364183908e220444e818305390bc6421886f0f9a21c4428885710d612742d4851305e20c5a1adc3bd06b50fb64aa827d07d911e60c280948607196437e8479060627a434689910dd2216223ccc2308f216da01ecc2318222ab401e8c1489870c7c1d980bd098513a61a48125029203ec31e82bf049912ce0b283750582085419884b289b722cc09188cc8987018437243c9879232640e48549078912ce1e683fd0dd512260f08ada88c701c429d8516879b00fc05e83c6820f0c7c083439f879a1bcc1cf445f98ca0a5461444518f6a048c3de44499502037c0eb8a7a888315ac28d8702885b1aec2908352884f2114091884a8843060c46f405580aa0282121c7b713d21f0a118c6ab08fe29ec1218231022e1faa17bc6ab08fe29ec12181170fba1f2417b87ea81270044267822503ce004400086bb058e2f3404942ad849216da0b9c2ad0859031e0d680c6803705cc00d4411831a11342a786a6835f034422881ae855b0ab427a40cf819e04a21eec8bd116e0f7446141e5966e0694585404b963a065c52a40118022133c0034011899e012c0f281e712ea27d4008858a881b108456181a314dd012e025844503ca142c284848513ea158c1138321060e080c2c5404b899e012a1f2cb35171a097c5fb42cf929a0f444a34173859e160a008c17300210f4e24086f4878f018422442078082081a1d8c31b0bcd0c9e03d8326870b01ec31242ff8b02130a0dec33903790ab60bb841083f3016c0fc4079878e01e2024c4e91215006e02482ad0035075647180f083a31f8c457830108c5073e0e781d503a1079e0f3804b091e0b66225822884930ba42c94235923e27a44ac41e78096079c35d82c7091e11dc12488c104520c6c0b389f5044a0a9c1608521046a13ec1c2842f040a179a11ac8c50fc6231c0ab85a50469092635d82c7091e07c4129837701da08a42d882c10a420922137c849108a212c3fc87c884db212427f884c84930c6c112832f0966027c16c40c18492091c0608c9a80db01b44234269876222da0f3c04b04d2002435d848f04da348c11481e706660b04112819109b509b62478999058e092412580e719fe0d24367845e84d3012c4e1848f0d820f4c0498224839f073c0e8425384a609b4134826f161509a613482671629094e206867d170609d4584404b800e012c072c00103ed012e00381e501ca059c63c857f009632c4171404b87ca1224220800705fe039410784770096094c1258015031e06521f2c00713ea039217fc00705050396003828301ca0bfc12981e5044e0fc438c856085ff001c14180e505fe0fc4232859481cb001c141847703ca089c303825306ee070c0728cb101e2326c0a882830b7e0cf4213899b0cca1a0c26084590fd20f92303c1e5000e0a0c23b88c105fe32c464d85bf067a29fc21345bd89660dda2b0c08f07021aa42b0459f82b61e52136c26b04ca09b459c4597817a09122c1c8a9129d090e1218a7a8ac32cd45c68277184101ae035891a85f315cc17c4207840e062a292c2d306d90986130824689ff11641ca42ff85fe22da275c16300e513960ab840a89c31694295402b805600d45244235846a)) (q (ReplayFast.packedGroup 6 0x8ce21d823309ad0a7621d834284cf0e6c0de41c7807a071a128c26504a2099c58342958dda219a149cd5303d50a3e25485bc850f144c27041d78abe15940a740958b620cbc0fd83da80a3075c1648051012909fe1cc8c128243058c090415582aa25f2137c0070125092635c8800847f0a5c25f422d851e17fa0e0ca39038229ca10fc5a3098908262c7820880e716440394041808212aa10cc15d000e167a061c0c3047d085663584ec842310ec23d4103863a040a104c59105fd071e02e81c6839f083c3e641c983c6335a05fc7050d5102be6a283b7084a017c1c580af017d06f658a8a5d034a2d32089cc3d1606044c5a641b785760abc47441ad800e089a0c4c3790451008e01188bc82e7078c0fe8220822f073405840b389aa06f2053c2f5016501d62c38581029e01d2051c0a7022e0bac051411791fa045c35b88eb057623ac00387b3022e12f45a18536822f23ac12488fd0b4e001c3d980a702aa084c44482bb065a18ac2ea8555022e05ca053c807014e20720b9c1230e11029e4f988fc814723f40c4870906ea1ed40b9865d0492121440382131116028c1b789088147022c2d281570942028c034811703d6131c66e40a38116028c0534189800e062427786b7097a1c243a4874d02e6197412482e90f6a00442b883cf18a6283424b84990872318427886ee83131adc25e80070f6a2d4c3844183800e1ed20b9c17311e2201a0b9c30513d501960fd81e300c90296052853682cb2c245bc839716f505260af8324825b078c16e410b8b022f8a084c0070021041e21a84be81e70c2420d40f1865e15f2067c007044902ce149857c8163001c11440ad82ce16cc50140a38926199433f409786560b6c136846d0c19025622e81b680f7034414a837280eb0a640c640738086105a030c471038d004e2eb8860800f001c0a483210636004c4e1807b0441008e66088ac800f001c009816500ea03c2003c0b100460b0c0098007044207b4010838d007202b41b882a702ca0dd4076833b020231fc0d68325012a0cd410181890252033c1e7809700e22ff442d808509f611d42808130800f004c0b28cd9071a0dd40038211025234ac0f5807513860e141e3864d05a60a0450d841d039d008e01c80ad00260dc40b2837500c2008c1608289042a0cc42cb8075025213ac083809503e2063442386bb08c5008e056801302ca088416281ed01ce0ecc01080fd01f611e40114061807202b400982a702ca0dd41938219000e084416280e707660404192812903d601cc1e7864d012a105421282910a1607c40304097858e1aec20c406191821b2427f84da8027004c01ec31f06361f54116831f06420c6c34e89e90842223a009c0b106e2004c01e821906ea0844030809708ee16fc09983d9043e1c2437784bd07be201c0ae812c812f0184009816506e200f410c81eb090202b42df813307b2087c38486290ae2007c5004061802605941088371000200f41ba83e907e215040ca8061090e159c241814f07b612d40b94061807a06541f483f10a82004c0b2821106e207ac2408182807b0dd40098007054e07340b283710422086405880ad067600f404b801f03d6120403080a3049e02cc1ec810b19de0f12059c29d09fa299425240a3854e0dd42848287140227a41ec890b1226245414e845917f5025e2b885b50166025a01ec001015a0cec058801304220dc41ba800701da05941f483f1077200f42b2803903d6042410483da807b02b419d83e902160ee41e780f30162004c10c821106ea001c0768165007a0afc14083cd03d500f61ba8013000e0a9c01e827f0d6e0e5201ec375014600f40e48287091a195c4b6852e839f14840e7420989020fa4137839f04120a640e742a99972139a14ec467172d0a1e49c894d1282207448888bd0a2213e40aa898481bb068c0d08ab6817b0d9c031c063017a037213fc57513d2126a137c3bf07d109b603080dd08e20f8a059c149028e02ca126cb2317ba0e5c5ea42318132063a0f0c50d0c6e213a009c0b10025073e2b2855f01b902ce05f80b28393209422c823482d307840b4401d83f60652009c01d00260594569853b0329060e0788cb10306038c2f141c183c2299a0c9c06306b9060e0c0822d15a632c40c9406787b204ca00ec01d06e2004c0b28ad301e200e4071800100ce0654471841d013217dc1ac4133881a165205ec3c306bd007636a801302ca2b4c0788cb101c6065447184bf083e0854650801d07e2025e1c0858c803b059420f83750d76025c6588ad3003902ce21789bf0991026620982b0812f059465e8ad3196209fc0718c9b0499007664d80b280271b54076816506ea004c15f82c3044202b404b801d017a0264140844513e1026600982bf058603b41108097003a14ec0f680210132042601c80950d8d02f603080bd05ae10aa04cc0130586007415f853b054e118c3558a7b02661a8a012c0bd05ae0ca200ec01d02ca004c05682bf0daa0dd401282e105020fa416380bd050d009600e83cf00260b0c15f86d5054e0dd4038885b072209e44838025143615942af86e1029e108a00ec013003a0afc36a83750212060c05682c3057e1b54153816506ea0a0405e830b058e026442d4109857e1b541ba8109030709e42e08a1b085904260e780ad057e1b540b28375050202f41638099850e) (q (ReplayFast.packedGroup 6 0x2d44858935013a112c45b82b902061af408a4103816a242c04e844b116e0ae410d821710ce05e4081409d9272169405a890b000e1eec49f809d0436006c433811b1902011a04ec93f000e1eec49c815b12761af4089809d041e199436b88668227223400387bb1272056c49d822519d2011468e80468207001c112801b0666002c14a8ad4816b24e449e80070f7605640f0897d0c56199c33f4093828e095a00dc007054e086c00d80930016085c1608009031616cc0b3836f00aa03b4170831d0296040405a857109de11243d0886d02b621c40a688688037132c1378217043616cc16182c102ce03b40a58071003606ec081834501320c9c2a0818d0abe21b409482cb0d55040e0f8884680373364081827d0a861f341f7801b0a12025c19a811282970b740a581c6848b09e4284422d94f6077454040a7865e029a0ddc1bb05d5046e1f0811a83c30aec49e41bb848a078419241a388e20fda0d0c70b03460684522406d80da011a0bac2fb0e39020615d845901020cb42bd8528824b058c080812481e706ec02b8010816b112451186aa8137152c0c8406f93d22532022c0e505820b0c084821b039a043c003800101da05d4221806f118201140a3814106ee026c1b4836b013e02d417c80f30a1222dc13084f30459098645087b1110a17f4468404581ca05d407682c10586057c593821b000e0004176803f055e03ec080804504c20ddc10782f9053e31c2130c0070022072c0fd829e80df03940ba80ed05820b0c0af800100de0d7415781f1008a083c04c818c80df086c003837701ca05d407682c1058604240008147062a050404d836906d603cc28483e703e201bc13040f38b620c8c0f18cff01e50d7617683248653138c194432b80321422191c5b118ed0a7e20e818d05820ef414f41df800e0dda039c07303bd0b6616c8afa80f301e424a43218b020caa01ec145007900960a3802480c70c0c0314029806e00a20f0c37503c108ae18d84e8842b0004220412d825a08a2105c3230429077e1058318817b0c0c05e4025827a009209cc13916922cfc1c78b4482732b041ce8bfa80db01b43d6411b8456347409c811b0cc101e628f807883b7133c0e040f58b4603d20e0cd2306ea0064283417782ee07040ef81db155d0c260d28a5883c312a4253898e812f0784321405d865e017404b894281b7120423980da84ab0794508826b04aa2dba16cc1dd09110b3632483608397083c0e58010806b086409b880c805700dc0154027806a00cc01342a5849e0d74129424b866216d2123c985125108b60de823d0e39074e13882730379073e0e985c2813b0274205410d821a0642059c2f502020c82056cb31149e069458440538abe15940684047808e201c40e81cf13d1011e123837504962084152845708aa091c10b87d706ea20743cb81cf1032144436c8047033e02b43f780e10d1608b430a860f0942127c329869105160eac0598052854b091c1ba8797103a056c41081cf022a2062123c821091a207c0e788190a22139c34b8667000e1e5c5ae881c839f0b3440f82a5100e20840038797057212343f0844b1046207461d8247039d0b361528807054e0faa152c2bb1041092e1b782cc848f207c40e8b5d0cca1a0c24686d2839f073c3eb42058b4e023411d40e9870e28bc184801501d229e41524011802207aa0e4c4fb0d91063e1b482e082f7169c11d4177948e28e40ee8a3e805300a462f417580fa00e2050c14f031d006627181750a0605dc123824b01f6005400c815f13860ecc09285650abe266450180e500f6081411384a7014105de07f8cff02ea140c20a815f138607241d986cc82eb0b640a0813f0692138c0bd85af05b204a40bb81750abe03441d6819506570a6c2278191002a0b6a16cc2d909c605dc0bd81750b5e157c1d680d106560a6c0ca432b823e04742d7832b032905ee0bd83ad01c90b66271850b04f232ba0bdc3ad0dbd000e2ae856302f603440018109088a12ba0bdc56902f60f5c267800705b105ee26e83a6804307b4010817a868321c442c828d10d904ee1a0813a86c30d04336435f8a2605644c240e781ce0aba1aec0a703e10d661e7812886a71544284435183c626521a1c0070f850d061fc83f512810cee1b78932853b00c414e422d845a1a52185c2ed06150cd656281a5175108f601983ae847705645754079847a08ec03c84948657010c17b423f959a2b2c0cc8ace8233167408c403d807a08fa057c03d015d0ca601e86e6812f00f404b405d807a0172079c03d01e5052601e8148820f00f4083407b807a01ea053c03d014d0c9e01e8688804b00f401241d1807a0742192c03d0b2d06be01e81ae864300f420840db807a036a184c03d06110c7e01e86fa863b00f41b0431b807a103a18cc03d0c2d0c5e01e84c8861700f431e410d807a0432183c03d0d950c0e01e842885ff00f428242f7807a124217ac03d097d010e01e8042800700f400142eb807a0dca174c03d06a10b8601e833a85bb00f419542db807a0ca216bc03d0631015e01e805685ab00f4183401f807a007a169c03d05e9098e01e826281a300f4068403f807a00fa166c797104220542ad881c858f00f421942b183c61424016c02d0329099e1ce82668183030458841318a02140c09842af807a057c20342ad9a9e14920f2c1e514a1) (ReplayFast.packedGroup 6 0x4bc22c853716a601aa028c4a50272069418480b7047900ae05280508053074417b4027805600a4013416d8386077a0b2c4a50139010e2a182df1a460d42003c0070085031e0038254800300040634143800e090a079c00701e504c60008130806b001c01a4137800e072a09ac007131d01b6003806c80ab001c02a4019800e0062008c0070021039e00080e6825b0004157411b800e0a3a08cc00708a1044e003812c820f001c0834111800e0fea07cc001073d03de00081ae81e3001c1864009800e0022074c0070d7d034600083928177001c09b40b5800e2662054c007140d028600387ae8123001c3d14085800e1ea203ac0070f39019e00387a480bf001c3d34059800e1eaa028c0070f8d013e00387bc8077001c3d64037800e1e4a018c0070f3500be00387a08017251407c88f8800b2acc5ce4003954a299c0018a3f14f609bc55780310b7e09bc557802f14f6000c51f804d000e12dc0028a8703f6089c08280511521000e0018aaf0016078c543845d039a299c55281e512d62ac401b8a650bc2093c1a9400b94ce001c017824f0016079413b825f15620cac5484003800e133c0f48002800b10c422e816f08a6001401d8aa4800b013c533800500a3097c0f2404f89a6001c25b806908ee06ac54885bf14f6001405a81eb0522093c10080f1045100ee19b86b1053900be2df8a7b04de2abc2e6826f02ee01642ac40058b7e01342e28a7b14ce10dc0cc84b704de2abc25c84bb08a61164017800700a214fc0f68007096e0144543826f155e11740b68983154e0ce401d85e90c1216e42f281b50366135c002804f0a720d341a58515059a0d9201dc26f00be2aba017c00704de2abc5338051150e117429f816d044a0a4c553810506622a4446082bd031616ac01d8533005e17a402fc0d100660792017c3390b7217941a6834b09b200bc048888680a32304021c1fb00ea089c15e832f0662081c22681e0805b0a0c2678013008600b403840438116000426785030442010c4cb80510c42044c0c3808480a3022c1e783408087004c1ba827b015a00643e685bf02220682009c4cf0b5e010c009806703c6086c265805114f602ec2af86e3014501462d780430426004c1ba8a0700ce196c0504043838a004e2d78067099e31dc08e811f021e15441ba8001096e004c0e6807700fa084c0f18443026a0c6c021855f00320c6402f8a7b1502037c23e86730cee19e430486390be2187c05482f101d21534028816a81d309c40cc837f163502a60c6830f059205aa021c01300fa01dc00081350426133c03386410b5e0dd41b786f70175004e021801b0086019c08e801302e60b82009c067023a0dd40218221095202a42d784cf054e01a40c48089017613bc07486f9002605ec08d891081d3133c22440bb888e0852054c20105c1010e0338375133216bc2678c77023a047c1e78333044212a40ca82e9008602a438381d50af2075c14140a9815a1464378885b072e26a40b281a51539019e00084cf0c42044c2a180a900ce0ccc02e81f70286146434f4067899e02a4310854100cd02a6267857101520dd407489710c4215042d782a304f2093c00581e304260734503811318e20f6405d82bf03161912054c4cf17e615c41ba80e90016084c50389710c42150c2d782d519fa02a411882a081d3133c5f98571054e18842a0811318e233f403485af06ea006418a80f70426086c08c80a906da03a404e8139094a07bc0f98049059e27a42d387bd112e08ea0f9c3e504e20c220f7c2690a5d04662678571049e2fcc07b8443039a0c541ba810f054e13bc2d78551096e057c15f82c7013a12940c685ed0bd6187433a847d18860c444f488df0f7a0d7c4a640f78036133c5f986210a86044c0a1837513320a9c2a085af05d21a7c29f809d0272069425240ab899e150c31040a980360b12045c01b07d5018621b8431172101761538cae806300c402e85be806300c40348177030221bc0f581ab03f6224400387bf011607cc30185d50152056c4a5403180d205dc01884d1099608442df845b08ba2aa454381ef13be07ec03a8c6480bb01342188069080a19a431886350b7219d40d28b6503f62e1c03a89b506c612045c48c5d039a118c0558221019e0a5c2d9805c809b098460f826f1846095c608806905b22e3c532829d0c62182c31d85cf0c6a19d404e804d182e29ec07b804706fa270c09f81410692057c5f6806106b503de06481e4809b00c421d804d06aa350c4ed8c5d0b0a14d40a980f70231095e12b8af884c30794608839d0139095e608825704de308c5c78577013a07941cb8c1b14ca093c2e386b283cf032404e40038006079a055c2910a75010e02180aa80b307ec03a805884af078c0038009015629ea12ac94f1a621f02128c001026908de127809683c300f4136803e838f095412880ad04e2096c5b6419384fe079205ec0bd032506f64a589e9122501860fd82ac80b3016403040d1887a05fa030c1e30db60884030833101a10416148832f066204120ddcc0b154606945c141a1834218ba0c6c02902fd05e60bc818d037a09cc524418d84e209d453a417983ca08dc13b8a66829711cc1d1411b82b61b44430411592c2048c4924027804e2c32089ccfd04c5040e18d8570816b07ac1124003891e000c005409d927a001c3dd893902b6)))) (q (q (ReplayFast.packedGroup 6 0x14c2b4804f00220bcc347829b0961013e2b2855f1a1e08bc02189f502ce01ca021c00b016100ce687822f0086270c1f4402f80160d9c0ef401b88ba006a014c00b03bd006e21d8c57068d005e540855300271c7412e8174801700a400d802d054e002c4f4804e801700a4153801b005a01bc014801b005a056415385a712fa18ac333800b1a622502005c029003600b40ac82a712fa188c2ef862b0cce169c1b78013142a005c063800b008e0144499808d005e084c02a82bf03ce22f2017c02d043a21b2005c36f002600a400d802d054e00bc1e581db13d2188c30c862b02b20c4c499894511f2002c0468a19027622f407082bf11bd005e014801b005a0a9c50a84f30139004e014801b005a004c2d685a71299004e00b82130052006c01682a7002600cc0af8cd900d2013c47c80d90c46177c02a82bf117a0b9c0f2406986b2048a019c017042600a400d802d054e00d419686230bbe00cc15f89e900ab013c44788df16d20cea028c02900361814016403383ca011c014801b005a0a9c05182e505fa1c0405540178052006c0168033002e011c18081e4802f00a400d802d054e01441e781230232253402a894d005a0a9c012852f002e250202ac029003600b415384ef142a2502028c013025100ce0288029811600cc016805508ca1c1c04e80470052333c1ef8341008e00b46528cb3014601e40fa4055805a27a4019802d06de06540c08933009e2534046815912fa05ec38386230182177c1098ba1111d00ce016819503021f544f4804f11be05644a689410cf625f2017c36f0026120426781eb005e00cc028c2a700361a7a017c4810026133c0f58033032a06041a7886d005e2194438867f01aa19ac421862d042e30fc016403d970a2e2c05c81e48067004c267807106de1202014c2bb12990056014820c802701a402882bf049e006c00984cf096e005401989d107e2009c17080250a96128c540817308922ee422e81cf04222e72019c01300aa00f200ac06b00d20144127801b0026133c00a8ac714b629c40ee843d006605fc2f785db00f6023c05f8ac2811f01a400d8051002a296c5388033099e2b1c21e824f00d607740bf85ef0bb601ec00983f080f729c4019824f021e00940658279152d0056035806900a20afc127801b0026133c00a819900aa00f44e883f105c200942a584a3150229f40ee8a64807b00f43554055879e02fc2e582d0802b133c539843100d20144524836f049e03bc53480b914da0e2414085bb003e005405a821300a900f6268806900a20afc00d8013007a084c4ca80090136009201ec2bf007a02a40c5406b86de01a42678051009a01840f28003057e093c53d81a50c362e1426880ef01722e2c18b806b042602d203bc003034a0132028c06900a2265403b801b002602fc1f885a103c6023a028c06901da01dc02882e1063604040a4838101390146009806901da0dbc00d811501de015c03b82a7062a0f3c06889cb13ca11bc268807b00a103460348013062a0f9c076801b058a03bc02b8077028e0dbc26784cb09a205cc22380d101ee0804083411586920f4c18a898907cd01de009850880d3045464081150e0e01dc0048195099613440098191082601a42bc82ff050501a61b78069005a27a44a6804f040a24ca08ac99500ef004c0818ca300ee01f412840bd849e02f2067c0cf01160882081c0bf07e204ca00bc017013903c60d28bd4805b243448a81150cc61a4c488810306de24240c185a5138a0274078815b0a22045c15f802d122e1a6c2ee81a70a4d045e488810306de24240c189150b4a271408a86630d261444627861111aa1f5434540f188ca22b448889150306056c04e84f901e104560c189110cfe2452081c9151226060c488809d08b22d4c08a869a805b24440c1867f0cbe177c0ca810303022e844458213005904560c1867f0cca1a0c2a887490e9a244c22c821f067e2d4c24b849909ee13c408b8c608207060c456846509f224440ad80f1829a2432075c45901d330cc4cd857b05510306078886c817b126c17382fd0ff902ee18180bc816f163c19040b384de322a052c26f18ed02261378322804b0afc137815f004a0a0404481c1002616bc0be8d2b05b502262a3802501da0a0415f82a702be1344265823502860b4c47d80eb045601a4044831502f60f3c2e98910804b0a0415f80b1035a02940a089c3002204a40ff802504960a1408840a5835a0a04076826f02be0294081822b0b6a046c16940a5813e077a035c2c7026a0c5a01ec2bf02be00f417a80b3028e0d22028c1f10391012664980c0806b02ec10c806b0069010e6878c708057080c0d640218896004c05881e3035a05b428185010026112c0d6802101da0804170811100560c6c29e402b8a061404009844b035a008410082bf022203bc00f82e1030202c40e68279008609bc221824f09de0a9c67e80630b3200ac0808051014a08644f4840b0cc61a4c0248cb5123d02960528cb512b10296473852b0d221a64307862d13da05544c2806b82b200c2028c5a100d615d42b6813900a2239c22c80bb048d01ae10c89e90806198c30886930092045434588da8093053414388d6805709bc2218069054e31c420e810d021e06f4035804913d20294252813908b2069401540a593d20d0c11a812f0a6d01ae02880e9046a) (ReplayFast.packedGroup 6 0x2341538035013a01ac31385f3035200f402280210a8d0116001806907e204ac252403d8006008c5c28b9116ca005c11980c307822e22019ca81173a11fc04780de802f000c02680610079002601984591299000e1378003002e00ea001c0450006015402c804300460af406781ed002e0a0402580090042026a025c04b004501160018045039a0162022c0030046001c0f5801700b60a040118021008a013c005820105c201762ec80930051016e0018023000e07ac054805b00420afc04d405b8046005c140405994ca02c2001c01700060694359404b849e148c221805502fe29942f480b10c12001c0254003802e000c13882591499005e038801680ab09bc00a822c802f028402e801700b2010c197807700e6008c13881d300b60152039c017004601dc138805d0522015202cc01700ba028410783ff0166005e02e80170586010a025c073034a016200bc0a100ba09e400b804b09f60272025c0c50c260e9469e401780ba09bc221824f031a17ac33a85ef0c7209e41488a810162004c00b829d0b0a05c413383a1047e012c27d80af0d55017602e824f14ca027a058c161032e03c2050c0a1009e041405880b3804629ec138805580aa06940ce40b181420b0c02740a18142013c658816705ea065202ec02300ba02b413885be814301fc027407394822ae41f98a8880bb099402e4059986201cc57e4047841e011a002c24d000a065c386405596262c8c0cb8a5a808f013c02c80a1008e054c4478893111a015422c805901d22d4c15c84f30046112c44a4017802e29ea055c203064d029e0e987148103020401b40a1809e0114067409f81ba1bc204bc1e3038600a2040ca83007501ce3428bf080e30734021802b84de0734039802b02ce020403883d50662033c16182c103fa07fc01182e1054a068c193408180e6073401580810b91021e19880a680e70734067807300510206137801502d2066a03ac0cf0ae600a2039c015039a070c64c857280df0b0c011406d80560a2202ec26b03c9016e10086cc802b0734067820104060054037403b84f6071c0114015839a09bc1c18043019e080c100803b066201c402d89950012105c00a8073060d00ee0e680cf0402010c02e8383039a09bc0388995005600ec0b1827b071a0ca202ec05d00d901ce1dd812480db07341c1826f00e1017602e81cd0012265401b8cad062a010c198832f082e02ec01f405d839a016c4ca811d0776047c01b8043066201ca01dc3330075014620081d3032500ae015899501fe0144170402b932a03fc015803701a615fc15882e280a3033c04f80288077142401bc2530506008a015c5430b6209bc2b589950032348a011c023014200dc027802300a200ec460802b13ea0b042fe889e805700ac01188c8807700dc011888c805700dc011888d00560114028849d00761a1c10f88c0807722f43338d1d00b900de01b803a80bb008c3f1403b915a00ec45e815b1182017402888bd079e16a4137857109de020202ec3dd0077014445e8cdb0cd618b401b88ad0bf614da01bc20f0057008c02e88488047014402e88bd006e008c03a8cdb0cd618b401588ad056e14da015c05d004622f403a815b00a2230422c8b5300da02ac04b4023917a230401188ad006e0a32011c02b0046011410787d2806f22f41e783d1006e021c1ee40378046011c45e88ad010619ac316815d079e09bc1ee88ad118233f42b8897d00320a9c66f87d4805722f401b83cf07a200ac01d80878166150445d403b87ba00de0f6804f0046017401d8075008a00da01dc051117a16a40ad8cf68047230445e8023115a1fe42328023804602ac45e815700a203ac01d406d80a2017445e80eb00e9008e08788bd07be01b4172802280db017408788bd07be0fc4036815700a210243328683041e021c07a8884810f142402884f308b230f2036c50900da265404b8b0080c7144c159845909cd01760288063039a01b402388bd0076056c02e85a904de1394612809d0cc222041ef8ccf010e046c4d188ad114a16c44fa82c112aa150c1934063917a00ec0ad805d118207340af80cf00c622ec5ae88b9013a198c1bd80cd0a22194414588a50752227467f8d2301ae09040fe830a80bb270405883cf00ba076411c8b9a80bb02d426086870cce1a04349826f01620f3c2b884ef118222f42d48b530a5a139402e8036816b116446040b1917a29fc460406380c60f2a055c2a713e9029604f804e811f0fcc2fa829c80c7010c031802f0149018e2d8826f021619040478063138502961378cfd17e602242d8816303f2018c093408f84de16c4044810b063d02360e68042805707b4027400b801600aa003c00b000d022e005886e80f7002c12440798016044a037c00b022101ae005820a80d3002c2564065801620da02ac00b1121014600588be8067002c4a5402f805e06540058033031e077a027c00b035900ce0058033027a051406d856903be08bc0178369029607ac0674033801608bc0a281df06d20c6c027402f8aca157c0a78033005e0b540298051003209ec14c852080a300cc2b2855f029e04c4027c00b06ae077a019c00b0aca00cc05281df06d200bc687822f0abe053c029850f09de013c032863f01521b8c16b84170322071c1d988c113ea054445682bb1309013e2b2802f1a1e08bc2af814f05aa)) (q (ReplayFast.packedGroup 5 0xccc0f3801c801b0084007800c800f006400880070666032400e400984de0004002c5510032000c004807f003e006c0dd4003803201bc00c80050005003e031800e8007040c00c8ca30e0e000c07180808007000c03640218006022a00fc003046d007600187cc8037000c15540198006010a00bc0030121005600180848027000c0334011800621f2007c00310a90036001887e8017000c02f400790ea000e00180470016059c6588ad3000e0652005c1090001000e08480028013093c284400783da0bd2002c44b0045000e001804f000200240028023076a0394658803b006e0e2400b800b1a1206c40038079016e014c0b2400b800a008c016800b191a174418281b680170bbc01640098012008c00080e5015a00b401a806b13d202740648065025e20e2004c24f000600042218b79015a00ec05c838916f5001e000804f003a0042002c2b500590006002824f0016000400985090032001a000c003000a093c004800106620cbc005801f03e2026428480410d42022401f831b01f60a8c0b24009800a0004005813f001a00a40078008801b093c094812101fa0a2400f81f10a12343c017813700e9000600a80050016093c00680130a12343c00c815f01da015c01481bf001e2aec63880010ae601f4067400d808601f4006401581da002c002824f00720034014800f014a04b2006c04f058a08040c280e680170054002824f00160b04003801b001a203c0094015800a002c153801509de00d4016806b0c5629ec33382fd010600c441c8a15106100560028015049e002c0f8838900a229ec05e82230a8615c41a886e2802b005401c801b800a093c00580ed0582001c1c48013048a34e400d8c4a802b001400582a7002a093c016804f008627a40dc833d14f5006e017855f01f20fa200ac003009e07b40194013800629ec05381790026067c13a8b04800f000c53d82f102d6096c003400b800a093c00a800b003e07c419880ef0a12157c16080ab07b5002e127800b058a0a4414c81f100a6142200ac005049e005400f801b03e1007e08282010406021a00dc2c1065e08241a28099012a01245f983b1021900560018005049e0b14148804f03f60804016801501de009c0f882f10d5e142400f8551162212940108b9100362d92010c2e705fa01ea002c02305860012004c03909d5001e524819f16090016021804f000e025c0118021004a001c077802d011a0a9c69581290b760f3c091809d00120012010c0070086013c04b80070086013c0f581b9014629ea003c0ed01de013c011804301e607b40c080070402080c17982e1007a0094010805c807b000c0118027005a) (q (ReplayFast.packedGroup 1 0xac13780010032001c00980210006001400a8333003a002c15c84590c02005a003c26f000200640048021000601fc00d80ad000e2d743318693001a) (ReplayFast.packedGroup 0 0x32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18791 : (runProg 6 (evenMask 217) (s18791,get4 s18791 0) p18791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h74 h76 h82 h84 h88 h94 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18791 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5135,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1161 88),(R Z6338 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2470,(R Z7641 u94 94),Z2470,Z2470⟩,Z3540⟩,⟨⟨(R Z295 u102 102),(R (R Z5422 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z6776 u68 68) u116 116),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,(R Z2779 u38 38),Z3828⟩,⟨⟨(R u79 Z648 79),(R (R Z5689 u106 106) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,Z7033,Z1514,Z1514⟩,Z2998,Z4302⟩,⟨⟨Z917,(R Z5984 u68 68),Z917,Z917⟩,⟨Z2108,(R Z7236 u82 82),Z2108,Z2108⟩,(R u127 Z3249 127),(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z6594 u99 99),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u113 Z2532 113),(R Z7729 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3613⟩,⟨⟨Z349,Z5520,Z349,Z349⟩,⟨Z1390,(R (R Z6826 u68 68) u116 116),Z1390,Z1390⟩,(R u63 Z2826 63),Z3874⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5737 u106 106),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7064 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z3068 u107 107) u124 124),Z4424⟩,⟨⟨(R u20 Z984 20),(R Z6028 u68 68),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2156,(R Z7279 u82 82),Z2156,Z2156⟩,(R u63 Z3268 63),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5313,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1274,(R (R Z6721 u68 68) u98 98),Z1274,Z1274⟩,(R u49 Z2550 49),Z3649⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1426 76),(R Z6873 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2882 u24 24) u40 40),Z4006⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7136 u74 74) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3153 127),Z4502⟩,⟨⟨Z1063,(R Z6156 u74 74),Z1063,Z1063⟩,⟨Z2339,Z7328,Z2339,Z2339⟩,Z3325,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5371 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,(R (R Z6749 u68 68) u82 82),Z1297,Z1297⟩,(R u49 Z2719 49),Z3759⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),Z6919,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2946 113),(R Z4164 u106 106)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z7187 u82 82),Z1923,Z1923⟩,Z3211,(R (R (R Z4600 u38 38) u102 102) u107 107)⟩,⟨⟨Z1096,(R (R Z6200 u82 82) u99 99),Z1096,Z1096⟩,⟨Z2364,(R Z7392 u116 116),Z2364,Z2364⟩,Z3456,(R (R Z5106 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5141 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R Z6438 u116 116),Z1168,Z1168⟩,⟨(R Z2478 u40 40),(R Z7682 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3557⟩,⟨⟨Z300,(R (R Z5445 u38 38) u102 102),Z300,Z300⟩,⟨Z1362,(R (R Z6783 u68 68) u98 98),Z1362,Z1362⟩,(R Z2800 u102 102),Z3832⟩,⟨⟨(R u79 Z659 79),(R (R Z5717 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,(R (R Z7041 u74 74) u82 82),Z1518,Z1518⟩,(R (R Z3014 u106 106) u124 124),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z962,(R (R Z5990 u68 68) u98 98),Z962,Z962⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z7240 u82 82) u94 94),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,(R u127 Z3254 127),Z4708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5174 u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z6664 u116 116),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u113 Z2536 113),(R (R Z7756 u98 98) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3617⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5529,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R (R Z6831 u68 68) u94 94),Z1395,Z1395⟩,(R u127 Z2841 127),Z3881⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5747 u112 112),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1629,(R (R Z7096 u74 74) u94 94),Z1629,Z1629⟩,Z3093,Z4450⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z6090 u116 116),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z2212 u44 44),(R Z7289 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3272 63),Z4798⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5333 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1285,(R (R (R Z6731 u68 68) u74 74) u82 82),Z1285,Z1285⟩,Z2594,Z3686⟩,⟨⟨Z478,(R Z5571 u106 106),Z478,Z478⟩,⟨Z1452,(R (R Z6882 u68 68) u116 116),Z1452,Z1452⟩,(R u88 Z2889 88),Z4126⟩,⟨⟨(R u79 Z749 79),(R (R Z5810 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R (R Z7167 u74 74) u116 116),Z1783,Z1783⟩,(R u127 Z3164 127),(R (R Z4517 u38 38) u102 102)⟩,⟨⟨Z1074,(R Z6168 u74 74),Z1074,Z1074⟩,⟨Z2344,(R Z7340 u116 116),Z2344,Z2344⟩,Z3366,Z5074⟩⟩,⟨⟨⟨Z247,(R (R (R Z5384 u38 38) u102 102) u107 107),Z247,Z247⟩,⟨Z1301,(R (R (R Z6754 u68 68) u82 82) u98 98),Z1301,Z1301⟩,(R u113 Z2733 113),Z3763⟩,⟨⟨(R u79 Z550 79),(R Z5652 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,Z6934,Z1502,Z1502⟩,(R u113 Z2955 113),Z4178⟩,⟨⟨(R u79 Z792 79),(R Z5872 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2007 104),(R (R Z7199 u82 82) u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3220,(R (R Z4610 u38 38) u102 102)⟩,⟨⟨(R u88 Z1118 88),(R Z6218 u82 82),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z7432,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3488,Z5112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5146 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1211 88),(R Z6512 u94 94),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u49 Z2524 49),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u15 Z320 15),(R (R Z5478 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,(R (R Z6807 u68 68) u94 94),Z1369,Z1369⟩,(R Z2804 u102 102),Z3858⟩,⟨⟨Z688,(R (R (R Z5721 u38 38) u102 102) u112 112),Z688,Z688⟩,⟨Z1526,(R (R Z7049 u74 74) u82 82),Z1526,Z1526⟩,(R u63 Z3024 63),Z4378⟩,⟨⟨(R Z967 u84 84),(R Z5998 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2142,(R (R Z7246 u82 82) u94 94),Z2142,Z2142⟩,(R u127 Z3259 127),(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5179 u107 107) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1247,(R Z6704 u116 116),Z1247,Z1247⟩,⟨(R u49 Z2542 49),(R (R Z7766 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3632⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5538 u112 112),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1401,(R (R Z6838 u68 68) u94 94),Z1401,Z1401⟩,(R u127 Z2850 127),Z3886⟩,⟨⟨(R u15 Z728 15),(R Z5752 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),(R (R Z7115 u74 74) u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z3097 u44 44),(R Z4462 u124 124)⟩,⟨⟨Z1038,(R Z6112 u74 74),Z1038,Z1038⟩,⟨Z2318,(R Z7296 u94 94),Z2318,Z2318⟩,(R u127 Z3294 127),Z4825⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5343 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,(R (R (R Z6737 u68 68) u74 74) u94 94),Z1289,Z1289⟩,(R (R Z2645 u99 99) u116 116),Z3719⟩,⟨⟨(R Z483 u12 12),Z5585,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1465,(R Z6901 u82 82),Z1465,Z1465⟩,(R u104 (R u88 Z2905 88) 104),Z4138⟩,⟨⟨Z758,(R (R Z5815 u38 38) u102 102),Z758,Z758⟩,⟨Z1885,(R Z7175 u82 82),Z1885,Z1885⟩,Z3177,Z4522⟩,⟨⟨Z1082,(R Z6182 u82 82),Z1082,Z1082⟩,⟨Z2349,(R Z7352 u94 94),Z2349,Z2349⟩,Z3392,Z5087⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5388 u38 38) u102 102) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1305,(R (R (R Z6761 u68 68) u82 82) u116 116),Z1305,Z1305⟩,(R u113 Z2744 113),Z3773⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z5660,(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1506,(R Z6971 u94 94),Z1506,Z1506⟩,Z2968,Z4258⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5958 u68 68) u74 74),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z7217 u82 82) u98 98),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R Z3228 u94 94),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨Z1145,(R Z6226 u82 82),Z1145,Z1145⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z7450 u98 98) u116 116),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3496,(R Z5120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1222 88),(R (R Z6558 u98 98) u116 116),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u113 Z2528 113),(R Z7719 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3589⟩,⟨⟨(R u79 Z340 79),(R Z5493 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R (R Z6818 u68 68) u94 94),Z1376,Z1376⟩,(R u63 Z2811 63),Z3864⟩,⟨⟨Z694,(R (R Z5732 u106 106) u107 107),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7057 u74 74) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3036 63),(R Z4406 u112 112)⟩,⟨⟨(R u20 Z974 20),(R (R Z6018 u68 68) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2146,(R (R (R Z7254 u82 82) u98 98) u116 116),Z2146,Z2146⟩,Z3264,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98),(R (R Z5188 u112 112) u124 124),(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98),(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98)⟩,⟨Z1260,(R (R Z6714 u68 68) u82 82),Z1260,Z1260⟩,⟨(R u49 Z2546 49),Z7839,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3639⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5553 u38 38) u102 102) u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1409 20),(R (R Z6846 u68 68) u98 98),(R u20 Z1409 20),(R u20 Z1409 20)⟩,Z2860,Z3980⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7127 u74 74) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3137 63),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z1051,(R (R Z6132 u74 74) u98 98),Z1051,Z1051⟩,⟨Z2328,(R Z7304 u116 116),Z2328,Z2328⟩,Z3318,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5364 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,(R (R Z6744 u68 68) u74 74),Z1293,Z1293⟩,(R u20 Z2665 20),Z3739⟩,⟨⟨(R u15 Z524 15),(R Z5604 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,(R Z6913 u82 82),Z1492,Z1492⟩,(R u49 Z2927 49),(R (R Z4153 u38 38) u102 102)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5848 u106 106) u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R Z7180 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3200,Z4550⟩,⟨⟨Z1086,(R (R Z6192 u82 82) u94 94),Z1086,Z1086⟩,⟨Z2355,Z7371,Z2355,Z2355⟩,Z3417,Z5094⟩⟩,⟨⟨⟨Z284,(R Z5402 u106 106),Z284,Z284⟩,⟨Z1318,(R Z6767 u68 68),Z1318,Z1318⟩,Z2768,Z3817⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R (R Z6989 u94 94) u116 116),Z1510,Z1510⟩,Z2981,(R (R Z4278 u38 38) u102 102)⟩,⟨⟨(R u20 Z875 20),(R Z5966 u68 68),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2083,(R (R Z7228 u82 82) u98 98),Z2083,Z2083⟩,(R u63 Z3238 63),(R Z4636 u112 112)⟩,⟨⟨(R Z1154 u24 24),Z6243,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7585 u94 94) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3522,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5136 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1162 88),(R Z6340 u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7642 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3542⟩,⟨⟨(R Z296 u102 102),(R Z5424 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z6777 u68 68),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,Z2788,Z3829⟩,⟨⟨(R u79 Z656 79),(R (R Z5703 u112 112) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R Z7035 u116 116),Z1515,Z1515⟩,Z3009,(R Z4306 u124 124)⟩,⟨⟨(R u20 Z922 20),(R (R Z5985 u68 68) u94 94),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2128,(R Z7237 u82 82),Z2128,Z2128⟩,(R u127 Z3250 127),(R Z4674 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5164 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z6618 u116 116),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u113 Z2533 113),(R (R Z7730 u94 94) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3614⟩,⟨⟨Z353,Z5521,Z353,Z353⟩,⟨Z1392,(R Z6828 u68 68),Z1392,Z1392⟩,(R u127 Z2834 127),Z3875⟩,⟨⟨(R Z719 u74 74),(R (R Z5739 u107 107) u112 112),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1606,(R (R Z7065 u74 74) u116 116),Z1606,Z1606⟩,Z3073,Z4426⟩,⟨⟨(R u20 Z985 20),(R Z6036 u82 82),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2159 u44 44),(R (R Z7280 u82 82) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 Z3269 63),(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5318 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1277,(R Z6727 u68 68),Z1277,Z1277⟩,(R u49 Z2551 49),Z3651⟩,⟨⟨(R u65 Z450 65),(R (R Z5558 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1432 76),(R (R Z6878 u68 68) u116 116),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7159 u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3154 127),(R Z4506 u124 124)⟩,⟨⟨Z1070,(R (R Z6158 u74 74) u116 116),Z1070,Z1070⟩,⟨Z2341,(R Z7329 u116 116),Z2341,Z2341⟩,Z3326,(R (R Z4885 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5372,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R (R Z6751 u68 68) u82 82),Z1298,Z1298⟩,(R u113 Z2727 113),Z3760⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5624 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1497 u94 94),(R Z6921 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2947 113),Z4170⟩,⟨⟨(R u79 Z787 79),(R Z5865 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R Z7190 u82 82),Z1977,Z1977⟩,Z3214,(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R u88 Z1105 88),(R Z6202 u82 82),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2367,(R Z7395 u116 116),Z2367,Z2367⟩,Z3458,(R Z5108 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5143,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,(R Z6440 u116 116),Z1174,Z1174⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7686 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3559⟩,⟨⟨(R u15 Z308 15),(R (R Z5455 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,(R Z6789 u68 68),Z1363,Z1363⟩,Z2801,Z3847⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R (R (R Z7042 u74 74) u82 82) u94 94),Z1519,Z1519⟩,(R (R Z3015 u106 106) u124 124),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R Z964 u84 84),(R (R Z5992 u68 68) u98 98),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2134 u106 106),(R (R Z7242 u82 82) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3255 127),(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5175 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1236,Z6672,Z1236,Z1236⟩,⟨(R u113 Z2537 113),(R Z7758 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3618⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5531,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),(R (R Z6835 u68 68) u94 94),(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u127 Z2846 127),Z3882⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z5748 u112 112) u124 124),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z7104 u74 74) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z3094 u44 44),Z4452⟩,⟨⟨Z1023,(R Z6092 u116 116),Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R (R Z7290 u82 82) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3273 63),(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5336 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R (R Z6732 u68 68) u74 74),Z1286,Z1286⟩,(R u49 Z2597 49),Z3697⟩,⟨⟨(R Z480 u12 12),(R Z5577 u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1455,(R (R Z6884 u74 74) u82 82),Z1455,Z1455⟩,(R u104 (R u88 Z2895 88) 104),Z4128⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R Z7169 u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3165 127),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨Z1075,(R Z6170 u82 82),Z1075,Z1075⟩,⟨Z2345,(R Z7349 u94 94),Z2345,Z2345⟩,Z3375,Z5077⟩⟩,⟨⟨⟨Z249,(R (R Z5385 u38 38) u102 102),Z249,Z249⟩,⟨Z1302,(R (R Z6756 u68 68) u82 82),Z1302,Z1302⟩,(R u113 Z2738 113),Z3764⟩,⟨⟨(R u79 Z555 79),(R (R Z5654 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R Z6935 u94 94),Z1503,Z1503⟩,(R u113 Z2956 113),Z4180⟩,⟨⟨Z811,(R Z5882 u74 74),Z811,Z811⟩,⟨(R u104 Z2013 104),(R Z7200 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R Z3225 u94 94),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z6220 u82 82),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7440 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3491,Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1212 88),(R (R Z6522 u94 94) u116 116),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u113 Z2525 113),(R (R Z7696 u94 94) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3577⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z6812 u68 68),Z1370,Z1370⟩,(R Z2805 u102 102),Z3860⟩,⟨⟨Z689,(R (R Z5722 u38 38) u102 102),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7050 u74 74) u82 82) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3025 63),(R (R Z4386 u38 38) u102 102)⟩,⟨⟨Z969,(R Z6008 u68 68),Z969,Z969⟩,⟨Z2143,(R (R Z7247 u82 82) u94 94),Z2143,Z2143⟩,(R u127 Z3260 127),Z4754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5183 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1251,(R Z6706 u116 116),Z1251,Z1251⟩,⟨(R u49 Z2543 49),(R (R Z7767 u98 98) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3633⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5539,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1403 20),(R (R Z6842 u68 68) u98 98),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u127 Z2852 127),(R (R Z3938 u38 38) u102 102)⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1655 u94 94),(R Z7117 u74 74),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z3124,Z4466⟩,⟨⟨Z1045,(R Z6120 u74 74),Z1045,Z1045⟩,⟨Z2319,(R Z7297 u98 98),Z2319,Z2319⟩,(R u127 Z3299 127),(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨Z218,(R Z5350 u124 124),Z218,Z218⟩,⟨Z1290,(R (R (R Z6738 u68 68) u74 74) u98 98),Z1290,Z1290⟩,(R u20 Z2654 20),Z3722⟩,⟨⟨Z484,(R (R Z5589 u38 38) u102 102),Z484,Z484⟩,⟨Z1470,(R Z6902 u82 82),Z1470,Z1470⟩,Z2912,Z4140⟩,⟨⟨(R u15 Z760 15),(R (R Z5819 u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z7176 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3195,(R Z4538 u112 112)⟩,⟨⟨Z1083,(R Z6184 u82 82),Z1083,Z1083⟩,⟨Z2351,(R Z7356 u98 98),Z2351,Z2351⟩,Z3395,Z5088⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5389 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1306,(R (R Z6762 u68 68) u82 82),Z1306,Z1306⟩,(R u113 Z2745 113),Z3810⟩,⟨⟨Z618,(R Z5661 u124 124),Z618,Z618⟩,⟨Z1507,(R Z6979 u116 116),Z1507,Z1507⟩,Z2977,Z4262⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5960 u68 68) u74 74),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2066 104),(R (R Z7224 u82 82) u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R Z3229 u94 94),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨(R Z1150 u24 24),(R Z6228 u82 82),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2401,(R Z7567 u94 94),Z2401,Z2401⟩,Z3510,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5160 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1223 88),(R (R Z6560 u98 98) u116 116),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u113 Z2529 113),(R (R Z7720 u94 94) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3591⟩,⟨⟨(R u79 Z341 79),Z5510,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R (R Z6819 u68 68) u98 98),Z1382,Z1382⟩,(R u63 Z2814 63),Z3866⟩,⟨⟨Z695,(R (R Z5734 u106 106) u112 112),Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7058 u74 74) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3037 63),Z4410⟩,⟨⟨(R u20 Z978 20),(R Z6022 u68 68),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2153,(R (R Z7255 u82 82) u98 98),Z2153,Z2153⟩,(R u63 Z3265 63),(R Z4764 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5189 u112 112),Z88,Z88⟩,⟨Z1262,(R Z6715 u68 68),Z1262,Z1262⟩,⟨(R u49 Z2547 49),(R Z7841 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3641⟩,⟨⟨(R u1 Z426 1),(R (R Z5554 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1412 20),(R (R Z6847 u68 68) u98 98),(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2870,Z3994⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7131 u74 74) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3140 63),Z4484⟩,⟨⟨Z1052,(R (R Z6136 u74 74) u99 99),Z1052,Z1052⟩,⟨Z2329,Z7305,Z2329,Z2329⟩,Z3320,(R (R (R Z4869 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5366 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,(R (R (R Z6745 u68 68) u74 74) u116 116),Z1294,Z1294⟩,(R u49 Z2706 49),Z3741⟩,⟨⟨(R u15 Z525 15),(R Z5606 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1493,(R (R Z6914 u82 82) u116 116),Z1493,Z1493⟩,(R u49 Z2932 49),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u15 Z767 15),(R (R Z5849 u106 106) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R Z7184 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3201,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z1093,(R (R Z6194 u82 82) u98 98),Z1093,Z1093⟩,⟨Z2358,Z7375,Z2358,Z2358⟩,Z3418,(R Z5095 u106 106)⟩⟩,⟨⟨⟨Z287,(R (R Z5413 u112 112) u124 124),Z287,Z287⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z6768 u68 68) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,(R Z2776 u38 38),Z3823⟩,⟨⟨(R u79 Z645 79),(R (R Z5677 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1511,(R Z6990 u94 94),Z1511,Z1511⟩,Z2984,(R (R Z4280 u38 38) u102 102)⟩,⟨⟨(R u20 Z878 20),(R Z5968 u68 68),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2084,(R Z7232 u82 82),Z2084,Z2084⟩,(R u63 Z3241 63),Z4638⟩,⟨⟨(R u88 Z1156 88),(R Z6282 u116 116),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7587 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3524,(R (R Z5129 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5137,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1165 88),Z6344,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7649 u98 98) u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3543⟩,⟨⟨(R Z297 u102 102),Z5430,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1341,(R Z6778 u68 68),Z1341,Z1341⟩,Z2794,Z3830⟩,⟨⟨(R u79 Z657 79),Z5706,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R (R Z7037 u74 74) u82 82),Z1516,Z1516⟩,(R (R Z3012 u106 106) u124 124),Z4310⟩,⟨⟨Z960,(R (R Z5986 u68 68) u94 94),Z960,Z960⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R (R Z7238 u82 82) u94 94) u98 98),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,(R u127 Z3251 127),(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5166 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z6620 u116 116),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u113 Z2534 113),(R (R Z7731 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3615⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5523 u38 38) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,(R (R (R Z6829 u68 68) u94 94) u98 98),Z1393,Z1393⟩,(R u127 Z2837 127),Z3879⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5741 u107 107) u124 124),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1622,(R Z7066 u74 74),Z1622,Z1622⟩,Z3082,(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R u20 Z986 20),Z6056,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2204,(R Z7282 u82 82),Z2204,Z2204⟩,(R u63 Z3270 63),(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z5329,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1282,(R (R Z6728 u68 68) u116 116),Z1282,Z1282⟩,(R u113 Z2572 113),Z3661⟩,⟨⟨(R u65 Z452 65),(R (R Z5568 u106 106) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z6880 u68 68),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),(R (R Z7160 u74 74) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 Z3162 127),Z4510⟩,⟨⟨Z1071,(R (R Z6160 u74 74) u116 116),Z1071,Z1071⟩,⟨Z2342,Z7330,Z2342,Z2342⟩,Z3352,(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5382 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R (R Z6752 u68 68) u82 82),Z1299,Z1299⟩,(R u113 Z2731 113),Z3761⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5634 u106 106) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,Z6924,Z1499,Z1499⟩,(R u113 Z2952 113),(R Z4174 u112 112)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5869 u112 112) u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2001 u40 40),(R (R Z7191 u82 82) u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3215,(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨(R u88 Z1106 88),(R Z6204 u82 82),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2384,(R Z7396 u116 116),Z2384,Z2384⟩,Z3464,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5144 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,Z6448,Z1181,Z1181⟩,⟨(R u49 Z2510 49),(R (R Z7691 u94 94) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3560⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z6790 u68 68) u116 116),Z1364,Z1364⟩,(R Z2802 u102 102),Z3848⟩,⟨⟨Z669,(R (R (R Z5719 u38 38) u102 102) u107 107),Z669,Z669⟩,⟨Z1520,(R (R (R Z7043 u74 74) u82 82) u98 98),Z1520,Z1520⟩,(R (R Z3017 u106 106) u124 124),Z4370⟩,⟨⟨(R Z965 u84 84),(R (R Z5994 u68 68) u99 99),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2135 u107 107),(R (R Z7244 u82 82) u94 94),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3256 127),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5176 u106 106) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1239,(R Z6692 u116 116),Z1239,Z1239⟩,⟨(R u113 Z2538 113),(R (R Z7763 u98 98) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3619⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5533 u38 38) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1398,(R (R (R Z6836 u68 68) u94 94) u116 116),Z1398,Z1398⟩,(R u127 Z2847 127),Z3884⟩,⟨⟨(R u15 Z726 15),(R Z5749 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R Z7106 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z3095 u44 44),(R Z4454 u112 112)⟩,⟨⟨Z1025,(R (R Z6102 u74 74) u82 82),Z1025,Z1025⟩,⟨Z2300,(R (R Z7291 u82 82) u116 116),Z2300,Z2300⟩,(R u63 Z3274 63),(R (R Z4817 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5337,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R (R Z6735 u68 68) u74 74),Z1287,Z1287⟩,(R u113 Z2633 113),Z3710⟩,⟨⟨(R Z481 u12 12),(R Z5581 u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1456,(R Z6885 u74 74),Z1456,Z1456⟩,(R u88 Z2900 88),Z4132⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R Z7171 u74 74) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3166 127),(R (R Z4519 u38 38) u102 102)⟩,⟨⟨Z1076,(R Z6172 u82 82),Z1076,Z1076⟩,⟨Z2347,(R (R Z7350 u94 94) u116 116),Z2347,Z2347⟩,Z3378,(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨Z261,(R (R (R Z5386 u38 38) u102 102) u112 112),Z261,Z261⟩,⟨Z1303,(R (R Z6758 u68 68) u82 82),Z1303,Z1303⟩,(R u113 Z2739 113),Z3765⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5656 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1504,Z6942,Z1504,Z1504⟩,(R u113 Z2958 113),(R Z4182 u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5886 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2029 u99 99),(R Z7215 u82 82),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R Z3226 u94 94),(R (R (R Z4614 u38 38) u102 102) u124 124)⟩,⟨⟨Z1129,(R (R Z6222 u82 82) u116 116),Z1129,Z1129⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7441 u94 94) u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3493,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5157 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1216 88),(R (R Z6524 u94 94) u116 116),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u113 Z2526 113),(R (R (R Z7702 u94 94) u99 99) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3578⟩,⟨⟨(R u79 Z331 79),(R (R Z5480 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z6814 u68 68),Z1371,Z1371⟩,Z2806,Z3861⟩,⟨⟨Z690,(R (R (R Z5723 u38 38) u102 102) u124 124),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7052 u74 74) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3030 63),(R (R Z4388 u38 38) u102 102)⟩,⟨⟨(R u20 Z972 20),(R Z6014 u68 68),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2144,(R (R Z7251 u82 82) u98 98),Z2144,Z2144⟩,(R u127 Z3261 127),Z4757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R Z6708 u116 116),Z1254,Z1254⟩,⟨(R u49 Z2544 49),(R Z7783 u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3635⟩,⟨⟨Z406,Z5541,Z406,Z406⟩,⟨(R u20 Z1405 20),(R (R Z6844 u68 68) u98 98),(R u20 Z1405 20),(R u20 Z1405 20)⟩,Z2855,(R (R Z3939 u38 38) u102 102)⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,(R (R Z7124 u74 74) u94 94),Z1659,Z1659⟩,(R u63 Z3127 63),Z4470⟩,⟨⟨Z1046,(R (R Z6126 u74 74) u94 94),Z1046,Z1046⟩,⟨Z2321,Z7299,Z2321,Z2321⟩,(R (R Z3316 u112 112) u124 124),(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5351,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1291,(R (R Z6740 u68 68) u74 74),Z1291,Z1291⟩,(R u20 Z2656 20),Z3733⟩,⟨⟨(R Z485 u12 12),(R (R Z5599 u38 38) u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1471,(R Z6905 u82 82),Z1471,Z1471⟩,(R u49 Z2920 49),Z4142⟩,⟨⟨(R u15 Z761 15),(R (R Z5824 u107 107) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R (R Z7177 u82 82) u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3196,Z4542⟩,⟨⟨Z1084,(R Z6188 u82 82),Z1084,Z1084⟩,⟨Z2352,(R (R Z7359 u98 98) u116 116),Z2352,Z2352⟩,Z3397,Z5091⟩⟩,⟨⟨⟨Z275,(R (R Z5399 u106 106) u112 112),Z275,Z275⟩,⟨Z1307,(R (R Z6763 u68 68) u82 82),Z1307,Z1307⟩,Z2750,Z3813⟩,⟨⟨(R u15 Z621 15),Z5662,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z6980,Z1508,Z1508⟩,Z2978,Z4266⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5962 u68 68) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z7226 u82 82),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 Z3233 63),(R Z4628 u107 107)⟩,⟨⟨(R Z1151 u24 24),(R Z6230 u82 82),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7577,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3517,(R Z5123 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1224 88),(R Z6568 u98 98),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u113 Z2530 113),(R Z7722 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3602⟩,⟨⟨(R u79 Z344 79),(R (R Z5512 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z6823 u68 68),Z1388,Z1388⟩,(R u63 Z2815 63),Z3868⟩,⟨⟨Z706,(R Z5735 u106 106),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7060 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3057 127),Z4418⟩,⟨⟨(R u20 Z979 20),(R Z6024 u68 68),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2154,(R (R Z7256 u82 82) u98 98),Z2154,Z2154⟩,(R u63 Z3266 63),Z4785⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5191,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1265,(R Z6719 u68 68),Z1265,Z1265⟩,⟨(R u49 Z2548 49),(R Z7850 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3642⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5555 u38 38) u102 102) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,(R Z6859 u68 68),Z1421,Z1421⟩,(R Z2880 u40 40),Z3998⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7133 u74 74) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3151 127),(R Z4492 u107 107)⟩,⟨⟨Z1057,(R Z6140 u74 74),Z1057,Z1057⟩,⟨Z2330,(R Z7321 u94 94),Z2330,Z2330⟩,Z3321,(R (R (R Z4872 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5367 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,(R (R Z6747 u68 68) u74 74),Z1295,Z1295⟩,(R u49 Z2707 49),Z3756⟩,⟨⟨(R u15 Z529 15),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1494 u94 94),(R Z6915 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2940 113),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u15 Z768 15),(R Z5851 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R (R Z7185 u82 82) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3208,(R (R (R Z4596 u38 38) u102 102) u106 106)⟩,⟨⟨Z1094,(R (R Z6196 u82 82) u98 98),Z1094,Z1094⟩,⟨Z2360,(R Z7385 u116 116),Z2360,Z2360⟩,Z3420,Z5103⟩⟩,⟨⟨⟨Z290,(R Z5414 u112 112),Z290,Z290⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z6769 u68 68) u98 98),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R Z2777 u38 38),Z3826⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,(R (R Z6998 u98 98) u116 116),Z1512,Z1512⟩,Z2986,Z4282⟩,⟨⟨(R u20 Z879 20),(R Z5970 u68 68),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2095,(R Z7234 u82 82),Z2095,Z2095⟩,(R u63 Z3247 63),Z4648⟩,⟨⟨(R u88 Z1158 88),Z6292,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7631 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3536,(R Z5131 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5139 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R Z6408 u94 94),Z1167,Z1167⟩,⟨(R Z2477 u44 44),(R Z7675 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3553⟩,⟨⟨(R Z299 u102 102),(R Z5441 u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1357,(R (R Z6782 u68 68) u94 94),Z1357,Z1357⟩,Z2797,Z3831⟩,⟨⟨(R u79 Z658 79),(R Z5707 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,(R (R Z7040 u74 74) u82 82),Z1517,Z1517⟩,(R Z3013 u124 124),Z4320⟩,⟨⟨Z961,(R (R Z5988 u68 68) u94 94),Z961,Z961⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z7239 u82 82) u94 94) u99 99),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u127 Z3253 127),(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5173 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6662 u116 116),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2535 113),(R Z7755 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3616⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5528 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,(R (R (R Z6830 u68 68) u94 94) u99 99),Z1394,Z1394⟩,(R u127 Z2840 127),Z3880⟩,⟨⟨(R Z721 u94 94),(R Z5743 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1628 u24 24),(R Z7067 u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z3092 u44 44),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u20 Z990 20),Z6080,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2210 u44 44),(R (R Z7287 u82 82) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3271 63),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5331 u38 38) u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1283,(R Z6729 u68 68),Z1283,Z1283⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3668⟩,⟨⟨(R Z455 u74 74),(R Z5569 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1447,(R (R Z6881 u68 68) u116 116),Z1447,Z1447⟩,(R (R Z2885 u24 24) u40 40),(R Z4042 u124 124)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R Z7162 u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z3163 127),Z4512⟩,⟨⟨Z1072,(R Z6164 u74 74),Z1072,Z1072⟩,⟨Z2343,Z7331,Z2343,Z2343⟩,Z3359,(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5383 u38 38) u102 102) u106 106),Z244,Z244⟩,⟨Z1300,(R (R (R Z6753 u68 68) u82 82) u94 94),Z1300,Z1300⟩,(R u113 Z2732 113),Z3762⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5639 u107 107) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1501,(R Z6929 u116 116),Z1501,Z1501⟩,(R u113 Z2953 113),(R Z4176 u112 112)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5870 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2006 104),(R Z7198 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3217,(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨Z1112,(R Z6212 u82 82),Z1112,Z1112⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z7423 u94 94),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3465,(R Z5111 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5145,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1210 88),(R Z6452 u94 94),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u49 Z2511 49),(R (R Z7693 u94 94) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3572⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1366,(R Z6791 u68 68),Z1366,Z1366⟩,(R Z2803 u102 102),Z3854⟩,⟨⟨Z671,(R (R Z5720 u38 38) u102 102),Z671,Z671⟩,⟨Z1525,(R (R Z7047 u74 74) u82 82),Z1525,Z1525⟩,Z3018,Z4374⟩,⟨⟨(R Z966 u84 84),(R (R Z5996 u68 68) u99 99),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2141,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2141,Z2141⟩,(R u127 Z3257 127),Z4726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5177 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,(R Z6702 u116 116),Z1242,Z1242⟩,⟨(R u113 Z2540 113),(R Z7765 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3620⟩,⟨⟨(R u104 Z394 104),(R Z5535 u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u20 Z1399 20),(R (R Z6837 u68 68) u94 94),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u127 Z2849 127),Z3885⟩,⟨⟨(R u15 Z727 15),Z5751,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),(R (R Z7107 u74 74) u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z3096 u44 44),Z4458⟩,⟨⟨Z1037,(R (R Z6104 u74 74) u82 82),Z1037,Z1037⟩,⟨Z2303,Z7294,Z2303,Z2303⟩,(R u127 Z3292 127),(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5339,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1288,(R (R Z6736 u68 68) u74 74),Z1288,Z1288⟩,(R u113 Z2635 113),Z3718⟩,⟨⟨(R Z482 u12 12),(R Z5583 u112 112),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1464,(R (R Z6898 u74 74) u116 116),Z1464,Z1464⟩,(R u104 (R u88 Z2901 88) 104),Z4134⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z7173 u82 82),Z1871,Z1871⟩,Z3175,(R (R Z4520 u38 38) u102 102)⟩,⟨⟨Z1081,(R Z6174 u82 82),Z1081,Z1081⟩,⟨Z2348,(R Z7351 u94 94),Z2348,Z2348⟩,Z3380,(R Z5084 u112 112)⟩⟩,⟨⟨⟨Z268,(R (R Z5387 u38 38) u102 102),Z268,Z268⟩,⟨Z1304,(R (R Z6760 u68 68) u82 82),Z1304,Z1304⟩,(R u113 Z2743 113),Z3767⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z5659 u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1505,Z6944,Z1505,Z1505⟩,Z2965,Z4186⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5956 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z7216 u82 82) u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R Z3227 u94 94),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨Z1141,(R (R Z6224 u82 82) u116 116),Z1141,Z1141⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7442 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3495,(R (R Z5118 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1217 88),(R Z6532 u94 94),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u113 Z2527 113),(R (R Z7709 u94 94) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3579⟩,⟨⟨(R u79 Z334 79),(R Z5484 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R (R Z6815 u68 68) u116 116),Z1375,Z1375⟩,(R u63 Z2808 63),Z3863⟩,⟨⟨Z691,(R (R Z5724 u38 38) u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7055 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3031 63),(R Z4400 u107 107)⟩,⟨⟨(R u20 Z973 20),(R Z6016 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2145,(R (R Z7253 u82 82) u98 98),Z2145,Z2145⟩,(R u127 Z3263 127),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5187 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1259,(R (R Z6713 u68 68) u74 74),Z1259,Z1259⟩,⟨(R u49 Z2545 49),(R Z7837 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3637⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R (R (R Z6845 u68 68) u98 98) u116 116),Z1407,Z1407⟩,Z2859,Z3978⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7125 u74 74) u94 94) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3128 63),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z1048,(R (R Z6128 u74 74) u94 94),Z1048,Z1048⟩,⟨Z2326,Z7303,Z2326,Z2326⟩,Z3317,(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5354 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,(R (R Z6742 u68 68) u74 74),Z1292,Z1292⟩,(R u20 Z2662 20),Z3735⟩,⟨⟨Z512,(R Z5602 u107 107),Z512,Z512⟩,⟨Z1490,(R (R Z6906 u82 82) u94 94),Z1490,Z1490⟩,(R u49 Z2921 49),Z4146⟩,⟨⟨(R u15 Z762 15),(R (R Z5847 u106 106) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R (R Z7178 u82 82) u98 98),Z1911,Z1911⟩,Z3197,(R Z4546 u124 124)⟩,⟨⟨Z1085,(R (R Z6190 u82 82) u94 94),Z1085,Z1085⟩,⟨Z2354,(R Z7361 u98 98),Z2354,Z2354⟩,Z3399,(R (R Z5093 u38 38) u102 102)⟩⟩,⟨⟨⟨Z281,(R (R Z5401 u106 106) u124 124),Z281,Z281⟩,⟨Z1308,(R Z6764 u68 68),Z1308,Z1308⟩,Z2753,Z3816⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z6988 u94 94),Z1509,Z1509⟩,Z2979,Z4270⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5964 u68 68) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z7227 u82 82) u94 94),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R u63 Z3234 63),Z4632⟩,⟨⟨(R Z1153 u24 24),(R Z6232 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7584 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3521,(R Z5125 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5162 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1228 88),(R (R Z6590 u99 99) u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 Z2531 113),(R (R Z7727 u94 94) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3604⟩,⟨⟨(R u79 Z346 79),(R Z5514 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R Z6825 u68 68),Z1389,Z1389⟩,(R u63 Z2821 63),Z3873⟩,⟨⟨Z712,(R (R Z5736 u106 106) u124 124),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7062 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3062 127),Z4422⟩,⟨⟨(R u20 Z980 20),(R Z6026 u68 68),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2155,(R (R Z7269 u82 82) u116 116),Z2155,Z2155⟩,(R u63 Z3267 63),Z4788⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5192 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1268,(R (R Z6720 u68 68) u94 94),Z1268,Z1268⟩,(R u49 Z2549 49),Z3644⟩,⟨⟨(R u65 Z447 65),(R (R Z5556 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1423 76),(R Z6870 u68 68),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R Z2881 u24 24),Z4002⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7134 u74 74) u98 98) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3152 127),(R Z4498 u112 112)⟩,⟨⟨Z1058,(R Z6148 u74 74),Z1058,Z1058⟩,⟨Z2331,Z7324,Z2331,Z2331⟩,Z3324,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5369 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,(R (R Z6748 u68 68) u82 82),Z1296,Z1296⟩,(R u49 Z2712 49),Z3758⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1495 u94 94),Z6917,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2943 113),(R Z4162 u106 106)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5852 u106 106) u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1922 u102 102),(R Z7186 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3209,(R (R (R Z4598 u38 38) u102 102) u107 107)⟩,⟨⟨Z1095,(R (R Z6198 u82 82) u99 99),Z1095,Z1095⟩,⟨Z2361,Z7387,Z2361,Z2361⟩,Z3452,Z5104⟩⟩,⟨⟨⟨Z294,(R Z5417 u124 124),Z294,Z294⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6775 u68 68),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R Z2778 u38 38),Z3827⟩,⟨⟨(R u79 Z647 79),(R (R Z5679 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,Z7023,Z1513,Z1513⟩,Z2990,(R Z4298 u112 112)⟩,⟨⟨Z889,(R Z5978 u68 68),Z889,Z889⟩,⟨Z2096,(R (R Z7235 u82 82) u116 116),Z2096,Z2096⟩,(R u127 Z3248 127),(R Z4654 u106 106)⟩,⟨⟨(R u88 Z1159 88),(R Z6314 u99 99),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7640 u94 94) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3539,(R Z5134 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18791 ok18791)
