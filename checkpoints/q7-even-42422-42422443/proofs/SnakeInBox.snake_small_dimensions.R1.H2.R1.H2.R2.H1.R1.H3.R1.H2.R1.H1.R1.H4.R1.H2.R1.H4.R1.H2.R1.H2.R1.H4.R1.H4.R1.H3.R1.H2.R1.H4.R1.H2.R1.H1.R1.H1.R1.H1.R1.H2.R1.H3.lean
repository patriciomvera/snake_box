import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015863829921888) (lf 90117) (lf 90117)) (node (lf 11745419407) (lf 1062950674377728056) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057755) (lf 8117513249515194957880) (lf 68725987057755) (lf 68725987057755)) (lf 909407)) (node (node (lf 42333143965709) (lf 102265050841116) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772813353) (lf 8707691942095406694412) (lf 31339772813353) (lf 31339772813353)) (lf 6778560549) (lf 3457321)) (node (node (lf 3691192343) (lf 12080218164) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 7305793440084505690132) (lf 581699) (lf 581699)) (lf 16175194343) (lf 3277149)) (node (node (lf 221199) (lf 1008926169741606988) (lf 221199) (lf 221199)) (node (lf 12470512453668770955282) (lf 909818389160493094) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16712130791) (lf 963877532842246168))) (node (node (node (lf 1597587) (lf 14630469648) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 1062958370959122502) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16980353243) (lf 990900775847247932) (lf 16980353243) (lf 16980353243)) (lf 8657969249)) (node (node (lf 11745222795) (lf 963856087936237596) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974297) (lf 7453376395475658784780) (lf 101717107974297) (lf 101717107974297)) (lf 16040911015) (lf 3424567)) (node (node (lf 12416393367) (lf 12885524544) (lf 12416393367) (lf 12416393367)) (node (lf 1035941177349128326) (lf 91263491948580) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194345) (lf 3342701)) (node (node (lf 6509830173) (lf 9298167939321234718810) (lf 6509830173) (lf 6509830173)) (node (lf 16443285653) (lf 828760191998033970) (lf 16443285653) (lf 16443285653)) (lf 141303956283625) (lf 117660831105064))) (node (node (node (lf 2617368583) (lf 1080981565829988368) (lf 2617368583) (lf 2617368583)) (node (lf 33538930286613) (lf 1062977062656868447) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843297) (lf 8117477227315245695044) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 5570453523) (lf 9298167905236374257692) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 828743699055018004) (lf 138001260044443) (lf 138001260044443)) (lf 136355549880550) (lf 3227973)) (node (node (lf 14698373275) (lf 136353804124246) (lf 14698373275) (lf 14698373275)) (node (lf 981897982089117834) (lf 909828284765110308) (lf 981897982089117834) (lf 981897982089117834)) (lf 7718199347) (lf 3449251)) (node (node (lf 417827) (lf 828743701672427540) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 9002902918560800620594) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315739) (lf 107214463926324))) (node (node (node (lf 1245316) (lf 864774696439644184) (lf 1245316) (lf 1245316)) (node (lf 1499191) (lf 1044912086343516172) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 8707854105766852788298) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 10182836929063844724740) (lf 1080962874132037672) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 532543) (lf 9002812830075578630164) (lf 532543) (lf 532543)) (lf 13429788193594314408036) (lf 3457359)) (node (node (lf 121506572230797) (lf 1116992771199696950) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893198023) (lf 1044943972181000228) (lf 13893198023) (lf 13893198023)) (lf 13724936103172250566708) (lf 107214597963792)) (node (node (lf 8486322024707295297670) (lf 127556167467044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510733439179) (lf 7305793459875714990136) (lf 121510733439179) (lf 121510733439179)) (lf 114852565098911132447113276) (lf 123158389325900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868287690473488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817455) (lf 134148203995196) (lf 16174817455) (lf 16174817455)) (node (lf 68725718605853) (lf 8560280143281303289912) (lf 68725718605853) (lf 68725718605853)) (lf 2105583)) (node (node (lf 9887797112474236461060) (lf 117658213859356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524816023607) (lf 909804095509331980) (lf 66524816023607) (lf 66524816023607)) (lf 16443613413) (lf 3309867)) (node (node (lf 12282175639) (lf 123157382692916) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 9002893894868871446548) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 3375457)) (node (node (lf 1319067) (lf 1117015860944044108) (lf 1319067) (lf 1319067)) (node (lf 16309248211) (lf 7453367402570055188518) (lf 16309248211) (lf 16309248211)) (lf 16577880247) (lf 1080971123154092056))) (node (node (node (lf 2483134469) (lf 864791188308672528) (lf 2483134469) (lf 2483134469)) (node (lf 8929061901273685835922) (lf 1044946177043005514) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101304989) (lf 945866977925742652) (lf 15101304989) (lf 15101304989)) (lf 17249050865)) (node (node (lf 13892968591) (lf 1134992876326453276) (lf 13892968591) (lf 13892968591)) (node (lf 106115288703129) (lf 7748542315054057996300) (lf 106115288703129) (lf 106115288703129)) (lf 9076870068535266164902) (lf 3391803)) (node (node (lf 828750302635278484) (lf 138551351017536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 860231) (lf 1098969576328445988) (lf 860231) (lf 860231)) (lf 17248952557) (lf 3457393)) (node (node (lf 4362346513) (lf 828739303625916428) (lf 4362346513) (lf 4362346513)) (node (lf 134154513055892) (lf 909824986230259762) (lf 134154513055892) (lf 134154513055892)) (lf 9445854497302812360888) (lf 13826023502))) (node (node (node (lf 1368199) (lf 1117015860944044048) (lf 1368199) (lf 1368199)) (node (lf 64325255864341) (lf 6789068428839538032652) (lf 64325255864341) (lf 64325255864341)) (node (lf 1153045214564941984) (lf 8560235113882099269700) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326221)) (node (node (lf 14161191059) (lf 12482723880) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 1098959680723779604) (lf 35738222026805) (lf 35738222026805)) (lf 7181262891) (lf 3211591)) (node (node (lf 18143888187405) (lf 136354072559706) (lf 18143888187405) (lf 18143888187405)) (node (lf 59928551710789) (lf 1098979471933243428) (lf 59928551710789) (lf 59928551710789)) (lf 16443662515) (lf 3391869)) (node (node (lf 10773348921001831055364) (lf 945837291984273428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 991319) (lf 9002920932959310135346) (lf 991319) (lf 991319)) (lf 16846119099) (lf 878307492667850806))) (node (node (node (lf 5033517067) (lf 9150548914451132366872) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 747674507984289804) (lf 101717107957927) (lf 101717107957927)) (node (lf 1597603) (lf 9003056058540317540434) (lf 1597603) (lf 1597603)) (lf 3408159)) (node (node (lf 99516071190675) (lf 119852807847976) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581247) (lf 7453313349478921994260) (lf 1581247) (lf 1581247)) (lf 13429788193594314358860) (lf 3227987)) (node (node (lf 121506572181645) (lf 1080969471202000960) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165199) (lf 1044956066809085988) (lf 13893165199) (lf 13893165199)) (lf 16980582645) (lf 119859854393360)) (node (node (lf 57728185999397) (lf 882796792805621798) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733373595) (lf 8560172056890246201400) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345131228) (lf 138551552344140)))) (node (node (node (node (lf 1335429) (lf 327696) (lf 1335429) (lf 1335429)) (node (lf 1966272) (lf 990899676537126980) (lf 1966272) (lf 1966272)) (node (lf 68725718491165) (lf 9003056044246666379320) (lf 68725718491165) (lf 68725718491165)) (lf 9445859000902036996286)) (node (node (lf 10470137994) (lf 136349911810076) (lf 10470137994) (lf 10470137994)) (node (lf 35737953542169) (lf 1098955282677465100) (lf 35737953542169) (lf 35737953542169)) (lf 7047274567) (lf 3162419)) (node (node (lf 12282159239) (lf 105565330604086) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512599404548) (lf 8707773011286746021908) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1974385) (lf 3514795)) (node (node (lf 1269903) (lf 8855401038958056620110) (lf 1269903) (lf 1269903)) (node (lf 16443482323) (lf 8560280133385698639910) (lf 16443482323) (lf 16443482323)) (lf 9150697582724241866934) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 1116998268757737488) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 990907373118521426) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 1044950569250865212) (lf 794719) (lf 794719)) (lf 17249018081)) (node (node (lf 1224996691971784716) (lf 8265105201110486532124) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1116998273120780468) (lf 9002920912068589207564) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7584161833) (lf 3375425)) (node (node (lf 6107389979) (lf 16107044940) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385855918146) (lf 891810587452260388) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 1974505) (lf 3178869)) (node (node (lf 12953329821) (lf 909804096918732812) (lf 12953329821) (lf 12953329821)) (node (lf 5839151127) (lf 7453367409167124955186) (lf 5839151127) (lf 5839151127)) (lf 1153058410180968632) (lf 16107724912))) (node (node (node (lf 11208417415) (lf 864774695634141208) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 8559955859918876213260) (lf 64324987297813) (lf 64324987297813)) (node (lf 106994141370981130044981282) (lf 8707908145663846449220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 14161240211) (lf 14630469672) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 9002758786880050085908) (lf 68723570860085) (lf 68723570860085)) (lf 15906726059) (lf 3342663)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (node (lf 59928551710733) (lf 127550328635428) (lf 59928551710733) (lf 59928551710733)) (lf 16846315699) (lf 3539325)) (node (node (lf 30239724216359) (lf 1062930883168428052) (lf 30239724216359) (lf 30239724216359)) (node (lf 794649) (lf 9003056040948131495986) (lf 794649) (lf 794649)) (lf 68727329366109) (lf 1116999922186387510))) (node (node (node (lf 13624254603) (lf 10469310492) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 7231925394598193938444) (lf 135802102669479) (lf 135802102669479)) (lf 7852597349) (lf 3178789)) (node (node (lf 10537345173) (lf 1117010363385823272) (lf 10537345173) (lf 10537345173)) (node (lf 1581121) (lf 9002839851673342902292) (lf 1581121) (lf 1581121)) (lf 1135039063399416036) (lf 3539287)) (node (node (lf 990879889489084556) (lf 963883575726948428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1835214) (lf 7453286337776762372134) (lf 1835214) (lf 1835214)) (lf 16980549861) (lf 878297595049787416)) (node (node (lf 10994736881380117200906) (lf 1098969576328912934) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003407790235) (lf 8117459206319666413624) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609204256988) (lf 981902379597906006)))) (node (node (node (node (lf 1335431) (lf 136347495235600) (lf 1335431) (lf 1335431)) (node (lf 92487031319405306755432466) (lf 909835982755938374) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 105181121531399715726917660) (lf 945863679390810172) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8658067521)) (node (node (lf 5301739535) (lf 9150404801462079504412) (lf 5301739535) (lf 5301739535)) (node (lf 35737953443865) (lf 8117450174931155845132) (lf 35737953443865) (lf 35737953443865)) (lf 16577798375) (lf 3375413)) (node (node (lf 1677910037) (lf 12482871354) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821735768159698950) (lf 9003001981259928535060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657395039200723052) (lf 3211625)) (node (node (lf 8191210140627507527822) (lf 9298140915524447191126) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443400341) (lf 7231952432688632627242) (lf 16443400341) (lf 16443400341)) (lf 8121032761) (lf 981891931620196380))) (node (node (node (lf 10000375941) (lf 963883575726948368) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 1044956072647655516) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843423) (lf 1099008059235991612) (lf 1843423) (lf 1843423)) (lf 17248821441)) (node (node (lf 1543675923) (lf 8265123215508996046876) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 8707908114877520871436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136905372803301) (lf 3506497)) (node (node (lf 14698127515) (lf 123159127523406) (lf 14698127515) (lf 14698127515)) (node (lf 99740291233317385788735498) (lf 1098976173398310948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8255348851) (lf 3252619)) (node (node (lf 15101075617) (lf 1062926485121916940) (lf 15101075617) (lf 15101075617)) (node (lf 1108007568553951430) (lf 8707746006181656166450) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599027) (lf 963877534318641198))) (node (node (node (lf 10201645188) (lf 117657945423896) (lf 10201645188) (lf 10201645188)) (node (lf 134702322573461) (lf 828739301008506892) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 8707773038774536716358) (lf 1876163) (lf 1876163)) (lf 3490073)) (node (node (lf 29139004497941) (lf 16912449576) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311901) (lf 7305712375291212873748) (lf 68723839311901) (lf 68723839311901)) (lf 15772246187) (lf 3260747)) (node (node (lf 85837127663780156267462668) (lf 864790089602433076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59929625468941) (lf 909834881834975268) (lf 59929625468941) (lf 59929625468941)) (lf 13724936103172250681444) (lf 3539327)) (node (node (lf 819750800901554310) (lf 108858027065380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51133398278219) (lf 990893079265771576) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658419804) (lf 1116999922857476160))) (node (node (node (lf 13624369291) (lf 1116978477548240924) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 7453313345080875483148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693637) (lf 3309861)) (node (node (lf 10537312389) (lf 123156980039726) (lf 10537312389) (lf 10537312389)) (node (lf 11806492703664705568800) (lf 945837291111677972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211023) (lf 3490139)) (node (node (lf 270359) (lf 1008923970718318668) (lf 270359) (lf 270359)) (node (lf 1728595) (lf 8707691956389057855526) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 89620398833688)) (node (node (lf 1433647) (lf 882806686598291512) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 7748542339243313807416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056831) (lf 1135024766928781398))))) (node (node (node (node (node (lf 155653) (lf 1117015865977405536) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 1098979471933562936) (lf 16040452263) (lf 16040452263)) (node (lf 53332555816989) (lf 8560235107285029503032) (lf 53332555816989) (lf 53332555816989)) (lf 115457138689183988937637950)) (node (node (lf 9887797105876965343236) (lf 105563585773596) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136309) (lf 9002839847275296391180) (lf 66524279136309) (lf 66524279136309)) (lf 15906709733) (lf 3162411)) (node (node (lf 5838921751) (lf 113261777895476) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 7453367392674450538516) (lf 614467) (lf 614467)) (lf 16175194319) (lf 3293533)) (node (node (lf 188431) (lf 1080983764853276748) (lf 188431) (lf 188431)) (node (lf 14698602707) (lf 1044926379994873894) (lf 14698602707) (lf 14698602707)) (lf 16712130775) (lf 981891931351760920))) (node (node (node (lf 7158066364012550996100) (lf 15033171984) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273753084066) (lf 1098987168514957382) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832853149) (lf 1044943972181000252) (lf 14832853149) (lf 14832853149)) (lf 8657969217)) (node (node (lf 13892706443) (lf 981870486714155036) (lf 13892706443) (lf 13892706443)) (node (lf 106115288719513) (lf 7748524300655548481548) (lf 106115288719513) (lf 106115288719513)) (lf 16577781959) (lf 3506487)) (node (node (lf 10805780629) (lf 123158187999296) (lf 10805780629) (lf 10805780629)) (node (lf 1035945575395639430) (lf 882796790993436708) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1974511) (lf 3285391)) (node (node (lf 2214797329) (lf 666609717040283660) (lf 2214797329) (lf 2214797329)) (node (lf 134155184259268) (lf 7231952437086679138354) (lf 134155184259268) (lf 134155184259268)) (lf 141303956283577) (lf 123158389325864))) (node (node (node (lf 4765048839) (lf 1117010363385823248) (lf 4765048839) (lf 4765048839)) (node (lf 64325524332597) (lf 1099005865245966440) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450695200) (lf 8560199085085080240196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326211)) (node (node (lf 10134659219) (lf 11677319208) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 81367887282196) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 136355549880548) (lf 3260741)) (node (node (lf 8043618171440365453450) (lf 138552827412566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053955576127045770) (lf 990893079265738788) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577896691) (lf 3473785)) (node (node (lf 1368227) (lf 882786897200971796) (lf 1368227) (lf 1368227)) (node (lf 794711) (lf 7748542335944778924082) (lf 794711) (lf 794711)) (lf 16846315707) (lf 963877534721294388))) (node (node (node (lf 1006739467) (lf 981868287690899480) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 1062926485121433612) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 8707908148962381332554) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 10182836931262867980292) (lf 1135006070465789992) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516155) (lf 828743699323617300) (lf 516155) (lf 516155)) (lf 13429734148749317144652) (lf 3490127)) (node (node (lf 88521223348365) (lf 963875879145537600) (lf 88521223348365) (lf 88521223348365)) (node (lf 16040714443) (lf 1044946171204288548) (lf 16040714443) (lf 16040714443)) (lf 139104933028083) (lf 13086851088)) (node (node (lf 31338833174565) (lf 127550328922148) (lf 31338833174565) (lf 31338833174565)) (node (lf 138003542139091) (lf 7453367412465659838520) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245805) (lf 131954482479180)))) (node (node (node (node (lf 1106053) (lf 10469212176) (lf 1106053) (lf 1106053)) (node (lf 1573038) (lf 891820484734795844) (lf 1573038) (lf 1573038)) (node (lf 68725987057741) (lf 8707854095871248138296) (lf 68725987057741) (lf 68725987057741)) (lf 2056439)) (node (node (lf 85771370446980) (lf 119857237147676) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136297) (lf 945832893065166860) (lf 66524279136297) (lf 66524279136297)) (lf 15906676933) (lf 3326251)) (node (node (lf 14429659287) (lf 131953475846196) (lf 14429659287) (lf 14429659287)) (node (lf 1663171) (lf 8560181044298291658772) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 3408225)) (node (node (lf 1319063) (lf 1135030259721961548) (lf 1319063) (lf 1319063)) (node (lf 14698569875) (lf 8560172046994641551398) (lf 14698569875) (lf 14698569875)) (lf 16577781975) (lf 1116982327987077144))) (node (node (node (lf 4630618117) (lf 1116992771199516688) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 1044946171204460618) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 1044946171204288572) (lf 139103322218653) (lf 139103322218653)) (lf 17249050849)) (node (node (lf 927837190347636870) (lf 7896134290838605381660) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 136902151184565) (lf 8117477196528920117260) (lf 136902151184565) (lf 136902151184565)) (lf 1908841) (lf 3440955)) (node (node (lf 3959660571) (lf 13825065036) (lf 3959660571) (lf 3959660571)) (node (lf 860229) (lf 828760191729549348) (lf 860229) (lf 860229)) (lf 1974509) (lf 3482023)) (node (node (lf 6509830161) (lf 76972189777932) (lf 6509830161) (lf 6509830161)) (node (lf 134155184144532) (lf 1044932977064640562) (lf 134155184144532) (lf 134155184144532)) (lf 1153058410315284664) (lf 14362894422))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (node (lf 33538661720085) (lf 666609714691473420) (lf 33538661720085) (lf 33538661720085)) (node (lf 876645) (lf 8707809066472044118084) (lf 876645) (lf 876645)) (lf 3375377)) (node (node (lf 12013723795) (lf 12885426216) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 6789149498030877360148) (lf 35738222026781) (lf 35738222026781)) (lf 16040960235) (lf 3227975)) (node (node (lf 33537319477269) (lf 138553095848026) (lf 33537319477269) (lf 33537319477269)) (node (lf 42336231399437) (lf 107756703416356) (lf 42336231399437) (lf 42336231399437)) (lf 16577880275) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 990873288258060308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 712729) (lf 8560235103986494619698) (lf 712729) (lf 712729)) (lf 9298289549712696230074) (lf 107214598144054))) (node (node (node (lf 9597722763) (lf 8265123213309972791320) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 7231871351402665394188) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929278100447367282850) (lf 9003056064037875679324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 10268876947) (lf 136347495530536) (lf 10268876947) (lf 10268876947)) (node (lf 1564859) (lf 8117396136133673811988) (lf 1564859) (lf 1564859)) (lf 139104396091627) (lf 3277139)) (node (node (lf 720662262378037388) (lf 1116998268757835840) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8781650092016033906830) (lf 1062977062656868388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028021) (lf 123158389325840)) (node (node (lf 1333122668064743462) (lf 891803992060379174) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 138003542139035) (lf 8707746009480191049784) (lf 138003542139035) (lf 138003542139035)) (lf 1153060609606975724) (lf 963883583041880142)))) (node (node (node (node (lf 1597573) (lf 100059182333968) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 1044942872669577284) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861196) (lf 9003074058645175894072) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 8658067577)) (node (node (lf 10470137988) (lf 138548935098396) (lf 10470137988) (lf 10470137988)) (node (lf 66524816023605) (lf 7305793435686459179020) (lf 66524816023605) (lf 66524816023605)) (lf 7047274535) (lf 3227955)) (node (node (lf 14429642887) (lf 131953610063926) (lf 14429642887) (lf 14429642887)) (node (lf 15369543813) (lf 9002920916466635718676) (lf 15369543813) (lf 15369543813)) (lf 62129856946281) (lf 3162467)) (node (node (lf 1564827) (lf 9298122896727891165262) (lf 1564827) (lf 1564827)) (node (lf 14832787605) (lf 8707908129171172032550) (lf 14832787605) (lf 14832787605)) (lf 2039929) (lf 878300893853155356))) (node (node (node (lf 1155205) (lf 117653516156944) (lf 1155205) (lf 1155205)) (node (lf 33538661834789) (lf 1044950575089516626) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 1044956066809086012) (lf 778331) (lf 778331)) (lf 17249018049)) (node (node (lf 149535729000462) (lf 8855401011470265925660) (lf 149535729000462) (lf 149535729000462)) (node (lf 1116994424628740248) (lf 8560235083095773691916) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 8121032745) (lf 3408193)) (node (node (lf 10537361555) (lf 16643981388) (lf 10537361555) (lf 10537361555)) (node (lf 99739700883462732043010058) (lf 909824986230177828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105585) (lf 3277173)) (node (node (lf 15100813469) (lf 945832893937762316) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038389123694614) (lf 7748515314347014651954) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389615707) (lf 16644595832))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 8707529812508821061644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892581) (lf 9003056050843736145988) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 14161436819) (lf 15033172008) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 9002776801278559600660) (lf 68723570860061) (lf 68723570860061)) (lf 16040943819) (lf 3162443)) (node (node (lf 51131384569869) (lf 136355548954736) (lf 51131384569869) (lf 51131384569869)) (node (lf 59929625468997) (lf 129749620326436) (lf 59929625468997) (lf 59929625468997)) (lf 16309182643) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 1098983322371915796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8120967193) (lf 882806686598266936) (lf 8120967193) (lf 8120967193)) (lf 68727329366077) (lf 107214866579514))) (node (node (node (lf 11476787339) (lf 810733698323644444) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 828739301277106188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 3195173)) (node (node (lf 99516071190661) (lf 1117015860944044072) (lf 99516071190661) (lf 99516071190661)) (node (lf 11806208975238779568160) (lf 882786895388966932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 131957302051044) (lf 3359067)) (node (node (lf 990878240020267148) (lf 981897974504865868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1966286) (lf 828753594928267302) (lf 1966286) (lf 1966286)) (lf 16980549813) (lf 878300893584719896)) (node (node (lf 837765199679471754) (lf 882798991828877354) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029675210) (lf 8560181064089500958776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056891) (lf 1008923977362178134)))) (node (node (node (node (lf 1597575) (lf 12080021520) (lf 1597575) (lf 1597575)) (node (lf 102816619602099) (lf 945864779774967878) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101305051) (lf 1044942872669356092) (lf 15101305051) (lf 15101305051)) (lf 8658034801)) (node (node (lf 5301723147) (lf 864776895462899740) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023593) (lf 8560172032700990390284) (lf 66524816023593) (lf 66524816023593)) (lf 15638257863) (lf 3424565)) (node (node (lf 3825410069) (lf 123157785346106) (lf 3825410069) (lf 3825410069)) (node (lf 127008023109831) (lf 9003056024455457079316) (lf 127008023109831) (lf 127008023109831)) (lf 1657395039200723048) (lf 3178861)) (node (node (lf 2214830105) (lf 9150593984532266614870) (lf 2214830105) (lf 2214830105)) (node (lf 16443482309) (lf 8560118005998136262698) (lf 16443482309) (lf 16443482309)) (lf 113643749955258445950943288) (lf 1008913529384468508))) (node (node (node (lf 13221601413) (lf 981897974504865808) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 1044956066809110620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827035) (lf 7453376426261984362564) (lf 1827035) (lf 1827035)) (lf 3162371)) (node (node (lf 1812111379) (lf 8855419025868775440412) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 9003056020057410568204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1117024664621465828) (lf 3522881)) (node (node (lf 12550627475) (lf 119861129461846) (lf 12550627475) (lf 12550627475)) (node (lf 129207314800843) (lf 101159096746020) (lf 129207314800843) (lf 129207314800843)) (lf 7852679251) (lf 3375481)) (node (node (lf 303139) (lf 1098955282677751820) (lf 303139) (lf 303139)) (node (lf 999917328870719638) (lf 9002893911361545863218) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599019) (lf 1008913530592428078))) (node (node (node (lf 1097860) (lf 123155503644696) (lf 1097860) (lf 1097860)) (node (lf 134702591025301) (lf 76969840771084) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876131) (lf 8560235117180634153034) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 83417800140907063963435012) (lf 864790088797028392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 7453286327881157722132) (lf 68723570810909) (lf 68723570810909)) (lf 9224444023324234301610) (lf 3293515)) (node (node (lf 85837127663781805736230924) (lf 1135006070465986612) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695823) (lf 1044942872669356068) (lf 1695823) (lf 1695823)) (lf 13724936103172250681396) (lf 107212584452112)) (node (node (lf 1035927981531652258) (lf 111057050353700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 104575551798932480008470554) (lf 1044936275599523896) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 114852675792889672658419772) (lf 113262784528460))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 7748461250260765179916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693605) (lf 3326245)) (node (node (lf 12147990677) (lf 100067638165556) (lf 12147990677) (lf 12147990677)) (node (lf 1153027620231119008) (lf 1044916484390223892) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7584210991) (lf 3539291)) (node (node (lf 270351) (lf 1080981565829988428) (lf 270351) (lf 270351)) (node (lf 12470512453668972421186) (lf 9002839861568947552294) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8121147447) (lf 107212584878104)) (node (node (lf 11142328850567594819598) (lf 882806688410271800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956382669815962) (lf 8117477220718175928376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007735) (lf 1008926176385433690))))) (node (node (node (node (node (lf 90119) (lf 1135030264486920288) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 107758515421244) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605901) (lf 8707809059874974351416) (lf 68725718605901) (lf 68725718605901)) (lf 2105595)) (node (node (lf 9887797112474236461066) (lf 10469605404) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737953558569) (lf 882782497342455820) (lf 35737953558569) (lf 35737953558569)) (lf 16443580645) (lf 3244331)) (node (node (lf 10268893331) (lf 117659824472116) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 8560172037099036901396) (lf 680003) (lf 680003)) (lf 16175194287) (lf 3342685)) (node (node (lf 778255) (lf 1117012562409111628) (lf 778255) (lf 778255)) (node (lf 16309215443) (lf 1062940778772791334) (lf 16309215443) (lf 16309215443)) (lf 16712130743) (lf 1008895936929988632))) (node (node (node (lf 1089541) (lf 16107044880) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 945866978798223434) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103053766813) (lf 1062958370958917692) (lf 139103053766813) (lf 139103053766813)) (lf 8657838145)) (node (node (lf 11745222791) (lf 1008892084881031196) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 8560181039900245147660) (lf 136902151184567) (lf 136902151184567)) (lf 16577781927) (lf 3522871)) (node (node (lf 12416393365) (lf 131954281152576) (lf 12416393365) (lf 12416393365)) (node (lf 581701) (lf 990883183660941348) (lf 581701) (lf 581701)) (lf 16175177961) (lf 3408241)) (node (node (lf 4362346521) (lf 76972189581324) (lf 4362346521) (lf 4362346521)) (node (lf 120960373522580) (lf 9002839868166017318962) (lf 120960373522580) (lf 120960373522580)) (lf 136905641238713) (lf 13087801408))) (node (node (node (lf 1171591) (lf 1135024762163740688) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 1099005860212703327) (lf 31339638464533) (lf 31339638464533)) (node (lf 17248821469) (lf 8707773037675025088580) (lf 17248821469) (lf 17248821469)) (lf 3244301)) (node (node (lf 10403094675) (lf 12080021544) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 882786895388770324) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315742795) (lf 3293509)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (node (lf 1053962173196812426) (lf 1044936275599491108) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846332147) (lf 3187075)) (node (node (lf 1400995) (lf 891794096455729172) (lf 1400995) (lf 1400995)) (node (lf 8120967255) (lf 8117477217419641045042) (lf 8120967255) (lf 8120967255)) (lf 16846250203) (lf 1008913530995081268))) (node (node (node (lf 2885787659) (lf 8043708241229526974488) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 6567788564747913576460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925315) (lf 9003056054142271029322) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 10182836931263069331460) (lf 100060658843688) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516151) (lf 7231952420594004721684) (lf 516151) (lf 516151)) (lf 13429788193594314408012) (lf 3539279)) (node (node (lf 121506840682645) (lf 981890277923455040) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893197967) (lf 1062960569982205988) (lf 13893197967) (lf 13893197967)) (lf 16712114419) (lf 113262784528400)) (node (node (lf 57727112241189) (lf 129749620613156) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510733439131) (lf 7748515317645549535288) (lf 121510733439131) (lf 121510733439131)) (lf 141304224719085) (lf 136347495530531)))) (node (node (node (node (lf 1138821) (lf 864776894657298448) (lf 1138821) (lf 1138821)) (node (lf 16107700398) (lf 909834883244310596) (lf 16107700398) (lf 16107700398)) (node (lf 53332555702301) (lf 9003002001051137835064) (lf 53332555702301) (lf 53332555702301)) (lf 2023663)) (node (node (lf 85771370446980) (lf 123155772080156) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136281) (lf 1044912086343712780) (lf 66524279136281) (lf 66524279136281)) (lf 16443547845) (lf 3359023)) (node (node (lf 12282159251) (lf 136351522422836) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 9002902902068126203924) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 3473761)) (node (node (lf 1319055) (lf 1135043453861691468) (lf 1319055) (lf 1319055)) (node (lf 8929206034056095482002) (lf 8707745999584586399782) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577781943) (lf 1116999920173121560))) (node (node (node (lf 2483200005) (lf 105558217064464) (lf 2483200005) (lf 2483200005)) (node (lf 33538930286643) (lf 1062960569982378058) (lf 33538930286643) (lf 33538930286643)) (node (lf 16980353181) (lf 1062960569982206012) (lf 16980353181) (lf 16980353181)) (lf 17249050817)) (node (node (lf 1224996691971784716) (lf 8043708243428550230044) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136901614280857) (lf 8560199054298754662412) (lf 136901614280857) (lf 136901614280857)) (lf 8121098345) (lf 3277117)) (node (node (lf 6107144219) (lf 14630469708) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 97860561813540) (lf 1663051) (lf 1663051)) (lf 17248952553) (lf 3506545)) (node (node (lf 6510092321) (lf 882782499154460684) (lf 6510092321) (lf 6510092321)) (node (lf 5839151175) (lf 1098976173398392882) (lf 5839151175) (lf 5839151175)) (lf 1121531563521933496) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 8043483061248158040088) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299813) (lf 7231790286609372577804) (lf 64325524299813) (lf 64325524299813)) (node (lf 942181) (lf 8560280149878373056580) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 14161207443) (lf 622632) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 7231871355800711905300) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 3260743)) (node (node (lf 33537050976269) (lf 131956428636256) (lf 33537050976269) (lf 33537050976269)) (node (lf 59929625469003) (lf 108856349261860) (lf 59929625469003) (lf 59929625469003)) (lf 16577880243) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 1044940126843371540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8120885273) (lf 9002956961756329164850) (lf 8120885273) (lf 8120885273)) (lf 2072701) (lf 963877534855512118))) (node (node (node (lf 10403029131) (lf 8855419023669752184856) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 8560036924712169029644) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876069) (lf 9003074085033454960744) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 10537312403) (lf 1117005965339246632) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 8560117993903508357140) (lf 1564855) (lf 1564855)) (lf 139104396091621) (lf 3293523)) (node (node (lf 8117288054694580748428) (lf 1135012667535753280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16175079631) (lf 1099005860212703268) (lf 16175079631) (lf 16175079631)) (lf 16712114405) (lf 136352529055760)) (node (node (lf 1400875) (lf 945847187588923430) (lf 1400875) (lf 1400875)) (node (lf 120410684874907) (lf 9002893914660080746552) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606910172) (lf 1008919579315667022)))) (node (node (node (node (lf 1138823) (lf 105557411561488) (lf 1138823) (lf 1138823)) (node (lf 32439284441139) (lf 1062957271447494724) (lf 32439284441139) (lf 32439284441139)) (node (lf 12839366271999406604316) (lf 891820483057057852) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8658067569)) (node (node (lf 1171471) (lf 810733699934355484) (lf 1171471) (lf 1171471)) (node (lf 31339638497305) (lf 7453367388276404027404) (lf 31339638497305) (lf 31339638497305)) (lf 6912794663) (lf 3277107)) (node (node (lf 14429905047) (lf 136351656640566) (lf 14429905047) (lf 14429905047)) (node (lf 125357547602052) (lf 8560235087493820203028) (lf 125357547602052) (lf 125357547602052)) (lf 70926084186217) (lf 3309923)) (node (node (lf 1826971) (lf 8265123247394833252438) (lf 1826971) (lf 1826971)) (node (lf 16443400389) (lf 9003056034351061729318) (lf 16443400389) (lf 16443400389)) (lf 8121131113) (lf 107212853313564))) (node (node (node (lf 1220741) (lf 119852807847952) (lf 1220741) (lf 1220741)) (node (lf 33538661834773) (lf 1044950569250971730) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 1062977062656868412) (lf 778327) (lf 778327)) (lf 17248952545)) (node (node (lf 149535729000460) (lf 9150548916650155622428) (lf 149535729000460) (lf 149535729000460)) (node (lf 1531963) (lf 8560280119092047478796) (lf 1531963) (lf 1531963)) (lf 108807751488355205487820840) (lf 3440961)) (node (node (lf 10537361547) (lf 16912449612) (lf 10537361547) (lf 10537361547)) (node (lf 99740291179273090748661770) (lf 945853783786012708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1990771) (lf 3309941)) (node (node (lf 12953329817) (lf 990868890211549196) (lf 12953329817) (lf 12953329817)) (node (lf 135804116164807) (lf 8117450195821876772914) (lf 135804116164807) (lf 135804116164807)) (lf 8389615675) (lf 16913031292))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 9002677717688710758412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925349) (lf 9003074065242245660740) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 7748434236364146507923) (lf 16107044904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221977629) (lf 801722101559345172) (lf 35738221977629) (lf 35738221977629)) (lf 16846250187) (lf 3195211)) (node (node (lf 85837127663781805736280084) (lf 138554572243056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 51132458639373) (lf 134148203708452) (lf 51132458639373) (lf 51132458639373)) (lf 2007157) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 93464864047140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 991257) (lf 909828284765143096) (lf 991257) (lf 991257)) (lf 68727329235005) (lf 1008913531397734458))) (node (node (node (lf 13624270987) (lf 819740897712603164) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 7231952416195958210572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258149) (lf 3227941)) (node (node (lf 10268876933) (lf 1135043453861691432) (lf 10268876933) (lf 10268876933)) (node (lf 96718788228421268288241696) (lf 891794094777925652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 138554573168874) (lf 3391835)) (node (node (lf 990879889489035404) (lf 1008919572671742028) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16107962574) (lf 7231952430489609371686) (lf 16107962574) (lf 16107962574)) (lf 16443547829) (lf 878301993096364056)) (node (node (lf 1053937981793255562) (lf 882803389875388466) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191345281055680184474) (lf 8707755016679445807160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056879) (lf 1080981571400237142)))) (node (node (node (node (lf 1204363) (lf 622608) (lf 1204363) (lf 1204363)) (node (lf 100617462112403) (lf 990900776048754758) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103322218715) (lf 1062957271447273532) (lf 139103322218715) (lf 139103322218715)) (lf 8658034785)) (node (node (lf 5301723143) (lf 8265006121918684200988) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023577) (lf 8707745985290935238668) (lf 66524816023577) (lf 66524816023577)) (lf 15638257831) (lf 3359031)) (node (node (lf 10330428900450345598996) (lf 136351925076026) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035945575865442498) (lf 9003074038853966594068) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1657395039200706664) (lf 3244397)) (node (node (lf 2214830097) (lf 8855446081551400173658) (lf 2214830097) (lf 2214830097)) (node (lf 14832672917) (lf 8560172049193664806954) (lf 14832672917) (lf 14832672917)) (lf 136905775554793) (lf 1116999920441557020))) (node (node (node (lf 13221666949) (lf 981902372551442448) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 1062970465587028060) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 8707755023276515573828) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 3422724115) (lf 9150566931048665137180) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 9003074034455920082956) (lf 102816351084699) (lf 102816351084699)) (lf 131957033582820) (lf 3547567)) (node (node (lf 14698111123) (lf 123159664394326) (lf 14698111123) (lf 14698111123)) (node (lf 120410416439435) (lf 882806686598234148) (lf 120410416439435) (lf 120410416439435)) (lf 7852679219) (lf 3408249)) (node (node (lf 319523) (lf 81370236092436) (lf 319523) (lf 319523)) (node (lf 1108007568553951382) (lf 7748524321546269409330) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599003) (lf 1116999921649516590))) (node (node (node (lf 10201645188) (lf 131951596797976) (lf 10201645188) (lf 10201645188)) (node (lf 134152566751380) (lf 882782497342259212) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925351) (lf 8707809069770579001418) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 10182728842672787832836) (lf 98961147199528) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11658900736126696767516) (lf 7748434233061047418900) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 1941613) (lf 3342667)) (node (node (lf 86322065875085) (lf 864791189114060854) (lf 86322065875085) (lf 86322065875085)) (node (lf 12322920488879339945998) (lf 1062957271447273508) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13724918087124272316468) (lf 1597456)) (node (node (lf 1035923583015338118) (lf 115455096930340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 104576584825608357357961242) (lf 1062950674377441336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658288700) (lf 117660831105100))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 8117396131735627300876) (lf 1515577) (lf 1515577)) (lf 7852564549) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 102266661453876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1597507) (lf 1062930883168141332) (lf 1597507) (lf 1597507)) (lf 7449731119) (lf 3178845)) (node (node (lf 778273) (lf 1117010363385823308) (lf 778273) (lf 778273)) (node (lf 12470404365078690807826) (lf 882796790993616934) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 7986667575) (lf 927848735823216664)) (node (node (lf 11745452199) (lf 891813887665029176) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 8707773031077955321912) (lf 1810525) (lf 1810525)) (lf 1007727) (lf 1117012567442522202))))) (node (node (node (node (node (lf 155659) (lf 1135043458626453624) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 120952655151164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398229021) (lf 9002956965054864048184) (lf 51133398229021) (lf 51133398229021)) (lf 2105591)) (node (node (lf 9887797112474035109892) (lf 113260167282716) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558553) (lf 891789696731414540) (lf 35737953558553) (lf 35737953558553)) (lf 15638241477) (lf 3260715)) (node (node (lf 10268893319) (lf 119858847760436) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 8707745989688981749780) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 1135026961187029068) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430134419) (lf 7305793449980110340134) (lf 14430134419) (lf 14430134419)) (lf 16577880279) (lf 1008913529116033048))) (node (node (node (lf 1409392645) (lf 16643981328) (lf 1409392645) (lf 1409392645)) (node (lf 8929061900174174208146) (lf 990902975072010314) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980386013) (lf 1098987168514752572) (lf 16980386013) (lf 16980386013)) (lf 17249050873)) (node (node (lf 13892706439) (lf 1116978477548535836) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297241) (lf 8707754992490189996044) (lf 136901614297241) (lf 136901614297241)) (lf 15503777959) (lf 3359035)) (node (node (lf 12416458905) (lf 136352327729216) (lf 12416458905) (lf 12416458905)) (node (lf 7047012421) (lf 1062940778772611108) (lf 7047012421) (lf 7047012421)) (lf 16175177961) (lf 3441009)) (node (node (lf 6509830169) (lf 765688908842614796) (lf 6509830169) (lf 6509830169)) (node (lf 134155184259220) (lf 882803388063383602) (lf 134155184259220) (lf 134155184259220)) (lf 1153058410315284712) (lf 1597516))) (node (node (node (lf 1237127) (lf 1080983764853276688) (lf 1237127) (lf 1237127)) (node (lf 64325255864357) (lf 1099008059235991647) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304993) (lf 9002920942854914785348) (lf 15101304993) (lf 15101304993)) (lf 3293453)) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 1044916484390027284) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7315742763) (lf 3342661)) (node (node (lf 15944730714125) (lf 131956025983066) (lf 15944730714125) (lf 15944730714125)) (node (lf 51132458688581) (lf 1062950674377408548) (lf 51132458688581) (lf 51132458688581)) (lf 16443662547) (lf 3375485)) (node (node (lf 1466531) (lf 909808494965243924) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 8560199075189475590194) (lf 6510272537) (lf 6510272537)) (lf 16846250171) (lf 1135014320561684532))) (node (node (node (lf 5033271307) (lf 8265105198911463276568) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 6789149493632830849036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 9003074068540780544074) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 86321931657363) (lf 105558217064488) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 7305739396888977145876) (lf 516143) (lf 516143)) (lf 13429788191944845590604) (lf 3162451)) (node (node (lf 121506840682637) (lf 1008911876090331200) (lf 121506840682637) (lf 121506840682637)) (node (lf 16040714439) (lf 1044950569250865188) (lf 16040714439) (lf 16040714439)) (lf 16980549875) (lf 117660831105040)) (node (node (lf 57728185999399) (lf 134148203995172) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139083) (lf 8117450199120411656248) (lf 138003542139083) (lf 138003542139083)) (lf 139104664527069) (lf 136352529055820)))) (node (node (node (node (lf 1204357) (lf 1008892084880637968) (lf 1204357) (lf 1204357)) (node (lf 1966254) (lf 945863680263340100) (lf 1966254) (lf 1966254)) (node (lf 68725987057693) (lf 8707908139066776682552) (lf 68725987057693) (lf 68725987057693)) (lf 2023615)) (node (node (lf 9463480452) (lf 131951865233436) (lf 9463480452) (lf 9463480452)) (node (lf 35737953542185) (lf 1062926485121630220) (lf 35737953542185) (lf 35737953542185)) (lf 1099008067021611204) (lf 3506479)) (node (node (lf 14429642899) (lf 138550545711156) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 8560199058696801173524) (lf 1613893) (lf 1613893)) (lf 16040714415) (lf 3490145)) (node (node (lf 1269911) (lf 8043744299713359953998) (lf 1269911) (lf 1269911)) (node (lf 14832787653) (lf 8560181054193896308774) (lf 14832787653) (lf 14832787653)) (lf 16577650871) (lf 1135014318682636312))) (node (node (node (lf 4630683653) (lf 1008911876090232848) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 1098989367538212938) (lf 31339638579237) (lf 31339638579237)) (node (lf 1135030266232520860) (lf 1098989367538040892) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018097)) (node (node (lf 149534722342924) (lf 8043744272225569259548) (lf 149534722342924) (lf 149534722342924)) (node (lf 136902151184537) (lf 8707773006888699510796) (lf 136902151184537) (lf 136902151184537)) (lf 66528037642281) (lf 3350935)) (node (node (lf 3959644179) (lf 15033172044) (lf 3959644179) (lf 3959644179)) (node (lf 50033081294923) (lf 882803388063301668) (lf 50033081294923) (lf 50033081294923)) (lf 17248952553) (lf 3539313)) (node (node (lf 10805813401) (lf 891789698409218060) (lf 10805813401) (lf 10805813401)) (node (lf 7986667603) (lf 7305793456577180106802) (lf 7986667603) (lf 7986667603)) (lf 1153058410315186360) (lf 15033983072))) (node (node (node (lf 13355835527) (lf 10200875032) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 7453151215494289850380) (lf 64325524299797) (lf 64325524299797)) (node (lf 942183) (lf 8707854102468317904964) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 12013756563) (lf 13825065000) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 8560036929110215540756) (lf 33539064504349) (lf 33539064504349)) (lf 15906726091) (lf 3293511)) (node (node (lf 51129237020685) (lf 136354475212896) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132458688525) (lf 111055640952868) (lf 51132458688525) (lf 51132458688525)) (lf 16846315731) (lf 3506557)) (node (node (lf 1368103) (lf 1044916484390510612) (lf 1368103) (lf 1368103)) (node (lf 991329) (lf 8560280139982768406578) (lf 991329) (lf 991329)) (lf 70926889558125) (lf 1008913531129298998))) (node (node (node (lf 11476770955) (lf 9150593950447406153752) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 8707610877302113878028) (lf 101717107859607) (lf 101717107859607)) (lf 7315726437) (lf 3522847)) (node (node (lf 86321931657349) (lf 1008923970718318632) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564847) (lf 8707691946493453205524) (lf 1564847) (lf 1564847)) (lf 1135039063399416036) (lf 3342675)) (node (node (lf 990879889489084564) (lf 8043744292016778559552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16107962574) (lf 7231925408891845099558) (lf 16107962574) (lf 16107962574)) (lf 16712114357) (lf 878287699444989976)) (node (node (lf 10994736874783047434250) (lf 1062940778773078054) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003407855771) (lf 7748524324844804292664) (lf 138003407855771) (lf 138003407855771)) (lf 1139548161054703836) (lf 1117005970372755534)))) (node (node (node (node (lf 1204359) (lf 123151745089552) (lf 1204359) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 1098986069003329604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438441861148) (lf 909834881834975292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067553)) (node (node (lf 3154255887) (lf 7084369465202851627036) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119913) (lf 7748515293456293724172) (lf 66524279119913) (lf 66524279119913)) (lf 16040927463) (lf 3326259)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (node (lf 5839118407) (lf 8560280123490093989908) (lf 5839118407) (lf 5839118407)) (lf 1657386792662171752) (lf 3342691)) (node (node (lf 1237135) (lf 8855419057754612645974) (lf 1237135) (lf 1237135)) (node (lf 14161584277) (lf 7231925411090868355114) (lf 14161584277) (lf 14161584277)) (lf 8121131065) (lf 963877533110681628))) (node (node (node (lf 1613957) (lf 123151745384464) (lf 1613957) (lf 1613957)) (node (lf 64325524299827) (lf 1098993765584724050) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 1099005860212703292) (lf 778319) (lf 778319)) (lf 17248952513)) (node (node (lf 1204243) (lf 9298122869240100470812) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 8707854071681992327180) (lf 33539064487979) (lf 33539064487979)) (lf 136905372803303) (lf 3473729)) (node (node (lf 12550643867) (lf 119860592590926) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233316286277107722) (lf 1044932977064558628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7986913395) (lf 3342709)) (node (node (lf 15100813465) (lf 1044912086343999500) (lf 15100813465) (lf 15100813465)) (node (lf 118211661586583) (lf 8560172053591711318066) (lf 118211661586583) (lf 118211661586583)) (lf 8255135803) (lf 107214061273134))) (node (node (node (lf 10201645188) (lf 10201169944) (lf 10201645188) (lf 10201645188)) (node (lf 134702591025331) (lf 747674506507878412) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990885) (lf 8560199086184591867974) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 1220629) (lf 16643981352) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 7231925398996240449556) (lf 68723839311925) (lf 68723839311925)) (lf 16846250155) (lf 3244363)) (node (node (lf 85837127663781805736280076) (lf 138555109113976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928551661581) (lf 891820483057057828) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867061) (lf 3506559)) (node (node (lf 100617059360903) (lf 107758515421220) (lf 100617059360903) (lf 100617059360903)) (node (lf 1794139) (lf 945857082320977976) (lf 1794139) (lf 1794139)) (lf 68726792364093) (lf 1116999922454822970))) (node (node (node (lf 11476885643) (lf 864776894657396764) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 7305739392490930634764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852630117) (lf 3260709)) (node (node (lf 12147957909) (lf 98967723868206) (lf 12147957909) (lf 12147957909)) (node (lf 11806492703664705601568) (lf 909808493555843092) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 138554573168868) (lf 3473755)) (node (node (lf 270363) (lf 981902372551442508) (lf 270363) (lf 270363)) (node (lf 1966304) (lf 8117396146029278461990) (lf 1966304) (lf 1966304)) (lf 9298276040563618513076) (lf 878307490654584856)) (node (node (lf 1053944578863022218) (lf 1004410480989077554) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675162) (lf 9002902921859335503928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056863) (lf 1117010368419266646)))) (node (node (node (node (lf 1597579) (lf 14362001424) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 1044943972181205062) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890977949) (lf 909835981346619452) (lf 123709890977949) (lf 123709890977949)) (lf 8658034753)) (node (node (lf 5301985295) (lf 9150449837458353291292) (lf 5301985295) (lf 5301985295)) (node (lf 66524279021593) (lf 9002893890470824935436) (lf 66524279021593) (lf 66524279021593)) (lf 16040911047) (lf 3408183)) (node (node (lf 10268893333) (lf 138550948364346) (lf 10268893333) (lf 10268893333)) (node (lf 963883583311200390) (lf 828753594659684388) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192107241) (lf 3260781)) (node (node (lf 4362346525) (lf 9150593986731289870426) (lf 4362346525) (lf 4362346525)) (node (lf 16443482261) (lf 8707746001783609655338) (lf 16443482261) (lf 16443482261)) (lf 136905775554745) (lf 1135014318951071772))) (node (node (node (lf 1105927) (lf 1008923970718318608) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 1098999263142862940) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827023) (lf 7748542345840383574084) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 5570207763) (lf 9150593952646429409308) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 801722100888141844) (lf 138001260109979) (lf 138001260109979)) (lf 136355080093924) (lf 3178821)) (node (node (lf 12550627467) (lf 131955757547606) (lf 12550627467) (lf 12550627467)) (node (lf 1053962173398212802) (lf 891813885987192868) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7986896947) (lf 3424633)) (node (node (lf 352291) (lf 747678908379611156) (lf 352291) (lf 352291)) (node (lf 1108007568553853078) (lf 8117459203021131530290) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980598971) (lf 878304193998700596))) (node (node (node (lf 1245318) (lf 136349643374616) (lf 1245318) (lf 1245318)) (node (lf 134152768102548) (lf 909804095509135372) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990887) (lf 8560280153176907939914) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 10182836931263069331474) (lf 981883680853491752) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11658900736126696718364) (lf 8560090972305744085012) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 68727060930637) (lf 3359055)) (node (node (lf 121506572230805) (lf 981884780365316150) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920488879339913230) (lf 1098986069003108388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13724936101522781798452) (lf 107214061027344)) (node (node (lf 1035927981061849222) (lf 120952655151140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104576584825608357357895706) (lf 1098979471933276216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672121417788) (lf 119859854393420))) (node (node (node (lf 42333143932939) (lf 100066027552796) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737953558581) (lf 8560117989505461846028) (lf 35737953558581) (lf 35737953558581)) (lf 7852564517) (lf 3375401)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 1098959680723976212) (lf 565315) (lf 565315)) (lf 16175194347) (lf 3244381)) (node (node (lf 221207) (lf 1135024762163740748) (lf 221207) (lf 221207)) (node (lf 12470512451469747699730) (lf 891803990382575654) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16712130803) (lf 963859940656201752)) (node (node (lf 11745452175) (lf 990893079265796152) (lf 11745452175) (lf 11745452175)) (node (lf 53332555817037) (lf 9002920936257845018680) (lf 53332555817037) (lf 53332555817037)) (lf 974959) (lf 1135026965952036954))))))
set_option maxRecDepth 524288 in
private def p17575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ee17381fa866b0c0c19a426585ca09920e5c1bb039507360dd81cc8433070410c42f585c20bd2179c2e105e50dfe182837e86330c0418c437b860a0dea1bec30506f90f6e21983da87bf10cc1ef435d886e0d72333c6bd0ccd1aee35e86ba8d4b1af435246518d7a19420c3c711030d198e38886628dc71c4437146af8e221be2327c7110c9d1966388865880131abc004467b8d5e19ea324c6af0c911a5e35786968e071c1c38146478e0e191a376c7070dd91ca639587288dc31cac37046818e561a0234dc7410d351c8e3a587488deb1d2c37a46a98e961aa2389c7550e25190e3aa86428de71d5437946df8eaa1b7a353c7550d4d1a763aa869c8e2f1c8c39947018e461c02356c7230d591bfe39c86fe8daf1ce436b46458e721912228c74508a118ee3a2863a8dcf1d1437346038eb2180a38ac7570c051c4e3a9860288a31c4c228466f8e2e1142336c71508a1061e33681868cd719ac0c346678cde061a321c667030d002632180088c7718ec00442e3837611dc64842b985c60ae215dc2e305750f7621983dc876710d41d9435f886e0d7a199c30306650cde181833686630c0c1984381860a0e02280c2eb0a0118b6174862c99af10e466b4cd38386334a663c43d198d336e0e28cda999f0bac6674cbb835632ea661c4c9198532b62a98cac994f11ec64c431583660c5264dc04b193510ee1718ca6807b0c1c01e4061860e01821c4c43b0711081e177820686d710fc1b541f3838a07ca0fac1c503e90fce21d83f286830c2c1a0433f86160cfa13ac2ed04e909e6176827884f70bb413d42c385d60b0a0efc1c303bd076e0e181da83c3070c0f041f7838a07da110c1c7044108960e38224871b0c341c641d983860762191c30906450f0621e83c0877f10f41df43bd887a0ef2139c2ed04e509de17682768453071c1144223838e088a113c1c7044d0c861848320863b0c2418e431f86120c7a1a1c30b06850d161858344877310f41dc43bb887a0eea17dc2e905f5112621c844887f710ec1fd43f788760fda1fac43b07e90fe621d83f898df0c2c6374ce7854e339a557c1c5155d31f621e8c7c82eb071c0ba4ced80761b6a32bc7410cad19a6334818699d7117c2bb4cdd82163372350c7410d4133a609b816a8e6b195439a40a589d613b423540a1814a02840114ce785da1614084827699cb109c2244ce3890612fa332c6bd0cc914062df82c289ff140427f846a99c30bb408482728e7f1d0439f4521806a015a106c2030a420832558c34906ae2ac266fc30d060e0ea266ec43d18ea334c2c583be99b70c2c26c846a99b310e40db862b08910b1617582c499af06dc224468b8d5e1a2a66accd119a701240ef4cd1894a128430842178382085a667c5bf058932963148ca48c5b18b417d4ccd85d206d417d4ccb812e07ea163c2eb058d2ade09b8170955f136403d81f69557184c2ab85dc8a1b1434284846a953b06fc03281f095332aac54e8a9906922ada54ecaab155e0d1c54e4aaf869a2aae5578aab06a62a52664c60b0c0a16ba663c10b0779313e1a7834b189d33160158310998706fc03481f0862311e418846c58e0e1b12375c65301c119563838654853f11fc0dd86eb0dce1c8c3a286770e62072c14f855c9983117422f85ca98eb129c63a4cbf85d218e40dc82fa997b186417a4cbb886218842214cb988ee174c2734cb788f6131c0df8065193207bc65ac6830ce132ce04986270c2132c603481ee8d231d143484caf925e137c4a8456388d6158c2774cad81a60e32133c2e504cd1a363aa868c8cbb1c2c3a5865c812716ec2dc846a81230244006809283bb070c0ee4c75838631d2655c12d07bd0e262e0838907ed32a621881ad1952110c35c870f8e221c3a654c1ad05f1329e2db81310571329627f8610862b10e42148448807b00f418a41758aa6034c112417382e606240ba4ca388ea072a2d8c5bf0c2116b62d886070b59328631485e8993f1c7433a4c9d8ba20d642734c9b88b2114c1904c99837600a40e64c97898a138a64ac033011d324e0dd8c91849a0732647c2ff0621323626384e2991706bc094471d8e721c72644c24d190f174c2af46d38da61d1435f4c85829e021a641c123023e0662640c0bf01c531fe23f8251039931f62c78115077931ee182853b017e0e0263cc0e30ca719dc391865289d3138c1ad851106e513962ce85a10c21018601d831480bf0184005805e818b0c2c062444b89d2112c27240c589b201ec1a140c3818a030c0cc45f1887e143c1b545ef8bde18142f84c73838e096463946cf8e0e1b3a63bc7450da51a0e3a286828e33042c0cc463f8c7e1baa31ec63d0e311b6e24386848d2b18fc34a46c98c7a1b22349c6d70e721ba2342c307062919f629884bc8c83190436d464d8e8a19f227bc6930e721a1227ac72b0c99044e08781130045044627b845509e90436088810d004504160838105004531d602a81de85ef0b8417b4c73818e15241124c718316063c0b84c6f826a04e41a24c17982e2ff41ab8be2982f0d441a58bea974b0d5c60b4b2b826e04d45d24231831a06440b841c983760722116c22d18de08c45aa822f175908b65958243045a08fc59c42318462091c5964c6f965631ba5d2c0c70046119c1134b2b974a08dc1268b2a974b2d241198ba498df2cec5d0823b17bd) (ReplayFast.packedGroup 6 0x36460188d909bd306c417d4de78ade16b221fc02d04a210fa6f2c6e706fd095e12b82249bc70a8c09445478a8e0e326f0c5411b3d36d6019805c996b06ec3838cb50e551b3e36786789adf35bc0e540e1805a03826cfc1bf08de367a2aec53b0ab9007600e80fc9a87165449948a7914e100c4c4435d9a860d7202ec04900b9134626884f087b30f646da4ddf856e330a063c549018e0964113469589021a5221fc53b087e32026eec48b00c1376e1a58c8e9bb3118c1c64dd78a92089a39ac0e1087f1cd42af4439887210fc1b84cf182d2024235bc2f90aa333c435b40ef835a18942d9840105ae154407785dc9bab0f241e788ee995b0c346564dd384a2072a6e8c4cf067d34e6025831e885718ac2154d0d882202040ce861505b2343469c4d1d8c3216cc68e4d0180aa34026e7c62f0b5d16c631485b09b0f11c46c346ed8caa1bb407083cd06fd074e02181d29b8712746e14dcd8a560442354c6a90571372e24d832098f331e46534dc983ea11740ee4dc789b20d12274c4c506a213a419a4dc580ce0d44041433580ce131419a4dc384d2077a6cdcd9b06f90cd61a883348dd71bac6534dc180f201ec16343c18b1e0f026dfc45508a60d841908dbd802a0d0a34ac03103991a1e01682b7017a07c434386830d2a19c410c844d039936ee6588c8e9b73012c2214db7833e34e26dac0c10a820e026d9c8fd11fe0b2c43e4db1859a23fa6d7c61f05f136b616c891e9b5719340e94da9802a023a6d3c1450121046e05f811a9b4b10d41bf4c878a76321a397c4df0e5d368e007801d0119327e26387548c77327c271407f80fe18ea6d0c4630aed31be63784b49b3f131c2284d9d88ba0d0a6cdc63f0d99366631283ff05c1365e21b809f030d35d605e82391ae93656243803c9b2700540464d91991e35ac3634d379a6e05521b7c53106dd363e03386790c8e021a6c6c04b0645362e29381109b1312346c04d878b2a15726c2c2d3122d034e06985530451360e26784ee9b0300dc3424d7f85120a1c07087350ab935f603280869af70adc6bcc4c71539191632286749aef16544864d7581c2194c35e4d73805a038432981ca9ae31504060837e8237046c0704d6f8e2e19da36dc0370db50ba617782e9041535b623f853d0e6f157439b8d6b8cf607326b4c39f0891359e17682ef1acb01240ec455185ae1cca2a6c5510a99358e24680609ac306dc08584490c0e0efa694c09f1a511c2e38585d89abf1c3c35781d502ee0f7a6aec1410b920fda67ac429133718c4672427799ea0be2095c12b0b6a0ae210ec61708020752086c10d0046087413b486f90de303c2cb8c6c90df16542cc8c1290cf266c43783c910cd266e1e583d51335216e4a783d510b5356e6ad894b0806224a6adc401081e222a434c3d110d10f0608a83c090d30f3c1e1886898c304cc0b54c4195321d24620835718c1033606880cd0331356626f89569aaf0e0c1dc4d5581f605aa17ac1a505ae186414882f49a8f0bac09b81988cd7040c6a344c3833a18540408d228983130422984c281eb03ac07a8022816319ac0584d538066022a6a8c3830779347e0d08d1e8bbf16cc2ef443b8d4e10ea6a7c115077d353608583be8e171c2c0ea4d4b826e05ba6a4c1830165351e2be82669a8b005c07e4d438cce1b9236fc6df0165350633281569a7f00d4651802280af328c02b43b18d5e04b42d9818707620f7269ec109025134ee1518cbe9a730bdc0ab8d378cc61ae2691c4df1a4534d60998135004534ce25885170ca202d2335c4f50cd534c62588cc49a5f181c30585ec8e4319243904d2d8b0e1842695c32f1a5313f41ae454d8a9a1842637c63d0ce519b6637836a8c8319043364d278096016267cc62b19f13496315874a9a47025c27d872e9a0b0b646824d218c1a081a68fc40f0c2e075268ac2d91a291c6621e87189a3b0bdc2ef80ef8e461aca073c0ef01ce008a654c1ad195134360c08d0c9a3719ec36345b78b6e0cbc1ef4d19821a09e268bc09f06bd34560cf840f1951344e2e483fa9a23042413b4d0f80720232686c2f719ea02c2332c6650ea132f60ab8cbd0161342e08482789a1301240ee4d07893a0772682c61905ed340e09c83f89a03129c1914cff825a10242d983de99fb11ec6538c9f09cd33ee0d780f102d914760a085c907f1145e28e85f50a2d33de0cf8cf699f306e43a54cf78c460bda67ac64f0d7110ae2158ce4995318946544cf3890a12fa678c7290a3533be2de83f899cb06cc22446598cb21ae266ecca300b53356214816c8e5b0754387872c9997194405946df8dbe192a662c0b30ca2146a65ec4f50cc132c631f86c2995716cc1ee470b8e461c2a654c2f7194b1ae438781d4994701140238198993b061c38a472f81621464328c6510e5d324e019808b1923005402b4c898b661c4215dc1ed057531fe0698553044d313e2ee84770bbd158e24485629657070c66e47598386335214fc247053d1d5e23f8c888eab11dc64e42e185c232a23a9c1c716551d2e21c8ce48e930d44627474586ae33123a0c5bb19491ce61738cca8e670b8465e431185fe0c42395c4c919611c462198caa8e0f00b463f46f988fe324a35ec1bb1945110e019805a85f30b8417c41f1837e07c20f7c1bf03dd0ce6181833883ab10c422141bd837a07520e9c1bd03a5)) (q (ReplayFast.packedGroup 6 0x39a60c883fa9a27050468945c18b8217142354e6787062602732c67b1c0513261c18972867310dc219806909920ce232fcdc70cbe3962731c62f1ca939860388c94996332c43384e5f80e2023a199c43708660cca72ec39313650dee29d8433086a0dea72cc43308623962658c53b086610d46584e5b80e2008a658c6e706f50c4621984350a7632c41884e598ba2104a658ccb106f5371e21b8433098a0cc2199c06706652b160a7841486fb10cc21a80bf06f91986199865f98ee1bf2064c0c900450cde26283368caf0d8425344e18c62335a072c5d308ee138204fc09f01c912e617685850c2112de03d8dc6894f01542534159897212dc235411d958a094411d8ad6815b068c06c808102b2197c330865709ea04740c180ac894f129c19043bf8b160efa562cac5047a2cba39bc45d08aa12fa2a7c47f0e6d152e2a7854b0c211cf639e8aaa8a8b15142a186108aff16042bf846a9caf0ab42604d0b854e342a72ac5830b4d09de0d482770165394e19e836a9ca3160c0dc82af0216353409480350d690ede1db80530645393e2c183be9b63128c3084d21892e12ea470c4ad11c11f66690827a8a8f0eac2a383a485ef06a417b41fb8c361f62072c4fd1a5203940fd48fd91fa36c448746b58096016a34fc4d5067d05e60bc81770d3d05fe35a86b10d421a9c0bf82669c9b10b42f7468f897212dc04940e58dc61a3a06fc0e50006037a725c49b097938fe05f80bd176538662588516887f11fc21f4c8788ee321a239c48108e50a361468e188e9706dc3a54d1789fa345a701c47b0e89340e2de8d02870b161c1c242798b1e09e26bfc4a71c05258613f8d7e876310cc1d8435d886e0d72376c0bf0dd9257671f896112ba25aa4b0c285053625824aec28b12b92c960f381e9164926165bd81e51691229e45389849c932ddc60481e516852006490880111092e165c28b5303ca30d215ec077057a033c0a14df5809637d232cc65905e537560248dd49c8f063c1fb4e458dfe1b02721c07907da050a5bec72d029a2972566cb7d1696079460d4a5d958a2b340f28b048e5b29ac52e81e51535128625081da8a33188439685189c83232c46b8289118d38fe47588e70512239271ec29b05162442239c47908e62daa712c47508f612046284dd5894207722afc53d0abd33de29d855e91e73754479491988f6072a2a8c6230aa233da42bc93307a6215a400c2cb12311f66256851a8eef1f64400829d0eed333e1e8885e8a0314047128cce9c770f3c42d4e398b6604b420483dc8fb31f643c64e3789a60d8c19f469f8d3e37ea54ccdfb02ff05fc15c4749953231043a4835906aa3112354c0fb02e51a7e354869e9c6b106c6f64e3383161122433cd4110cd199616d86648bd310742f44e0f8086383a718c03300b120063bb82890ee91f663ec82870fa11e2e40083d10f1538be1a58b0690d31524112486790d2219a6a0c7af1a8138b67168e2f100538b61e78e2c916b0f0c45a4e2f87861fda716c3c90fe510462088409130138ae26983429c5301b403581989c4f002c00680aa91e723cc1e188f0920f01dc0cc47c9861a0c1c1d146658b66102409686648eef1ddc14687c88ec31d84146875a9103240c19789068ccb05543328aaa85930b2443e82cb11f90b2616a82c9110134ae1618d2b0589389609f81f49c4700e407e4c2d8386071c13a4c1d911e0b644aa4a8f985a2a3c60e494185b6220a3d7c30d06120ee23d6c7ad0f5e11aa49ec93d129e0f0c4a0493d879e0f2449e4e21895a12cc46a4d4182260efa1c2c385198d20360d0880c994b18243068d4085eb18940d2840b194a0bd2681c4251a0519760d180d90102197270fc11504f5197616d865c9c3b182430685a69c2f0a942d44df19be2385c5b6823d04a22cda70dc18907ed38660808dfa8e7b1c8c39e4e179be22b1a70ac031191d384e1e5894094f3305c5408a75069229e2708c5d70ba63032707c495063138361a4831084f3045413c4e0b8062072a6d5cdab0ce1074e24a81d29c13318c55c834b18a1381e0cf82d90e6535062b685a68d671bd435946458052000432281c88bbf04b46a085de82b7036408e415982b205dc0ad4e0584a2364232ec40f1a3e19740ad4b6580a2077a531cb5d14c60d2c5b24e0380aa0772137c05104dd38061e9894c9b27002c6c94dff8522232a137c26f03bd32460068c909bb7243c26f8900819b030c07e408988520dd2042c0cd0719000604480010109365e0258dca923f365c16b82c9123d365e48b82d112512a165448349150935d66ba8b5906a229726bac3570692297a547c34b151d319e037808e957b3154633834b1579359e0258320800f038c00380869a5701dc0fa4c79805231e2375c0290dd51a1e11a8686990f093c6434d05805a35d23accd670eb11d1601481c88b6f00ac6ed45b185d616c2173c2e71b2d0b4e04f8d2a826304c42db412b85a604aa395c19f1a090bfe17f8744837f06fc395470783761c1a6c8c4811b2137f603284c703dd353e1f083448933163c6a74497892e12643084dfb8af6099a6fcc13907ed37de0c7818b02d937d624f83209be7013c0cc4df19be22f441288ade9be308ec11c8b1a8f031534113477f8efe1e042354255842a0952170c62505c137be04c84f906bd37b60dc8639089137ae03c83e90689) (ReplayFast.packedGroup 6 0xc424083471b760f623bbc52b042113de2408e0a84eb161413a42b781820adc10c84f7198516de63b86bf0b6d1d7607b83a88ea708fc34a46a985f61dda316ccd909c215da30dc4c50692138a1eec01f0026023a0e7c7110be6073a1d7c3af07b913e63cc87ff0f3d0dd656a8ae082f7186c0bd423189ea1c340ea417b813213e42578cc4811305ec3c887a504622d74104808884e309c40ef417b8f4a0dd40bd44f186120c3421a84370efa2dec3f5417b8eba05ec04087a682f72d743d480990f6a067410487b109f205ec3d343758f4a08c4104842706e908c63d28307061a2ec427882310ad20e8a118c307061a08c4234c0f1074908c600f8013011e13c431681b10036007c2328013046205cc63881710d522adc3a982b303ee1f641388469003e004c1848ded10cd2eb62338459060e0c341d28bad074513c61048013003e023c22c8465060e0c2c2788bae8c5b06c43164bb18f4a007c009808b17611ffe3ff8804977b00841838013061a0e941d1856f01f92ed630283f28fff100c3ff4bb3855632fa5d8cbb108b2119410484f297630c1c1858baf8e921e9a3ccc7990812103c3fd47998f3610043cc4bad81f615da5cbc309061a2dee08583ba96bf160c3d7437596ba0dd23a5c62b0e951f262b487c896bb143c184830b01520daa5acc307061631043f045f1815217c25a9c2a71a792ce60d78d4694c735d45314abf891213ca11bcafd16a6094461c4235846a09345704235846a2b2411b8abe846b08d41278b38952b0db46b3458f8946163c6c64a5f952a297c0158b58952b00a40188a94899b128c2c18d8c823b140c6fa407f823a01fa265c4cb099a184242bc857125d2cde22a8da0965f183430485ae88e738942398b5d08de2d6a56bce0110b9020e033808293ef2b1c40ac235166d204e2ca8b7a82332d142ca8b4881c3205414488128173046405c80e090a3179c6f441dd8216160c1de41cf8342100c0ea417f8b1e387a03fc85116bd00f61ab803d06b22ed40e7807f06a22ec40bf844706c20dc20e7c03d06ae0d445d881cf00f20ba44fb800d19b9073e01e835706b22ed41a88bb1039e0d0420d8370839f00f41ab835117620d845d7832900fd05fe1948bae80ff0d5c01e8359176a0d445d88bb700fe2b5c0e78b6f093a14c425e8455175a2cbc38386710d061b9c0ee83451a9e0f5c71f817f176507761a88357007a2ec400a807b03ba2e5c1f3c1f91bf90dbe26a83e70689073e01e835706a22ec40e783651779073e01e835700fe2b5c1ac8bb506a22ec41b78baf092a010c5de835b039e2e5c26c807b096e353c1eb8e3f17660eb46cd831883db01ec26c81f4839f0d5c01e8bb70a620d5c01e8bbd06a22ec41b181cf03da081c1074bbd86e600f41ab8531176d0dbe01e8357176e0ba44fb8359176a0d445d883611b960054029834107d20664223836e977701d41b2834080ff0d5c01e807f176d2b6e1f3869e8cfb14c4260407f86ae00f417489f706b22ed41a88bb1006a2b6c33e845500fd2b6e01e835706a22ec417489f706b22ed422e807f9bd614c41bb844719b900f61ac807f15b600f436d8ade807b00f41ce8487179d2b6e194807f06a20d6456d845b15b20e745df4adb978a0e7456d445b9b7e0d84342800b001a3674190407f80fe0e2e00a800d00b5060e246868480ff01fc06ac4551b0101fe6c08351091a121c03f8bc917a236fc685407f890e0d441ac807f03060e3c5e7832901a9060e2438bc3179636fc5dd40d5978a36fc5df407f860e0c4c22d80d5004600fc243835100fe2ccc6df8d0480ff02fc1828027037609443838c7900fe19c206ac487091a114c013835106b20e2c06a8bc316662f1c5e4853b0305035600b80b701ae0d141eb80d5021e0c8c6828bbd17a2342e1948bc09a0b2cdc1948b30977b1c1c33886e702fe2f2c5ddc32917790e2e1c7838b068a2f12375c2510dd52eb6242848717752b5611d824d04a22b52570cae10472092c5d64ae195fe08cc5704cf78b0a342a2efc4090bbd33363198ccc953335ec11986830ce2329a483c45f08ae12fa21ec43d1a591cbe2a6822882f7185439740c98756353c1d440b5806a0322057c0af02f602d236fc619025a10246db42d181321b7c6f740dd85a203722e0c6330b8107ce0f98073120d1dee2c285ae8ef31dec3bc802290a304745dd82391611205e240847517d11cee6ac89528e67119422c84ee8d33114c1914279893235fc13c45db83ca34122a7c3611b2d0fbe013814d010d0ae623d863b1c050a3626384e685071c846be426580de3252130c47f1ade33da129c4830a4e13c20c1c2510b2a153a0bfc53b070104f6104837281ab04f406a41799b560722097c3ef07d60e9206ec283042a15ec2da86130aae2a6434c873b0e8e0954129859b0bb611bc0bc86ab02560ae409784b3005a072433c865507aa03720bcc5570b6a184c10a828315321d1c2ee83fd0af61cec2cd869904aa094c06b817f02f21ccc325822b04c2164c3508265051a37ec0f2818301fe0f3c40b8ded05622144739c1b70251205e059881682f30a0c10a817895331a743538a989ce3160c1dc45658ada15942354e5b8066396a737c075068537a624484ee8b830a946f443f98b8211ac19d83f89cdb10d445045c9828217241624ccd855e3332735c49b1b19))) (q (q (ReplayFast.packedGroup 6 0x65c1b5818f0c160fec35482e501fe2e5c5af83c101de0ff4098809b0f061df43ad819d0011026e3d58309061a0eec07781310d520b9407f8b9716be0f041fe819b01360024184830d0776063c18587af0c160fec5af83d50ff90026183830b065e297c004409b86121ebc306830b061a0eec0cb836b16be0f543f74009825a10cc17e80090dee1bec37086bb0cce34a404c875f0eda1d843a84009825a070438883db0bfa03046b8835d0dde026c04e8008826305dc18487af0c1a0c2c18683bb032e0dac0c7860b07f61aa41728579172e2d7c1fe81310f0e1dbc3c687830efa13c430e842d065e1e3c2d98d5f0d721c5427e8771011206b414482f882630c2418683bb031e1ebc30586a9042604c41e9879b034e1f1410a82c50fa9069e0c5818f1aa904c618487af0c1a0c2c18683bb032e0dac0c7860b07f62d7c1fe88030f3a1ff43f781a70e121bcc09882c50fad073e5af81cf07a20f5440141cf972e2d7c3c383cf0f1905de5cb8b5f0eea10a43ce40ef82ee0b9c0e78797085238b43ee84290fe610b43fc846708b211941838461061a1e643e180ef075203c43bf82f508ce008400d830708c20c2c04487a50f7217043e6822503c21e840e88b6f16e20d2c53240ef88521fcc3fc846708b2119423083af073e15543cc87c308461fc40d78ccd16a61e943e682d701dd073e17381cf043a1e5421687e8843b0b9c38781cf087608742bb879b0dea0f143ce457785ce1c3c0e7843b043a173408b80f10f26337c3f3856f0dc61f0221dc0210036007c00987e1078e1de210ec3fd043a1e6c1e2879d199a32a43d2421d87fa06bc21180f10fc21f7c66f816b0c2e16cc2aa81370bba1f4c21d8746839f0b9c38781cf0f221d743c9821d078e119c22c87730f1a201c07881af19be05ac2bb818f026e04a43b387d68ee71d7417381cf0f221e6437187730f8e03c40d78ccd02d61e9409b82cd0f7d1b8e3cc846700421b8c11285c10f4a0b5c3c780f1035e2d4a371c7a90dc609341cf87b08f3303ec2b78cde8f27119c22c8593079a0f143c3880501e206bc0b58cdf031e04dc2bb81290faa1d9e15482cd0f491d76173842d0f211d36184830b061a1d32387c429084e1c3c1e5876e8e9b31741d68c588e1f1e7c3ca81cf0dea0f243ce46f5860e0c3466687a505ae1e4c350c56f0eb90b9e17383c90de90f7e1548cbe839f073c1ef834b0d411bd60bb87aa8d3b092c53142e782ee0c2c34e82e70fee109c20d87dd0ff21fc437a870f0fd60cbc54480810ecd1c3e5ae836d0f721d9c26187f48deb0b6c16c87c317661e92371c7a704961ea2173c6e30d3a05140bb842705ce1e9465f86f505b61ecc66682ab07961dca37ac4670042004c4038ccd05560a943c787c701fa08943da42e787960b9a371c69d02ee008400d801f0026073c1ef86a10696109c20d87e70fd21f7c37a8555073e15bc3e086e301b21de466681b70f4a2d4c3e580ef84fe03ba371c309061a1b8a37ac41b084e0514010830700260c341d486f50f4a32fc66682ab01f91bd60a287988dc72bd41d68af88d4730fc1d68c3a8d430c1c184830d18320eb460a469d843a05dc334c3c30f550f7e184830d150e0eb454543af87a21dfa173c2d905aa201c3c787c705a715bc07b82ad04bd061e21981870cd21c5437a83ae843b119c22c846508c21eb20e7c30906160c3460f83ad185105de1fe830906160c341e087af07762d7c5cb85790c0e182c30680ff031e062c0cb83fb06d61a8435482670d461a74358874d0f1a1ff43f781770f3a066c09682e70f7a02247038807084e1f9c401832f039d05de5af8309061a0eec0cb830b0f5e18341b587ef031e182c1fd87fd172e1e342bc80ff0d52099c34e86b10d461b8c357870f07fa069c4018427100e1f9c16985b3065e1ef41ef808902ee186417c41a7834e10b410e88068e9b0c2418683c116be2e5c3d786070776062c3508197061618341b5818f0c160fec23380210036007c009874d07a61e0c3be87bb0ede05ac6aa8779073e08943e887728f772e5c1e98309061a0eec0cb830b0f5e18341b5877d031e182c1fd87830af203fc35482670d3a1ac435181a1025a0b9c3a887708e9b1d343d7857906120c341e08b5f172e181c1dd818b0d4203fc35482670d3a1ac43518197061618341b5818f0c160fec3c387fb0fda1ffc3cd819b025a1d4417387ba8fff119c010830b02d635543f0839f044a1f143e8c32f17922ea41268b328e9b2e5c213874d0eeb10a41ea876e8e9b1ebc3038309061a0eec0c5857907822d7c5cb86a101fe1aa4133869d0d621a8c0c7830b0c160fec0cb860d0e9a0c24185836b0042006c00f80130ef21f7c3ed819b025a1d4417387b68e9b1ebc3038309061a0eec0c5857907822d7c5cb86a101fe1aa413386a30d5e065c185860d06d6063c30583fb07fa0f543c1878f0e9a1df23a8cdaf01111d361978c888d530c241868b9716be0f043ba83d50fa11a8613e86a8839f1c3c35781ce8cd7067c096815481df0ff407787d90e9a1d4435086bb0cd6381c3f984290f2d1f662d986190bb91ed63cf87f901b21e9a3d8c309061a2f341d68bc08f530c241868b35075a2cc23d3c309061a2b741d68ad880071cc40018de48f330ff4183830d0f2a1f7c3f483a9033e04b439580d71a6d06560ca861087b3) (ReplayFast.packedGroup 6 0x2a42124c24916a91ace2e0808e8d570f6c07146a9820a322a351cd4d1279001e01386550c8e001a350c47f005a374a089c1130775020e014808280eb01e403a85a48d3709341288af68d1f1534112466b8bae112a0fbc2c103ed05561758155028d198e15786330b550dd652c8b43029e2b02176c13f0276008a08fc039023e048c2e08663011a05742be40f3879e2422074c2ed0212038a050c0e901e6028211ec375047a2b0a334c141155d171619d85c51cd20daa333c5250906392a331c0110b8200e4073808c8cb7106c6a886070891190e0db862d821604a2311c4811c29187e05082068c2b07f40f6405180a2013407140f9822603e46fb419f8b0a385a0adc19f0522056a21cc1b119d1014e21c805280af10e402b40b5887202d2265c4390995184621c8b3883e710e40f945e188721cba2eec4390f01170e21c8d208b8310e4714454b8872152a2a2c4390a8916c621c8cdc897310e425c45a58872320a24bc439092d161e21c85b08a9b10e42a6457f8872351a1d7c439075d15f621c8ca28af310e43a0457788723342272c4390eb10d7e21c835e833310e427240c38872030a0a3c4390c21038e21c8198810b10e42a58084819b10e40ae80cc817702ec0a380e28acb14c472b45638092341a2afc1d1013d1436156805e8a13117c22b84bc8433150410c44ff8092370a27ec00b1a8903f601a80fc89f7169433e44f9824a017a11dc47f0476157a27bc4f70902346c70a440f806636a402d44038806103c4c344f1801636a2261c40b05c1029e05180a701e9116622c810f077512b62c185aa893f06bc67d80f101391196204846488d70e0c1dd4469864a2a92029c0531be508b6113822c847b2d5411e8b2c88cf0a8469e4465825a32ac3598e0688c3012c0d34459877212642c38224870302fc1c041fb883611240c58d508347068c66581fa8877127425e40b5893e36c2004c00901690fee004856487f3002472d43dd80120fe21edc0091a690f66004868e879b00242bf43b3801234620acc00902b10436004810c81cf002407340f5801203d21d8c0090a190ebe0048d3e814b002405243a3801213fa1afc00919650d76004856281270024049410580120412089c0090225008e0048022861b00242354275805a09d2185c35106ae2e22184caed03ca2b02183c5831b9d0bf653381e514fd06560c9819485f7164c71d42f98c2a348a15bc619056d0a9601486f88143002400880a0807b2ee401e8a7084eb08ec6b6425584aa296a0e3c1c703860a9413a42f78216393a17ac5690b590b9e04c827685cb2de460781e5168d0b162568550803302640f040118032004402d42b7859a0bda12ac1e51519087631b82fa842b03ec12e42138a12081a0f0c61f04ed073e0d98cd4838301c468741a7806e016a0c3c62504ed05de16b88a882af103c17041558012170c2e38158826306840cf819d105d04ae054820a811702a4157820a8043188c35b401f94fe0c9c53b401b8a560dda009cabd1562311c1a88a9e80130c24186800900261ebc1dd8607031611240e740138012007c1838013061a04c40ab866902ee13843cd83a3074a006c0c3855501ae1f1440282db004213e43fd85b30256198c3a785e109ba022c5ac412b825a05540ce876a804319a4004813102ee13840c3880502ae1e6c00d87c505b60c3418383a501ae0e8c2aa846700420c2c68987d5044e339c3e7821502561aac34d825505021e8a0bbc13102ee38b20c3c0090f9105de1868009060e0e9407b83a308ce1164316415782620024183830d08d104c6004815702621fcc0bb842b13362eb20bbc00902ae04c43f98ded0f4a1194230845908ce1dfc010830700260c2c186879707460e945de80fd0fee15cc12d8259053a1fe416c8bd317aa2e845ec8b3b07b22f5a098c00902622ef41e583c90f1904c60048177026210ac5d641778012266c1e5878682af119c22c846508c20f0c1d741318f0e0f34401410385b21b7a004c3dd001103fe2a082b681df06bc0b5809d831e04a204dc39f0b59022630c827680370c1c18686a08013006c004809b08b211942798009003614ac04d401b803600241e187e08037002400d80ef013a109c10983c907fa10a420d87950fce1f7c3f48ce70f961d8c08182e50b6604b40ce80890fb62d741b687b70fc613ec04b8615030d02260ce857d02060b942d9812d086a026418b83b10cce190c35c874f0de21b9432d83b31a2e0d7c06085410f6e17d404482d91c0e1f643358c4f02ae009c4b0409d801203fc09884270e66026e183830902ee026c0d38351013a0eb454941a7860e0c24185830d0d45026e1ab8349013505de184874d02ee0d2c1928aa682ef0c1c184830d18960eb461e413188ca0c1c184830b06da1d9418b842708361da4197809b18760d5c195874d04a6315a07fc0090e1e002423283070612020404d8427013a0eb4549834906562a9c1298aa4813b0c1c184830d15460c9454b401b86120c2c04e836d0852106c00d83cb0ede1e0c3be875b062e0cbc0408aa0813b10a4213841b0e66006c1e587890ede1e3c3c184df0e9a0cbc3be8b5d0ee2130c3ad401b8042006c00f801307961de204dc30906160c3455083ad155100263d58009172e008400d801f00261de45af83d50fcd002618487ab0f5e1834185830d0776)) (q (ReplayFast.packedGroup 6 0x59c359420584421a3a06ec8c911b2231c06e88d681eb100c6ad88a51182101445c407380e603d20c6c2050e1102860c68197014204a211fc23f0b8103360c980cc87f3364c1fc44038806104218dc50b06351a8e0ce8cbc85f71a8c17d40cd8312033215fc24f02a60544524429585b6236200ec00d0039093e5718bd9029e29ca124c0811199090e28780a9057d090612787c904820924561424184860904564424f852a1e1c5a4824f1581101e45f8407133d1f2e0d5880c87ff10341ff88bc8f93091411f824715fd1f1e3038e328a3330342ca8c0885170a6c14588288823104428c47738ee62d323e2c049034d0e1e63a85f1070d1eae1bc84648b87049427e8035024a01620b8c1b102e10886175822087f300446d183f88acf058c2b345199316101c4d044a18bc617942e143cd8bfa1462136c631079905ae0c8818d02d509ae135826d057f0afc0ca80e2870f35fc0ec84a1009a0daa18dc31b070d183e6f587aa82cb183c1de415f82ca057c07147c3892605e215fc0e3057e032a3e0c14d15691efe0ee8c7d05611eee30387ba8f7b04e41fa47bb8c1618343a840d181a2390a3dcc081015d1ede563824f16d91dce61181e516fd05d61d481750469183e305860d0c1e1d42067c0cf044910f61a5835718c50a4e4248081117d07de3b9829280ef01dc0fb4289851210f414d828511311ed6411808111191ece2cb859915751ec61058523040d1ebe4c483c912f10a4e46588d7052623123d6c8db11c621cc08188de863b0c7418f845d1b791d362c0874c8f570d9407145d59c22304c2ea8c0a8c77131c31d475d80d61d722e0c24d17d915c63d5857106aa0d5c605457195020d4c53e456781da05740298022861b159c2b8830c811b170404647ab97d62f9c1ac8a748c7711ec31d81cc8f5306dc1ce84488f4f213c1ea88d68edf1dbc72044b18962254a14cc383076a0a622bbc8d50aee23623d2c39b1bd91e8e69281108f43109c2f7421d836a08723becccd0421075e0eb820a81c3038440c47738ee61df447f479f892e0c322b0c50f0ac11e762988de68e9b160c19145618152081a2adc39d04bd11362b0844d0ab51b8e3a68a828aef137c46644a59a0231f463a83b9077612945b243d187a2253214ac6e31675032e06582268447088c14a85768f3714c410847999bb6242a3cbc5310b590fb61f683a68f1308e45d3423d8b46151411e4057806a05940af805685b311fc636417782ee256444a82d912b508f62e5870e846b08d411e417782ee25b416d889a82ef0b540bb477b8c322d423b1c18f0f111a56125869489e7114c67540cb819613ca3a3c6310ef51d063a08e1310bd1d061e483d510b10eae3a0874706a20d5c581429989a60cfa111c8ff10a60a6446240c987520eac06483e11bb1033e06780cb0ec6088a397c90d0966238214ac295051e2152269c4d30e5d1e5630c881516a115de6ff884e897312e42bb44bd897a2fa41928bf2897b0ca41958be086170c2c5354483897a120a3c9c3611b3a359a2c6c58d1a1112f622e845509791e4630586050b4d1e3e1d583a908360e323c6cad712a51e2e49888cd095e24ca30cc619049608cc56f4619975608e457d42e78c320b9a3c4c18b02d50556317815486bf13ac1af40bb804e02ea2e2c47b0519100e20684028a0f141c2e242578a92095a086cc2d02191e1e125824d15e10e8e00883a280e701cc03b85a48f0b0ea41d58423071903ce079890c81b3066c06c47838f061e14149877311d51e16473829712d51e0e46e877312b10ece61683b28e170f8465645a98f160f541e7878489e7033c07144ed8c5e16a221ec89f0516225a1d1c3a309e5029630b870a812713b431480a5012610f23a8c751028d1e0668189448ee3243c3b888fe8bd7247c47e45bf8b7e17aa3bfc957059a247216bc2d7128224a22f6c6290bd91df614b8773124d1de603c834083a3074447d4775879e249a2f5c5730bd51dce147829b12190b2e1658dac8ee30b6443e42d785ae0b5444942c385862cec59081e716a10b0e16181e903c62e0a3b7ce3d124e0a1448a42fb85f6333c42d42c396e607945ed4171802205c40b9803507b504ee163813b0d1e0b0a254cc6f0d790e1e2c584a8821f043c1c3476d96ea2cf40f28be88ed7079c0f48b228ed307a43b3c1e317290bf617e8a588ecb14146ea476385d6038a144c87910ea0a2443b425584aa29a2061c1050046030c0944761950a0d445d245eb8c5217aa3afc197031a04a2279c4db06190e1e1c383ba8907120c279475d80e20daa2a5c5450a960ea21e6c3cd0b4d036606c8664833f18cc0cf475b8c4e12e23accda31c4515de2bb81de88b305d422c4751887a162c186407f9be20cac03f446988d22a4c1948a9a88d30cac234474f8e9e2d5c1948b5a8e9f0cac1928b6086bf141400882ef09da0d7a2e3c5c706191d362ca8a7e8e8f38bc5884741949a294c1a48a4e8e6702d419045898b1a1624186472f89aa051a38ac39b0b591c3e2cf85a3028d1c2603980aa8de71bcc2cc8597186d1bee0d7816a8df31be460d832918291be6192832b18451bd61938bf48de72f7c2ca8bda84e3129413846f18c4e17aa372c16702c2038a371cbdf04a22b8a245c48b1b010d7e1e6835e8dc317942a246df824e04842e046bb824e048407146b784a2) (q (ReplayFast.packedGroup 6 0x5be01682e3186104ce23d843e800702f41ce89cd0006018422982211b19000e1bf847b017a0e740dd80fb098a0c0c585838f162a14ec1d680030ce2114424a87c5159d000e29d8afb05c6000c3ab40bd81f60d341a88ab5019a03ec1a68351156a0d2462680bd1ac631aa05ec555074e1f2407d834d162e10f41bf82510aaa00b41a48c4d06a22ad401d8a3908f602f45e785530266072c33c86770caa1c5c06f844d028a165c28c8c930242049c0464133834e017c3e28047008a364c0b781af0265137632a8da701bd10f607d834d0ba630ca1bfc0fb069a0dfc5b440bd817a14f439a437f81f60d245ad80fb06a229841c7839d07362b1c5b689e116ce360405f853b08a608846c68b61075a0dfc3738731190e2d42110c7b10076088207dc0fb155a0d6462f84dd087a0e7458780fb155a0d6462f84dd087a2d8c23d855d0736319421fc4790e0d03ee07d8c4306a6317c21f8c4319e22c3c08b8b63012205146158695049613f22b3c52306ed10fe07d8c4306a6317c51487b081f710fc58780cd823e148464980fb019910fe5b18091087e317c0a285671ac631922b3c5d104a21c1c33c86770caa1c5c06f83d5089910fe0a2839b071e319462d8c2b0ba610fc5b1455d871e316a23cc6770e2e19e401682510a761bb42ae40cd85d203321dec4790c35033e15480ce823f0ba408f42d58c560b520c6c0371a4d028e0518e52809b01340c641ad835a1f2a0bac22b02e90bae01c856682770bac09d42d58b7a17a215fc1b708361122124c18704922042127c2bf049e29f40a68aea834b0ef41dd84a30641056e0d282d50cb2056a2fdc61916b513c608e8b0906561f3a1eec3611acd0e261c483dc823b198c08e89d3163613c452a837706e61f5c1edc011006e012c34c8d2706d2042c0db871907b60232278cac9163611d42458b1d09e2380c338867518ee1c743dd87d689e32b2458d81e50f8a2b4208ec5fb00962c343e9848b023a2b243318b1b0bf6012456881e500962c34248803f08ea144458e84f114aa00a415c8179098e13140fc878e89e313c42fdc5fb161a069c3e9478f95a607b458945fb8cc62c6c230832b161104763ea8b090fa62c34025811d0d6a17ec3c747d58cc62c6c2458b1d0faa29541a88b1308b61f5e1948b0c8fab13c40d34221821608822fdc01106ae2c7429485fa8fa72c24331832716351f46038801100660fe43d881050dc917ee4e9835506962c645898dbf099e0d8456d85fa8f9f198c58d47cd84120a8c6b2478f80662952331c6630db62c22331c5310982142402f8777061e198c17b878f06ed198e29884c100be133433182108f77116c2748b128dbf14ac36f47b19c62324c02280470dc91e8e0b981868f0318bc2d5476b8f6208422eac5d517be2f642e88bdc8a3f2f945f3839117d91286215878085cf122417384a0826f03c409b82eb035e147c674454d8ed61db2135c54d04d51e7e12f8789848224323c3c1610a3d1d8618a86390c6a08423adc21d041d12e66648b2f09711d0649e874b0e811d463dd83b88dc305340c346df8ec20242314c6291929194e02484428c531b7c64844fd8ca6037a066c4fd008a002c06681630af917ee3a880b48bb30d145fd457f886a10cc4bb451f806616c2275ce45191d130e0148d8f0e8905660ac8790819f0a8c0da80ce87ff3924592816e823304642cc859716d90f6616a818686bf0ffc45342ef8c1a163c1b5426b84d6033a173c629090a178c275851f0dc21e7a147c57f0bf509e6224863506e5061e13c821110e20a3c13c888310160b9c4468187012e21ec3c48891110a0bbc13c888305ce223417083fd0f460f6444584c3112618a42de81470ad216041af8ca0851f09e444187c910960a3c43e82d3053622421ecc27911060b9c6cc888c85cf09e444187c91096202c3a5836d11260b9c44342798f92212c13c8ccd112109e63e4884b10e20f3c446874b1bda38d444983fd1116221430985b30792222413c888f09be386439287230bb2155c3c3427990e21f24425836d0412221c43d832f0abe21fc1518278833f1d6c1ec819e8f93045c02f47a38a460dcc2878523041d1e261e7888c8f0f0f7c43e46178c3a185c4ab477b899e2afa0e8c8f703a223120f8c4c703e107ee20d838303f611243058e1a890714942414777801e005c02d47718552017a055c04501551d86088870988560dda0dcc52b06ee1ddc0dc852b0f451ade26b81f48d67292c35b8a5a8d331a64342469b969e1a6c61741f38ec607cc3b1857e8ab330744924407952630ec1a88c3c87ff0ffc20342c9859215646d945fb819609ea2c6cd8512510fc6154820a866f17ec2cd419584e6163468840b5816a0c8a03cc36300f20fc40ca41c380ce0cda02ac1c300aa008a1f8c3f106890a06147828112211a3e1258d7285af0b5c3b8450b8f122d2a258c4b10a1518660f18b8a8963388425846118c3227dc3bd43e987d21de22e0c92f079e24ca21ec43d06a2310a2acc917059e220a22cc761151d064e6048aed029e29fa0b7c4591c91038e17480e2826718440b781930266032c150822888cb11c4232450b9c42235a16cc1cb12320b62232c5950ab111665b481e317210ffe22083ff114d08162918204852b0a5443844118c3e082a202c935110a2484232892c8807126422c42218122) (ReplayFast.packedGroup 6 0x283432c865b141e0d6450886610cee1c5c1f08433086208ec26f8663133a111418a88bb0102211a331c3e10b6d198638383931385196e014837b00b2093450246598cb2283c1bd865b0ddd196632c8a111cb21c1432dc67b054a281232cc601086605f40c285f708620f84264898106da20d44c18d3111d1046e08e860f06a210dc19a86d90e02396408d8a110c7e0dec50783510c5310cc2ee841b1259177621984350862399c4bc411b886e0cd436c863f06f631dc38d86dd0cf619241a884c508ee18040be81850bee046c2ee80831c0634c4271411b86a210dc19a86d90e02396431f837b14620e5c4e5811b140d186e21b84351c1d18661a88357141916f6033843708660d3c33085bc8c1f06e43078a150c3628841948a41090e186230dc1b90c1e118450a46198372183c6c08a148c1f06e408e847d065612845208a2d0bf70c942a78a208bd30d6472c45e193be17761c789dc899310dc2198435099225c219cc9f306722832268c347065626dc29284130c462692209c43308621afc3618c770e020ce426884128b8f054c50245bd886610c41a78ac489a3269c2e684d08b6f10dc2198431126e0db44a244a1869616dc19944958cf61c1220bc43308621282198c37115b611142a2411d823a291c1988667148a122c1958a1686630474523833109062912198ca23023a291c2458327142d0c6621984311289047608e89e683930d246e34151848a364208ec11d1376054450b8357141212541998a2f03920cac52241c98a9e0c945114151823a26ec014847b0db629140a88a2f08b6288c0e487c513e107262488437086a079402181c90d9e0c620a8c6db148a04744dd8437066a1b7433d87c51c0607944f8411d8662285c066811d141200b423d84330862092c0e686710cf21b9c381837d146e0e3c51f85d702a2105a198c3311cc228ba24ac6dd0cf61d4c34a8a0309f213c2198c033086e10cc21a84c506920cc436a86c90d6a110c511803f00920c6424a89f0834718042de81a312d116f62188967086a258c21989650c6a07ea0d1c43112ce10d44b1843312ca061441685bd10c2068c4b5863103f516f62198965086a258c2188967036e042c32d41618066058424e45b196020ca4582415f8022002c00a810702be1aa2240c01106d2012c24042e985d215322d7c3791c710b9e00882e685b31af416c42fd8b1a0bf22a6c76d0a9a17ea2d2c5af03c607a45c9458d8b4a078c0f48a6c85d3163417485a506ae16be5b581e7164d169653081e714ad1636172835705f90ba60f181e914da0d5c5c9422185d208820e5c2e9039515f617486ba87b70ba41ed457985d21f42173c2e905cd158e17487b080eb0ba403a428f85d20a3a2aec2e90ea112e617484b881b70ba406d40b585d202d2135c2e904d501ce174807284870ba412142eb85d20baa0afc2e902bd154e174860e8a970ba4372429985d20a6211ec2e90479032e17480ca80af0ba402b44d385d2134a049c2e90125030e17480c28a930ba42a5454585d21cca284c2e90e1d01461748050810b0ba4042405385d2014a265c2e9099513f617485e089db0ba42a2449d85d216c224bc2e90e310ec617485a4875f0ba424b42d385d20eba113c2e90af9087e174857883330ba40cc414785d2051a0ffc1ff1c4d08366a883831c8d05561698cf719ce055410685490b420ba43bb82270bba1d94284420d999a13f20aac21f199a0a9c2c2815509da08420aaccf7199a1614008820d02a9087e673821f19ee00442b68549093a0ec42b14549999a0a9c2c28dcf04211276174849d0b8e06620aac155042113f62c282a70f020842165c1870596163226ec4750f85120617481af0d5510fe2c18d50887b18d415f43ef86c20c721f6c2e9006e36041c585b108aa12341a28deb07d90dfe2f38d8a861308cc64c42ff86122bec17f86db15e50cde01d8e5e86130c241948af486130bfc2308af284d314c413442ff86562bec1928af50d6a00cc5258d9706b60c2457e854f15ee0cd463b86bf05fd08963bb82248613120c2458af306562bea13dc2e90c5109a602f877d098107ce2e98cfc83e3120401881c90cf21b1417f41cb892e16ba0b7c2070ac237d20b3c3091595046e1a8811a828b0f8425b411b898a019c65c872107dd03ee07d8151029e2a3207dc7c11865039635a86f881b705ac0f940bd92020b6c49a40b78b1e09ea046c5f3066d01a6134825680b311ec6b586ee804703ec1a4835100462a6c05e837f08f601641ce8a5080b301641cd8aba80b31c1c23c838f1565008e019800381f60d2400180bd06fe02346298023073e2c141258c1a804703ec1a4837f0006023462982e9017a11ec262801118ce2e740348c1b01ca05140b4816102ce2c142be802d0d0e01640e68bb7022e19c433c85490d0619540f880db056a02dc114802300d603a2072c47b05d2354c6c9806d00d6016408f86bb160a2fa401681cd0cf2195408d83911891023607d8349000602f41bf808d098a02445828251005a05142168c1b05c6174c33c86770cea195438b871d0852037c22680e507a632ba046ccf10179000e05e837f08f6000c1cd8a43007603341c787b1023a31a408b80bf02de304409381210f0e02320b7c2451ae6078c3e28b94800702f41bf8003071e04cc1288a3302de1ec433c811709b9))))) (q (q (q (ReplayFast.packedGroup 6 0x15740c5836108920dc211dc001005e10d421881b312f20d541958a3a836700bc21b843506da33940d941998ef600aa0a2c4890bca14a42774111800200bc1ab83551479020e193800080b3277c2de89da800300ac6c4802f00560444508805914261214298843b13d20004506834f04761b6436a87010d92186c505849b0976275c2d0859d010628540cc84cb04a500065088531005618040be81850bee00445028153023a28541ac81450bae1c1438086490cf61c7c000844b1a62380c4eb411d890a133c08e8d830b420d742f183ae80b304440178247142a28441948a0b00960a6450685bd00b2270a14cc4cf06c20f741f78371067e128c0fd820d8c0a0832123c111142200bc1ac82470e0205145024247805e10dc33b86d9066a28344eb8e0303ca27a432b83291415066621984310b9a171c20c41118056066450a85e7022206642958a14833300bc1238299071606641b18e2a83330e2c1b7829f141600ac0cc832914250666242852d03320ebc25f429f86c2012c19842998a2210dc5068619066a131463b871b0a62284c23784e2848f091c1b94083941a18640414247805e00ac21b8377048e0e7c20d8391138609bc507837d0dd21b5c19a8a0d06c22dec02f4083886e0cd463b871b0dba19ec324860102fa06142fb847b1c06020c6988c9684df10cc21a88af0afe020441e424788520dda0d9c8ab12e2020441c416d883e04e40d9816c84770d3c19941c18742282a0a2c4330862054c2eb841880b300d402d402f805600bc4d18059074226b202cc145038226d419589b7053e01620e4c3990055070601789a3023f0e7c01540d38a8203046d2402f805e034c4d8411d899e0b9c12940d381da034c4d6402f81da26b4017802b023626e408e89b506fe0cac4db411d805603b44d6802f023626e424484d081db36240154059805612142a789b1134a0d1c08d862313721494209402b8056103c0dc89b900b2047407689b3071e26d408f89b108b626bc19486db136d03b6015840f01da268c08e81b9137210cc63d86e70e62321c4d540ed805606e420789b900b2047407689b30a760e741bd89b50dce174439884651b2a26da076c39700b3016401581b9023a03b44d68a151422047c7308a0c823f0d3432f40ed84de004402c81b9023e28f40e489cb13be00c408d8a2700e207040ae816301da0b4a0e4c1b900b228f4017811b1cc2289a08fc26f037204740e4802f023e00cc192823a839309bc0dc811d039227444f2832b1482194c27c832513de280451081e3048e153c27b83471459072608e8299023e0cac37e803118ee072419289e313b6153c4ec426f80b200ac137829f8062269208fc47d023d0a661a98e5884df047423e802b037226e44da811f86a613ac72c4059823e024402c41cf80e201bc19c411f823a06e408f8a15140a174c2148433086225142128950823f01640198563039e0c9408f86b51431047e08f81b904de274408d8031137909be01981b9005e046c11dc6b51441073e1fc85790ec20d941b84059805606e44dc89ad00b2268c017811b1362034e19580d3136d051619289ae823707243698e0c80b300ac4d2802b00b23972069c3250a9e26ba02cc031005606e44dc811d06f6016412384f9135100ae08e860f08ee034c01583570622323c25086c30e0217a408d8a2514620cac51a8531028a106c1bb4145886e10cc4b9832506c2286a08dc0d3023a183c23b83570942046c0a281cf0726271a0e7c4c906c20e4c19289c4828b00ac23b8357191e1b0c38085e90d8e19ec4ef82a5140d046e08e860f01a600ac23b8357191e1b0c38085e90d8e19ec38389df0c1e034c1ab862881a7073c069860f023a0e3c1cb811b137a272c2f487050cf60a9417f411b823a183c08d80d3039e0e3c1cb823b028a116c50e83290db628ea0a2c60f0372047421a85d106b217a438287010cf61c7c3838c9f028a275211dc9db144e271c2f484950e0d073e069811b0c1e04740e78a2506f61bbc374867b0dfe17a4513839d138e1c1c4ed41cf81a6183c08e84350862116c18a81cf04de0dc419e829f12f20d6411d8a1d074e365414c423b886a10c4211823a853f0dc42838e7116f616a42ae8313022509be22d826f1aae181c0fd426f83720b5422d860f023a10dc21a826f12e2264c1ac84df0836264450e853105330ca451d426f886a0db413782991066211426f8840853318040be81850bee10d414c897f12f6174420d8d311462277c6588e028533020445b84df116509be20f81b31bf2181422441cf886610d449d845b086e10cc14c826f039e2dec43241cf8866116c14c829f00fa0db41c1839d07762dec0c788631012073c040884c87071804219817d030a17dc5188d6113be0dec43688090dde34c4732429f87fa0d646b0886284df0e0c29d837b07760ee40c586070b1611241ce83c1137a2714014829f0c36270413789be87830dec377867b0e0e276419486db13c50e0e1e08a1b0c360ee44f6858b19a50c5636886cd0cf618fc380837b0bd217845188707073a272214cc433086239c44cf8b7b07aa21aa11dc8b1010220fa0a2c5dd096e0b541c1897e81a7046c506860f023a275c32c83591422196c507814507c227cc33086710d0635e415a823b13ea034c656849906c20dc42228298847704744eb860f0236) (ReplayFast.packedGroup 6 0xb9423c86a082bb2d1c5a0835114b105566c0838f08da1b6c0a28b3f06522d120a2c02d04a2073423c8bef0652300a08ecc0b00d62d1a08dc48b023617542f7824104be243a08dc08f16921b6c60884750916304c1c78c07017e03fc08d8a830ac6045c3478bde82372d2460884751c0619c433a8c770e3a0474274811a81ff1f1407f411d8652304208dcbff08b62fda047c145011e0474572839b023613c20a2c11d0db62b9208ec145023a2bba0a2c145081e29220a2c35715c605542988145064a2b9a0a2c54f1c962ba424284c5028905561958aec828b2b04278824103e5023e047824f0f45023e0478ae5064a36e4573408f95d633b4576833715d2358c6ee84f115de0d342d68d42807700ec047411f9b02114c6c68221074d04762418aed09160cac572411b8aaa090412f855515da16b46bb41118272038a087c00b002a075c1d9409d8312027207fc39b01fe1da408340ff8736043c2cb80ff09160e74607838f02ce04cc601410f8aaa16b42aa82c3049a156c4864107930a304207fc1e5102503f60f38b2881f306d40848de281db00440858cc70252012c1c5800881cf398c3c240d386e20e2c3b08d528163087402f40a3855e017a041c60b0b0602d2037c04506d501b63d783c3079e25f2035c02d0d4219e432a86710dce09441308c7b0812320202cc365015500060008c9c80ab000405840538002180a028c0010e2500e64408900805f088c0fb802f02aa0a04465827f118d00c602881de805f231447f822303ee0a140aa88fa8057069418f402184d608d200ec01100b200cc01740018062017c010802b13fa000401c832b143e194c4f5801d01ae10d421884430cfa276408382f703c604a40db88ee8057008401c832b143e13ec01540398042000401580311ac6282a017c1051aa61d842408370803b0004015802f003a358c4e1401d800200740b18090803b00bc0418001003a004401c805502ba014c0734055805e00740008d0f00730004015806b00e201b4074849718e60e6401c80550736073c50780fd13e9015621b8433086a10c41fa88af131e20f44ca836d089237b44cb862b12de15fc6868998807300ac1cc8001086610d421881690ec21ef44ca401d800201f4015843302fa00e4038806d00de00740b481c907ea0e840e78a0d13e61b7434585b7125a105c410894b128e0be40df401d800201bc038802b073200741d0822b04b2283c50689f313ea03fc50240398056028c1d0802b073203b4507822b04b2096c4fa89fb0106000401c80c10a82034c3778697042e098c6d1805513d103b63ac80008147020c000801105d5020e01081c1005500be015802f073200844e280319b720002017c021000200bc4e2805900620cac4e740318042271424d854f1cd626f44e381dd0062046c67189d080b3012c718402f819a0002010c0010ca60c9400080ed13d2186c36586d7039e3252000c021064a0002010c0210146106c000805900420cac14f8a1f005e00ac088835706fe2882010c05900420004041832b064a273c2a789c4810700bc00080f906ae028c087836d0105043e0108001061e13241d24083805e000407c8357014601641b98361021e00bc00080f906ae028c6f681a3004210d42bf897b02da020c450410f9bda068c21981850bee358424c818b10c6257c41a828704ed03e602c80a3000200ac07c810f099e051408e8a3b064e28741b0831d03f6374208ec0a300560164267814519ca00040178433086a0d540a788a303162282087c0010656290207cc059000200ac2fd85270022047202cc02f021e03e408f833318ee1afc01080010c4601644de411f821e03e40108001005e10cc2188a27138e053c20a87010d86188c4ed410f8146106c0178001021e044605180010c0210dc219817d030a17dc4b9836d130620d41958cc4821f0d5c1a5802b145a0dfc1958a2a814700bc05184310f6a24ba041c02f0c02053c0a68a1d01061542051c02102e6108c18c4021821e0084051802b086a10c41cf839901f20fcc1fa860b031e35444bc410f8042028c015843308620e7c07c898081fb1a4c0694021805e10dc219876101fa008441d88ad010225ca010c021014600ac1cf8399176a0afa07ec0a3000200ac1b6810f073e0e6407c80fc821f00843b081b7005e00ac1cc826f198e181c6b44021814600040158433073e0e646f680f9021e0db40d180fd10c615fc4c18c7d00420a1c4af40fd886a14741f9818b0c0a03f44bd410f814600ac1cf80f9086e10d4087818b12e1043e051802b073e03e421b843312e503e6000802f06960d5451340a3823e0594088802b086610c41cc80a301f2043c0cc836107720eec305818f07ee26020ccc11f02ca04440158399014603e40878437086225d2010c60102fa0cac010410f886e10cc087836112e6062e0fd86070419043e1dc87c7077503e60008601086a03e46f6897b0afe258c6ae80fd0c0a18c46fc897d1cda200416240fd9bda10d44b1860119ca39b4400832b0aa103e621a843112f1028e08f8165022210d421880a312f218d40d940a3823e059408884370866028c1b6863503f625ca051c01100560e6408f8165022210dc219843112ea26041b1836101460cec5bd846b0aba043c07c857501f9059608f802b0912133c0a283990332149c008823b02ca)) (q (ReplayFast.packedGroup 6 0x25340c5872b0d721abc08184091a3a33fc1a8893081b304044aa8187015a249439586b90d5e045406c8953087e059206cc10112aa061c056892507a60a744a6806118fa1eac4a340ad830209f40c3810112aa056c48582db027e03644a98ded07fa2094056893081b3056c485813f020225540c380d9031701844a34181997e04fa0b2cc7d0b5e251a0adc13f197e0aac096413f822e04fc3c685830ade18cc15585aa827f25340c3810112aa242c412865d12610406080890b025a189c2b5813f124a0aac256413f85e20842096c3d512a504061e88187033633e4492882505220f6417986b902b6193c6a440ad999a02b442e40df81be24c2057c13f1201025e39d893280ab0154210818711a6236468f870d09ea20443dc88cc80ab2044217818711a2234c0d083fd119a09240c585f30bf2189430e86211196235c46a856900aa1c4405786f680ab04b419788cf0a060594463809700aa0404666884e812f025c0c0418b91a606841fe81d50e1a02be27a80ae83030824461416180921daa088c59911ad03ae15082ad055209f40788761035e24f41c28b2b0eee058411480eb0ec224f408581af0222208c4a889231236022415b82cd0b6a060404c80970d6224e447c86a705761582088c617079e249c41389570efe32a413b8401012a04444a44189881e0eaa0c2ca5d04962b320b0cd4b02c233a2087c5050c3d0436087810c82cf0d440b3417d88f632320b6c581039505a62d282e482b70a440ad4165838e067a0b1c1e509b901e6269807882ab04240ca4073838a01ca083c21b04e503f6083815503d203f20aec19d1a6505563b38b6c8293037c413413f81be206a099c36d0a562ae4011869f1b820d0208fc2490c721e9c66b82bf07fa236446b86131022061c468811f05b60f7c462411f825a06742ef86a30aee02641b688ce82330464023c635034e017c02387a91ce504662918461023236040d3837107161154023806f00da11ac1a241198db6029a041c0830b4d03ae2b98214819f2374473827f11c9027e1c485468083311462a8cb5173d00e616b8014804b005437c827b071606e400a87930d6a11645668473170a09540128c8f0d7e1b0463b871d007214441de8b4f17020794615403980be08441b98ccd06b61e2c19a8c2a802b00dc0c1801509f201041b8801500be049c01b876109161e840d38227008a1ddc3e2846100821b6c342837304f2115c2918533087a047c01080cf04ba1d840758d3b0412240c01c81d1013e23da075c0eb06521dca075c2490f59033e06782bd0821005636d8015014f36242d640158916029c1ce83a10bde010436d86f3072e00dc00881a7002a012c0248113058623b447a88f1062e309c61285d11841029e36d80370d0a123408e4041806e004409986db1b02115422b848d00be046407580a7076203dc09285ad0de62434020813f02820bb41a2806e8233017c6c0848d0db6047409980370232051609383ec823f360424686db09160e741c7811f05fd04ce6c0850f0a060d8c1b386090c1a122c01b8457091a121c02d805f002e011c2b38d4d19ae10a422382bf194a0e341ce8d9302520bfc08f878b02660fc43974133846e1acc1a8869a823f30d45a88c31026630da08ec25f0de616b43c4411b854e017a08cc05b00df012c03740ff927a03dc31640e185fe1e54195850a81bf02040c340bf8a2e19443dc40bb835a04c444e40b9896624ca035cb7d030d018620d818a80570da40154021845600841204053849609342784041845608b2003c0e10516206441882851055000e1418c8c800300040018a5900061b6c6b185ad02321e7a001c0010db6023c001839b01fe0e3c6c0811b0d4211b423c8a7b023e0512001c003000e358c1d340078006023c00087c50db60bf453e8a7b00d6362408d4003811e00041ca811b09161b6c3e28395005a11fc1288007008216b4001404184a200b417182c305b1000e128847f0f8a1b6c01b86750e3a01046048a7f0ba2319c5cd85c51cbe000a020c6730c7a19dc38b85951b0e113422785cd0ba20ffc25a8d591265001e1ca848b1502303c5bc82e500c2124c35e86730c7a21bc19484b517ea144464d83db06ed000604780bf072a046c08e825108fe0e3c03e87c50db6122c0aa87070ce219e433b86730c9a195438b863d0176001c0a78149032627fc5bb83ff0a32124c6c38275089a12d405c85390a6e173c289800100a6010435282670379001e32a800701be0d6408b8c09031a0ca45f8415584a2009c60782e518161af40a78679065219545fa80df022e063208ec0bf071e122c5a380bf023a0e5408d807d0db62d0c1ba85d1030e16b408c898d093e10ac42b411d89162d1c1c78359168502fe03e87c50db6122c04781651b02123408d80bf168a057422d8329167d02fe2458d8102c605a422d80bf180a0b940aa811c817f360422a835902aa02fc600416989162ff40998bf882c711b403e832d06a205740b18c0482cb36240b2416788f6130a05fc53b017e11dc12887070dd631e43388675022e053c63b86e70e3a32441c084e907ae17620b2c16502361f1436d808f0b5a059c6a18c0282cf16b46c08477060a14ec0998b4502322c7c3f2849306522cfc22d8c9b16820d6c2628641066905963e286db0916023c6028c0f1b12046c2388b4702c7) (ReplayFast.packedGroup 6 0x159c1b88dcf099a00c4026806b00de0dac039875e80d72abc09b8046809b16b46e78543199218bc0b6840f0a561d242b68cda8063373c2668cc90c5e05b42d6805f0032159c1b8852b002200c43af836b009a0e94035833b07f501ae6e785ad0a860c1c3bb838c809b373c26680190c5e159c1b8805f0ebe0dac023815f09721daa023c04707c23324317816d0b5a0044023850707f5011e17a842e8063004401884db07f500c6057836502c10066023805f036e1ddc2918531006232fc00c804d00d604240948035082101ae018853106da034c049805f010a1d8465f80070b5a01ac1cf809c80d732fc018853100be006402681b70eee0e2c00882d30ebe1daa003c0dd000d013602f81b7197e18d4024805b097200d404e875f01d21dba00cc05f036e0db400c8049009a07f402d81d901d200d404e401980be0db406281b701261ddc0698531006232fc00c80ed0e8e15bc434806b0e9e033c2a681e303d20c945c7406b8a56036c531806b065608bc01e40ed8a5603b43c180db05d20442076c22b00d62574670825908cd01ae3a78469005214ac28880db05d20cac2cc810300d502865c68c511772176c58340318126011c13484bc80331e5c33e805f0f2e00640db838b008e32fc0188093097a1dbc008852b08ce00d4086848f0b11024e02f81b706da2a5469c84a301d900c61b6804708ba359c25e836d00be06dc042852b197e082c069879700320284018845d1ace1d84023874f08d209240f480db01ee2572018c45d07d200c40494019997e00bc65f804706da034c02f838b003210f41a040198a5629e44958921103a0064499410b8416003c02f40f7821203dc73941038922124c5c340dd92ba0a24040846880d711d4254401780d6005c0d3406b8c5e01ac08182a7055a0812035c39b0db606e406e8103055a01ac3b082af007101ae08182ad02160e74157837100d606bc0d383ed00dd01ae21785c900d5042e36d839b1c39040e36d871482030ff44c68cef06bd037e2cf85a31c6e134c11e40a5879a029206ec7910de1036e0118e088183030410c40d1859239342f540b9837215c2057c521024600d4092801100ea0d9406140ab999a017a049c4d90425021631a8cd680d717ac00a4059809602d202ac7090ad214c4295842d0f223282018c20101d200c2010c1910cd9003e092800d801e155410482a905460abc13e800d121a231440d88f703a223ec25981eb0af619fc340868d0e861ce42fa859a801b003c006802105520abc3d2867d0a56184403580b880430a8c010400d801e0a8c00680218eee095a006c00f05520abc0108209054600342798cf301e618440ed8b3700220e2c35a893d05f6044c30583951a5603743a7832b03090086157893d001e0034085801107161ad46a08113077e183404983911a5d003e01082a9001a0a8c157800f01e61a1411a8457044900863b080910ec20aa400682090c6e0a8c15781b50f9a12740c8867d0a46008448688c503a202bc2598a6c801b082431b82a905460abc0da800b03b204940198037001a14ac007876106da19f42918e27004202aa007c17501e5003629582af0cfa06d415782a305520034104800b03b204940198037001e095c02a80db002201643a5830d06e20c6c3a0405980b206d415782a3055218dc0068209001607640928033006e003c12b805501b6148c042836d01e6184405c80df031102e605c88cc810b0aa415784f3001e0a8c12b803700660484092800b03b200340da8e27064215f40688ce9030e1d3c23486f9029a02145be81891b220cac30840d189da03442c88147025e172a068cb7b08d60e440b8814280b306d415782a305520034104800b03b204940198037001e095c02a80db020213cc29182af05460aa400682090016049401980370c6e01641ee857d1bd605c466b82fb074a182c09d80d0820300dc0198125001a002c104850100b215f46f5817101a20e9206dc45d08aa118c59b85bb0746087c2f6829f07222dec2c840558412036c0f686b703ea1cdc59b8cf90bda015407980250c2202e434e818881bf298c1258458815702bc48088f703a223ec48188c50e5a29bc1a4855e81531dc42e14085852a231203bc4d700ed01ae65f87611bda02442138e3500d608241b6811f071602ac29887610afa1f343bb838b0ef200940a183ab14c6092c48680af096604ca035c7611bda024431c84271c6a03e40da820f015204040428b2b0cfa081c25b83ab08b2298c12588c5015e1e64035832b1571021610780df01090406287813c8153083c3b080a917760eac22c8a63030e0184125814b121a2314481817b103502162a48207010a0ea459b84f30b22051c2e582c10af9037e1008203010a0ea42798cd281b305546b240d7879e22d2030c0d710ba01841e5893e81af035c4a98061079224fa06bc82501ae1d840c3874b12aa138420d894701be040c49282af197d035e108894d00c224fc1e28ccd12a502b611887b880c302b442e882501b225343b081870e9601844aa894701ae249406f810281af03644a68061128e02b442e874b12aa1d840c388250122037c728895301ae190c07c8b2b0552130446a890b05b6095206bc825033a035c07b8665121503662208376815b0f440568cf5025902b60c3819b0202255405689250ab20364489828702ae))) (q (q (ReplayFast.packedGroup 6 0x241a1834506da11ac010803100020464013858d01fa165c14980d707860204421402780be008401881830012235c12480dc804304940a2400d80be0034026400984f601ca002c6f5181d000e1348001000a2f8c0018a7500662cf440b8be9019a1ad40478be1005a00245ba804302c607e4039820e801303346da80211732002410580f91ac90026047802d03f206fc3418671039a092c5e94003800a00040dc8beb167a205c03e8029182e00240108b99000607e40138cb68007000c010c04903fa3724105875b1921002600280010372305c5f58be3098a2cf440b8b750a9a1d140b38811057219c40ce85110c9a31dc107833503f2074c1684005800a000400480211731000e0dc8beb1732131c59e8a750052205c1078511000605f431d871b0d062a741678bd2804300841078093041500860dc8beb098e398453a8065167a00a440b8be9037607e465b81ef04561a0c34586711c061534100802701720a7c5f08301092219bc29a803f030e01340108211087206c4065403f9cc202e414f8a7501022f84201881f075a1c2c5f24027898e01940fc81ef0d061c6c3448647010e0a3416d8bd28013000459e8e6114ea00a440b8be90c2a07b45ba854d03f22f4c249817900862f8414f8be70172054c02b4005800206e45f58b3d102e2fa45d180511cc229d40148009006a023c11c8ca70ce219e43268647004e2e6430a81ed16ea15340fc849302f2074c0028be1053e2f9c05c8c84804f2cf47308a7503722fac5d18a9917a500267308a75174606e45f58b3d102e2fa402a86710cf219d4341871d00ce00242a6861500ba2e641f380d88013018c03a86471cc229d40dd8009011e00fc5cc84c7004e01b201fce6114ea00a430a81ed16ea07e40bc803f00b501d634883050a8203046cf82b5155e2e62004c6911cc229d40dd800903f207b45cc84c700ea0c146f0407597ca0e645f6875500d900260148cb717321854557807b16ea0ad40bc80c1007e00245f2406797462cf41198bd280ab2e8c0dc8beb167a380c653854d0472012402e808f0246036403a8201016101460008ba3167a205c5f1805114ea09945cc805500fe00b4033405580aa19c203fc1cd0472019e066808e80ab00043418ddf17a5014600081b917d62f8c262830317462cf440b8be9037627e40148c1700ce01fc33886790cea31dc323871d066a01540438dc5192e139c04c85b3033a02cc28a851305a2192c02884910a7e114203fcb3d102e0c245e9406d97ce0a7c5f083010922114429e851e80c7124435a8be080af00040dc8beb0bae2cf4014881717d21d1432286790cee19d432386ad0e3a021c33580630a2a09dc16f82dd049608fc11982b5011e031c5d1400180ae1b6c05385ad0f8a00041ce80cd08c2017c1cb802b16f601b447982fd06b20ffa02bc48b00020e8436d87c50b5a21bc0b488d6804f0d64013405586a2070a013c14f004e35f2027c0111269012e30984af009617fc2fe873d0b35012e309851b0e4e1c9439f8723011900ee0db860509aa335c6f585531cde038a015c125003208440928cbe802315a40dc86f10b7216ec008809a8047008c02586f8804702d437c4017832e005a010c0f100ad006e00d85be802f013c015400d81e2003420786fb0a6204e40b581af18c204dc31780cf002e01543b085230a920dc4073859f01be0e442848cc706d633046c6400d81d6103c01080cf01e200340d78c6119d205ac3b1804b08c201c42c78023007631fc04e8761003603c403f890d118a12cc0688014807706bc3df84a50646117c14740238722375c25280b680431d841b8850301e2008c01d86fb01aa008201dc0230ec20dc4281875d0075008e078800d05621d841b8850301e206bc07286fb18c205ac09a802106d613540118b3709320322072c1090ec20dc406780f1001a04ac2a540cf81e2103c0b940bb826206b406780ba81bb1ecc37140d3829224ca046c08d1555033e0d4880e802300440ac40c3802209b2058c011018500260088008815f004408240a78742000204fc5b1064a0cac585409d813a02ac3cd409d9cd60ed404e849b076e365c260836d013e13fc11a80f2813f13042978071120e017c093817f0486042a04ec56500bd026e0558210812701a402f4073809a0242038c2b3001e0ac2034c00f0439008e295842d0bd90076151877710d1005600e8bdb037230d4011801518360d5c04d8093186e2d446c8861103e21ddc03480248047103c546401d81360bfc5a88245003a00546c88c1a803b005460d807306ae2a340118071003a1be2039c0151836026c13e8c350a56027c0398a8d013a0d2c61584cf10a2047204fc0151836026c17f815116a1027604d82ff01f61e8a04dc015006a0392049c2ff002a306c7028b50810b005407240738dbe30d2026c06b0716013402f80f10a5600042988073088602e453c829f097901ce02f80f10022002c354404d80be013410e802e80d7006401885c0809b00643ce805f035e03fa023c669096d00c629880a70062017c00c840f0ace0dc46e784cd01361d7c1b580ef008d00c602680351b9e161400c862f081e017c24f8cc902da16b4018856706e20044272805b00de15a41fd833b01ea0ffc466404d803218bc02f8cc902da16b41838371002202743bb856d013d00c6058805f0032) (ReplayFast.packedGroup 5 0x2e484802110a6006c00c88ff0c66008442989091036003400f8cbb0e1a1ca40d58011121e002c28b80a50956155472a83c71209008600c88ff199a03ca00fc0f312120044487840b1201006e1e9890c80330bc40014017814632fa009c0bd030d003e2138ded000500060008096801b0004030400b80021e62004c0010aed001e00084b0800b00041bb400384220006004852b071600340008037000e002c007800314f209a43c9801f06ae0012007c05f00d2001c00c8031001e1dd4491400f801a001c018800b001e0f3c31280190176061c413840d0159003e00380310032253c14d88d2801701ac003c05f0eee0e2c0068001006a00dc00383710026002c2e0862f011615f43c9807905ee167c064400b8026001c1b8805f001e00340008037006a002c3bb8017003618bc298811b0a1a020c1c382570ad205dc01280e11189006e00980070b81005e02f800f002624840068187000e0dc4281827d06d602540c8808b002e0b8468a83cf0201005e4c481e1106d004e004800d000200dc2958013006a0eac5318749000e0dc4281805f022e1ddc298853301b60ca4195802106d215f400b814107d60f9402c8c7d094a13f401e80a10bb60c2a00bc05f0012003400080370a56004c003837106d215f43a4850300160e2c3bb842f0286161c00d82ef0e9a01c2009c05f000e0dc41b2857d001e0034000800b0a66011c03c82710ed5001e02f8121001e0034000803700160e2c31a836d19ae14c400383e9007603141a0841d07c20b1c0d282cb0045001e2988007001a000401b852b0012036c194805f06da14c40068001004e15f40ff810b040200d400380090a5600dc1d581f9001214ac06d8a6300be18d466b836d065600846b38c9b002e11741c880c3002601042ca830b03ca235a013c009000e003400080370a5614c406d810b06da18d4005819106520cac01084a70a8a01dc0b74021801214ac2034007801a017c007892106da09f4003892b103a02640f08089009e034a003c00d04fa017c31a8cd70a62003c1b68121000200dc005800908d234e42a281a506f20f8c3a58404800314c402f806900521ad40008007005e12f2003c05b00be000401383710d6a00840168aaf005200c4024838b015e00240838007097900b602d804502c100a6013837100b60114010804900be15f400780470ed5009e02f800100561ad4004808508d21b8404f400180b60114024877700be060c0138209021e00041b88635003200ac3a582bf0afa00e415e825c8003009c35a80010be1009e02d800100420dc408580188043140c03740019b0211540c1805b0092017c1c580af0d6a)) (q (ReplayFast.packedGroup 2 0x1402f83df000500560158642801300140038761001e19f400480910492373455c4013802a0aa4054800b0c22007402987b6800f164c00340118aae012a005c00d118a002c00c88ff002e2434257801911fe002c3b080170cfa004440d80150026137c05f81868027002c3b0800f00250046005800f121d) (q (ReplayFast.packedGroup 1 0x40ae4007801a00143b081870012000c003800500be1d8433e80170016006400980148017002c14b863905b600441fe8cd68033003c1e48942802f) (ReplayFast.packedGroup 0 0xc05580071266001c00287610292001c46b80050ec2003c0068827030e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17575 : (runProg 6 (evenMask 217) (s17575,get4 s17575 0) p17575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h68 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4714,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1161 88),Z6487,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2351,Z7674,Z2351,Z2351⟩,(R u63 Z3244 63)⟩,⟨⟨Z262,(R (R Z5076 u22 22) u86 86),Z262,Z262⟩,⟨Z1396,Z6980,Z1396,Z1396⟩,(R u49 Z2551 49),Z3512⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5331 u22 22) u86 86) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2837 127),Z3746⟩,⟨⟨(R u15 Z732 15),(R Z5807 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2108 u42 42),(R Z7345 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3049 127),Z4100⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,Z6595,Z1282,Z1282⟩,⟨(R u106 Z2380 106),(R Z7701 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z340 79),(R Z5159 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1423,Z7001,Z1423,Z1423⟩,(R u113 Z2633 113),Z3575⟩,⟨⟨(R u68 Z599 68),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R Z1814 u100 100),(R (R Z7177 u82 82) u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u88 Z2892 88),Z3817⟩,⟨⟨(R u15 Z762 15),Z5865,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2182 106),(R Z7567 u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3108,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4891 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1300,Z6703,Z1300,Z1300⟩,⟨Z2454,Z7744,Z2454,Z2454⟩,Z3326⟩,⟨⟨(R u1 Z426 1),Z5189,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z7041 u82 82),Z1493,Z1493⟩,(R (R Z2698 u84 84) u100 100),Z3635⟩,⟨⟨(R u79 Z660 79),(R (R Z5406 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1919 u102 102),(R Z7230 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u49 Z2932 49),Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6123,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2241,Z7604,Z2241,Z2241⟩,(R u127 Z3162 127),(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u84 84) u100 100),(R Z5003 u102 102),(R (R (R (R u68 Z193 68) u72 72) u84 84) u100 100),(R (R (R (R u68 Z193 68) u72 72) u84 84) u100 100)⟩,⟨Z1341,(R Z6914 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z7813,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3455⟩,⟨⟨(R Z483 u42 42),(R Z5232 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7106,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2775 u22 22),Z3684⟩,⟨⟨Z706,(R Z5623 u102 102),Z706,Z706⟩,⟨(R u104 Z2004 104),(R Z7262 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R Z2991 u42 42),(R Z4000 u72 72)⟩,⟨⟨Z969,(R Z6222 u82 82),Z969,Z969⟩,⟨Z2326,Z7643,Z2326,Z2326⟩,Z3202,(R Z4608 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4746 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1217 88),(R Z6531 u94 94),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2358,Z7682,Z2358,Z2358⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z273 u22 22),(R (R Z5082 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1401,(R Z6984 u94 94),Z1401,Z1401⟩,(R u113 Z2572 113),Z3524⟩,⟨⟨(R u79 Z544 79),(R (R Z5336 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2847 127),Z3758⟩,⟨⟨(R u79 Z742 79),(R Z5812 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z2115 106),Z7354,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3057 127),Z4112⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4827 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1287,Z6618,Z1287,Z1287⟩,⟨(R u106 Z2387 106),(R Z7706 u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z346 79),(R Z5164 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1432,Z7010,Z1432,Z1432⟩,Z2645,Z3591⟩,⟨⟨(R Z614 u108 108),(R (R Z5372 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z7187 u82 82),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u104 Z2899 104),Z3829⟩,⟨⟨(R u15 Z766 15),Z6055,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7580 u94 94),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3119,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4899 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1304,Z6889,Z1304,Z1304⟩,⟨(R Z2503 u108 108),Z7756,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3380⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,(R Z7052 u82 82),Z1501,Z1501⟩,(R u49 Z2719 49),Z3644⟩,⟨⟨Z682,(R (R Z5410 u22 22) u86 86),Z682,Z682⟩,⟨Z1930,(R Z7237 u82 82),Z1930,Z1930⟩,(R u113 Z2947 113),Z3874⟩,⟨⟨(R Z887 u22 22),Z6147,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7611,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3166 127),Z4428⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5045,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R Z6921 u94 94),Z1369,Z1369⟩,⟨(R u113 Z2539 113),Z7841,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3462⟩,⟨⟨Z488,(R (R Z5280 u84 84) u102 102),Z488,Z488⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7110,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2779 u22 22),Z3701⟩,⟨⟨Z715,(R Z5722 u102 102),Z715,Z715⟩,⟨(R u104 Z2010 104),(R Z7287 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u106 Z3003 106),(R Z4032 u72 72)⟩,⟨⟨Z985,Z6255,Z985,Z985⟩,⟨Z2330,Z7649,Z2330,Z2330⟩,Z3224,(R Z4620 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4768 u22 22) u72 72) u84 84) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),Z6555,(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨Z2368,Z7686,Z2368,Z2368⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z5086 u22 22) u86 86),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1406,(R Z6991 u94 94),Z1406,Z1406⟩,(R u49 Z2597 49),Z3553⟩,⟨⟨(R u79 Z555 79),(R (R Z5341 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1737 u42 42),Z7150,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2859,Z3763⟩,⟨⟨(R u79 Z748 79),Z5825,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2168 106),Z7392,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3068,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4857 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,Z6659,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7720 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5179,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1442 u84 84),Z7015,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u36 Z2666 36),Z3614⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1892,(R Z7218 u82 82),Z1892,Z1892⟩,(R u104 (R u88 Z2904 88) 104),Z3842⟩,⟨⟨(R u79 Z787 79),Z6071,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z2193 44),Z7589,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R Z3123 u108 108),(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4926 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,Z6898,Z1308,Z1308⟩,⟨(R u49 Z2524 49),Z7766,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z7067,Z1507,Z1507⟩,(R u113 Z2733 113),Z3651⟩,⟨⟨Z690,(R (R Z5414 u22 22) u86 86),Z690,Z690⟩,⟨Z1934,(R (R Z7245 u82 82) u94 94),Z1934,Z1934⟩,(R u113 Z2956 113),Z3879⟩,⟨⟨Z922,Z6163,Z922,Z922⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7631,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3194,Z4464⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,Z6961,Z1376,Z1376⟩,(R u49 Z2543 49),Z3488⟩,⟨⟨(R u106 Z498 106),(R Z5301 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1606,Z7117,Z1606,Z1606⟩,(R Z2801 u86 86),Z3724⟩,⟨⟨(R Z721 u94 94),(R Z5790 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),Z7324,(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104)⟩,(R u106 Z3008 106),Z4064⟩,⟨⟨(R Z1048 u22 22),Z6291,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2341,Z7656,Z2341,Z2341⟩,(R Z3229 u94 94),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4782 u72 72) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1260,Z6571,Z1260,Z1260⟩,⟨Z2372,(R Z7691 u94 94),Z2372,Z2372⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z309 15),Z5125,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1411,Z6997,Z1411,Z1411⟩,(R u113 Z2622 113),Z3563⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1791,Z7169,Z1791,Z1791⟩,(R (R Z2883 u24 24) u40 40),Z3794⟩,⟨⟨(R u79 Z757 79),Z5856,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2172 106),Z7424,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u44 Z3091 44),Z4172⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4877 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1296,Z6690,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7732 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z408 1),Z5183,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,Z7034,Z1470,Z1470⟩,Z2684,Z3618⟩,⟨⟨(R u79 Z648 79),(R (R Z5393 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1897,(R Z7226 u82 82),Z1897,Z1897⟩,(R u49 Z2917 49),Z3854⟩,⟨⟨(R u79 Z794 79),Z6095,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2236 u108 108),Z7595,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3151 127),Z4348⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),(R (R Z4946 u22 22) u86 86),(R (R (R u68 Z189 68) u72 72) u100 100),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1324,(R Z6905 u82 82),Z1324,Z1324⟩,⟨(R u113 Z2528 113),Z7774,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3437⟩,⟨⟨Z471,(R (R (R Z5207 u22 22) u84 84) u86 86),Z471,Z471⟩,⟨Z1516,Z7098,Z1516,Z1516⟩,(R u113 Z2745 113),Z3666⟩,⟨⟨Z696,(R Z5533 u102 102),Z696,Z696⟩,⟨Z1944,(R Z7249 u82 82),Z1944,Z1944⟩,(R Z2986 u42 42),Z3886⟩,⟨⟨(R Z964 u84 84),(R Z6199 u82 82),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2300,(R Z7639 u94 94),Z2300,Z2300⟩,Z3198,Z4548⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5071 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,Z6974,Z1392,Z1392⟩,(R u49 Z2547 49),Z3495⟩,⟨⟨(R u106 Z503 106),(R (R Z5323 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1631 u24 24),(R Z7122 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2814 63),Z3739⟩,⟨⟨(R u15 Z727 15),(R Z5803 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2083,Z7341,Z2083,Z2083⟩,Z3018,(R Z4086 u102 102)⟩,⟨⟨Z1129,Z6453,Z1129,Z1129⟩,⟨Z2345,Z7661,Z2345,Z2345⟩,(R u63 Z3236 63),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1162 88),Z6491,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2352,Z7675,Z2352,Z2352⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z270 u22 22),(R (R Z5077 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1398,Z6981,Z1398,Z1398⟩,(R u113 Z2568 113),Z3517⟩,⟨⟨(R u15 Z531 15),(R (R Z5332 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7129,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2840 127),Z3747⟩,⟨⟨(R u15 Z735 15),(R Z5808 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z2110 106),(R Z7350 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3050 127),Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4795 u22 22) u72 72) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1283,Z6599,Z1283,Z1283⟩,⟨(R u106 Z2381 106),(R Z7702 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z341 79),(R Z5160 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1426,Z7003,Z1426,Z1426⟩,(R u113 Z2634 113),Z3578⟩,⟨⟨(R u68 Z602 68),(R (R Z5369 u22 22) u86 86),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1815 u100 100),(R Z7178 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u104 (R u88 Z2895 88) 104),Z3823⟩,⟨⟨(R u15 Z763 15),Z6031,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u106 Z2183 106) u108 108),Z7568,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3110,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4892 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1301,Z6706,Z1301,Z1301⟩,⟨(R Z2478 u40 40),Z7745,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3327⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1495 u94 94),(R (R Z7042 u82 82) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2699 u84 84) u100 100),Z3637⟩,⟨⟨Z669,(R (R Z5407 u22 22) u86 86),Z669,Z669⟩,⟨(R Z1920 u102 102),(R Z7234 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2940 113),Z3862⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6131,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7606,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3163 127),Z4400⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5024 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R Z6915 u82 82),Z1343,Z1343⟩,⟨(R u113 Z2534 113),Z7815,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨(R Z484 u42 42),(R Z5234 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7107 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2776 u22 22),Z3686⟩,⟨⟨Z708,(R Z5719 u102 102),Z708,Z708⟩,⟨(R u104 Z2006 104),(R Z7269 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2992,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z972,(R Z6223 u82 82),Z972,Z972⟩,⟨Z2327,Z7644,Z2327,Z2327⟩,Z3208,(R Z4612 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z6535,(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨Z2362,Z7683,Z2362,Z2362⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5083 u22 22) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1403,(R Z6986 u94 94),Z1403,Z1403⟩,(R u113 Z2573 113),Z3525⟩,⟨⟨(R u79 Z545 79),(R (R Z5337 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2849 127),Z3759⟩,⟨⟨(R u79 Z743 79),(R Z5813 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z2116 106),Z7359,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3061 127),Z4114⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4836 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1288,Z6619,Z1288,Z1288⟩,⟨Z2390,(R Z7709 u94 94),Z2390,Z2390⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z349 u72 72),Z5166,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1433,Z7012,Z1433,Z1433⟩,Z2647,Z3593⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z7215 u82 82),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u104 (R u88 Z2901 88) 104),Z3830⟩,⟨⟨(R u15 Z767 15),(R Z6059 u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z7585 u94 94),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R Z3120 u108 108),(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4905 u22 22) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1305,(R Z6890 u94 94),Z1305,Z1305⟩,⟨(R u49 Z2510 49),Z7757,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3392⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z7056,Z1503,Z1503⟩,(R u113 Z2727 113),Z3645⟩,⟨⟨Z683,(R (R Z5411 u22 22) u86 86),Z683,Z683⟩,⟨Z1931,(R (R Z7238 u82 82) u94 94),Z1931,Z1931⟩,(R u113 Z2952 113),Z3875⟩,⟨⟨Z888,Z6155,Z888,Z888⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7620,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3175,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5047,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z6922,Z1370,Z1370⟩,⟨(R u113 Z2540 113),Z7850,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3464⟩,⟨⟨(R u106 Z489 106),(R (R Z5283 u84 84) u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7114,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2781,Z3703⟩,⟨⟨(R Z718 u94 94),(R Z5723 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2029,(R Z7290 u82 82),Z2029,Z2029⟩,Z3004,(R Z4036 u72 72)⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z6259,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2331,Z7650,Z2331,Z2331⟩,(R Z3225 u94 94),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4771 u72 72) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z6559,Z1235,Z1235⟩,⟨(R Z2369 u42 42),Z7687,(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z5087 u22 22) u86 86),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1407,Z6992,Z1407,Z1407⟩,(R u49 Z2598 49),Z3557⟩,⟨⟨(R u79 Z556 79),(R (R Z5349 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1758 106),Z7151,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2860,Z3765⟩,⟨⟨(R u79 Z749 79),Z5827,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2169 106),Z7395,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3071,Z4136⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4870 u72 72) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1293,Z6662,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7727 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z5180,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R Z1444 u84 84),Z7024,(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u36 Z2667 36),Z3615⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1893,(R Z7219 u82 82),Z1893,Z1893⟩,(R u104 (R u88 Z2905 88) 104),Z3847⟩,⟨⟨(R u79 Z788 79),Z6079,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2215,Z7591,Z2215,Z2215⟩,(R u63 Z3127 63),(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4938 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1310,Z6899,Z1310,Z1310⟩,⟨(R u113 Z2525 113),Z7767,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z7081,Z1510,Z1510⟩,(R u113 Z2738 113),Z3661⟩,⟨⟨Z691,(R (R Z5415 u22 22) u86 86),Z691,Z691⟩,⟨Z1941,(R (R Z7246 u82 82) u94 94),Z1941,Z1941⟩,(R u113 Z2958 113),Z3880⟩,⟨⟨Z940,Z6166,Z940,Z940⟩,⟨(R u44 Z2261 44),(R Z7633 u94 94),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3195,(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5059 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R Z6971 u94 94),Z1388,Z1388⟩,(R u49 Z2544 49),Z3489⟩,⟨⟨Z499,(R Z5308 u84 84),Z499,Z499⟩,⟨(R Z1627 u24 24),(R Z7118 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z2802 u86 86) u102 102),Z3733⟩,⟨⟨(R Z722 u94 94),(R Z5791 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R Z7332 u94 94),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104)⟩,(R u106 Z3010 106),Z4068⟩,⟨⟨(R Z1070 u86 86),Z6311,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2342,Z7657,Z2342,Z2342⟩,(R u63 Z3232 63),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4785 u22 22) u72 72) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1262,Z6579,Z1262,Z1262⟩,⟨(R u106 Z2375 106),(R Z7694 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z315 15),(R Z5139 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1412,Z6998,Z1412,Z1412⟩,(R u113 Z2623 113),Z3566⟩,⟨⟨(R u44 Z581 44),(R (R Z5359 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1808,Z7171,Z1808,Z1808⟩,(R (R Z2884 u24 24) u40 40),Z3810⟩,⟨⟨(R u15 Z759 15),Z5858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2179 106),Z7431,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3093,Z4176⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4878 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1297,Z6691,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7733,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3317⟩,⟨⟨(R u1 Z411 1),Z5184,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1471,Z7035,Z1471,Z1471⟩,(R Z2694 u100 100),Z3619⟩,⟨⟨(R u79 Z656 79),(R (R Z5403 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1911,(R (R Z7227 u82 82) u94 94),Z1911,Z1911⟩,(R u49 Z2920 49),Z3858⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6099,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2237 u108 108),Z7596,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3152 127),Z4356⟩⟩,⟨⟨⟨(R (R (R (R u68 Z190 68) u72 72) u84 84) u100 100),(R (R Z4948 u22 22) u86 86),(R (R (R (R u68 Z190 68) u72 72) u84 84) u100 100),(R (R (R (R u68 Z190 68) u72 72) u84 84) u100 100)⟩,⟨Z1330,(R (R Z6906 u82 82) u94 94),Z1330,Z1330⟩,⟨(R u113 Z2529 113),Z7805,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨Z480,(R Z5224 u84 84),Z480,Z480⟩,⟨Z1519,Z7099,Z1519,Z1519⟩,Z2750,Z3668⟩,⟨⟨Z697,(R Z5558 u102 102),Z697,Z697⟩,⟨Z1977,(R Z7254 u82 82),Z1977,Z1977⟩,(R Z2988 u42 42),(R Z3976 u72 72)⟩,⟨⟨(R Z965 u84 84),(R Z6203 u82 82),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2317,(R Z7640 u94 94),Z2317,Z2317⟩,Z3199,(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5073 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,Z6976,Z1393,Z1393⟩,(R u49 Z2548 49),Z3496⟩,⟨⟨(R u106 Z504 106),(R (R Z5327 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1655 u94 94),(R Z7125 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u63 Z2815 63),Z3741⟩,⟨⟨(R u15 Z728 15),(R Z5804 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2104 u42 42),Z7342,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3025 63),(R Z4088 u102 102)⟩,⟨⟨(R Z1154 u24 24),Z6455,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2347,Z7663,Z2347,Z2347⟩,(R u63 Z3237 63),Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4720,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,(R Z6495 u94 94),Z1167,Z1167⟩,⟨Z2356,Z7676,Z2356,Z2356⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z271 u22 22),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1399,(R Z6982 u94 94),Z1399,Z1399⟩,(R u113 Z2569 113),Z3521⟩,⟨⟨(R u79 Z539 79),(R (R Z5334 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2841 127),Z3749⟩,⟨⟨(R u15 Z739 15),(R Z5809 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z2112 106),(R Z7351 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3051 127),Z4106⟩⟩,⟨⟨⟨Z35,(R (R (R Z4796 u22 22) u72 72) u86 86),Z35,Z35⟩,⟨Z1285,Z6607,Z1285,Z1285⟩,⟨Z2384,(R Z7703 u94 94),Z2384,Z2384⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z343 79),(R Z5161 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,Z7006,Z1427,Z1427⟩,(R u113 Z2635 113),Z3579⟩,⟨⟨(R u68 Z605 68),(R (R Z5370 u22 22) u86 86),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z7184 u82 82),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u104 Z2897 104),Z3827⟩,⟨⟨(R u15 Z764 15),(R Z6035 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u106 Z2184 106) u108 108),Z7577,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3112,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4893 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1302,Z6707,Z1302,Z1302⟩,⟨(R u104 Z2494 104),Z7746,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3375⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1496 u94 94),(R Z7043 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2706 49),Z3639⟩,⟨⟨Z671,(R (R Z5408 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1922 u102 102),(R Z7235 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2943 113),Z3866⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6135,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2248 44),Z7608,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3164 127),Z4408⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5031,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1363,Z6919,Z1363,Z1363⟩,⟨(R u113 Z2535 113),Z7816,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458⟩,⟨⟨(R Z485 u42 42),(R (R Z5238 u84 84) u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7108,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2777 u22 22),Z3688⟩,⟨⟨Z710,(R Z5720 u102 102),Z710,Z710⟩,⟨(R u104 Z2007 104),(R Z7270 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u106 Z2994 106),(R Z4020 u72 72)⟩,⟨⟨Z974,(R Z6227 u82 82),Z974,Z974⟩,⟨Z2328,Z7646,Z2328,Z2328⟩,Z3214,(R Z4613 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4757 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6539,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2363,Z7684,Z2363,Z2363⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5084 u22 22) u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1404,(R Z6989 u94 94),Z1404,Z1404⟩,(R u113 Z2575 113),Z3536⟩,⟨⟨(R u79 Z550 79),(R (R Z5338 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2850 127),Z3761⟩,⟨⟨(R u79 Z744 79),(R Z5816 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2135,Z7360,Z2135,Z2135⟩,(R u127 Z3062 127),Z4116⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4850 u72 72) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1289,Z6623,Z1289,Z1289⟩,⟨(R u106 Z2393 106),(R Z7710 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z5167,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1436,Z7013,Z1436,Z1436⟩,(R u36 Z2664 36),Z3602⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R (R Z7216 u82 82) u94 94),Z1871,Z1871⟩,(R u104 Z2902 104),Z3831⟩,⟨⟨(R u15 Z768 15),Z6063,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z2191 44),(R Z7587 u94 94),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3121 u108 108),(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4916,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,Z6891,Z1306,Z1306⟩,⟨(R u49 Z2511 49),Z7763,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,Z7058,Z1504,Z1504⟩,(R u113 Z2731 113),Z3647⟩,⟨⟨Z688,(R (R Z5412 u22 22) u86 86),Z688,Z688⟩,⟨Z1932,(R (R Z7239 u82 82) u94 94),Z1932,Z1932⟩,(R u113 Z2953 113),Z3876⟩,⟨⟨(R Z889 u22 22),Z6158,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u44 Z2252 44),Z7622,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3177,Z4448⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5048,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z6929,Z1371,Z1371⟩,⟨Z2541,Z7852,Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u106 Z492 106),(R Z5290 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7115,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2790,Z3704⟩,⟨⟨Z719,(R Z5724 u102 102),Z719,Z719⟩,⟨(R u104 Z2064 104),(R Z7291 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u106 Z3005 106),(R Z4044 u72 72)⟩,⟨⟨Z1023,Z6271,Z1023,Z1023⟩,⟨Z2339,Z7651,Z2339,Z2339⟩,(R Z3227 u94 94),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4773 u72 72) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1236,Z6563,Z1236,Z1236⟩,⟨(R Z2370 u42 42),(R Z7688 u94 94),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨Z300,(R Z5106 u102 102),Z300,Z300⟩,⟨Z1408,Z6993,Z1408,Z1408⟩,(R u49 Z2610 49),Z3559⟩,⟨⟨(R u79 Z557 79),(R (R Z5350 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7160,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2870,Z3773⟩,⟨⟨(R u79 Z750 79),Z5853,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2170 106),Z7396,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u44 Z3085 44),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4871 u72 72) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1294,Z6663,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7730 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z5181,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1447,Z7031,Z1447,Z1447⟩,Z2669,Z3616⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1894,(R Z7221 u82 82),Z1894,Z1894⟩,Z2912,Z3848⟩,⟨⟨(R u79 Z790 79),Z6087,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2229,Z7593,Z2229,Z2229⟩,(R u63 Z3128 63),(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4941 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z6900,Z1311,Z1311⟩,⟨(R u113 Z2526 113),Z7768,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨Z455,(R (R (R Z5205 u22 22) u84 84) u86 86),Z455,Z455⟩,⟨Z1512,(R Z7096 u94 94),Z1512,Z1512⟩,(R u113 Z2743 113),Z3663⟩,⟨⟨Z694,(R (R Z5416 u22 22) u86 86),Z694,Z694⟩,⟨Z1942,(R (R Z7247 u82 82) u94 94),Z1942,Z1942⟩,Z2965,Z3881⟩,⟨⟨Z941,(R Z6175 u82 82),Z941,Z941⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7635 u94 94),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3196,Z4500⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5060 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,Z6972,Z1389,Z1389⟩,(R u49 Z2545 49),Z3491⟩,⟨⟨(R u106 Z500 106),(R Z5312 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1629,(R Z7119 u94 94),Z1629,Z1629⟩,(R (R Z2803 u86 86) u102 102),Z3735⟩,⟨⟨(R Z723 u94 94),(R Z5792 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),Z7333,(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,(R u106 Z3011 106),Z4072⟩,⟨⟨(R Z1072 u86 86),Z6411,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2343,Z7658,Z2343,Z2343⟩,(R u63 Z3234 63),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1264,Z6587,Z1264,Z1264⟩,⟨Z2377,(R Z7695 u94 94),Z2377,Z2377⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z318 15),Z5144,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1413,Z6999,Z1413,Z1413⟩,(R u113 Z2624 113),Z3572⟩,⟨⟨(R Z586 u4 4),(R (R Z5361 u22 22) u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1812 u100 100),Z7172,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z2885 u24 24) u40 40),Z3813⟩,⟨⟨(R u15 Z760 15),Z5863,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2180 106),Z7450,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3099,Z4184⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4889 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1298,Z6695,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7739,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R u1 Z414 1),Z5185,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z7036,Z1490,Z1490⟩,(R (R Z2696 u84 84) u100 100),Z3620⟩,⟨⟨(R u79 Z657 79),(R (R Z5404 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1912,(R Z7228 u82 82),Z1912,Z1912⟩,(R u49 Z2921 49),Z3859⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2238 u108 108),Z7599,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3153 127),Z4364⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),(R (R Z4949 u22 22) u86 86),(R (R (R u68 Z191 68) u84 84) u100 100),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6907 u82 82),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2530 113),Z7806,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨(R Z481 u42 42),(R (R Z5226 u84 84) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1524 u22 22),Z7101,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2753,Z3670⟩,⟨⟨Z702,(R Z5599 u102 102),Z702,Z702⟩,⟨(R Z2001 u40 40),(R Z7255 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2989 u42 42),(R (R (R Z3988 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z966 u84 84),(R Z6211 u82 82),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2318,(R Z7641 u94 94),Z2318,Z2318⟩,Z3200,(R Z4600 u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z5074 u22 22) u86 86),Z247,Z247⟩,⟨Z1394,Z6978,Z1394,Z1394⟩,(R u49 Z2549 49),Z3498⟩,⟨⟨Z506,(R (R Z5328 u22 22) u86 86),Z506,Z506⟩,⟨Z1659,(R Z7126 u94 94),Z1659,Z1659⟩,(R u63 Z2826 63),Z3742⟩,⟨⟨(R u15 Z730 15),(R Z5805 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2105 u42 42),(R Z7343 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3037 63),Z4092⟩,⟨⟨(R u88 Z1156 88),Z6459,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2348,Z7665,Z2348,Z2348⟩,(R u63 Z3238 63),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z6519 u94 94),Z1181,Z1181⟩,⟨Z2357,Z7677,Z2357,Z2357⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z272 u22 22),(R (R Z5080 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1400,(R Z6983 u94 94),Z1400,Z1400⟩,(R u113 Z2570 113),Z3522⟩,⟨⟨(R u79 Z543 79),(R (R Z5335 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7135,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2846 127),Z3756⟩,⟨⟨(R u15 Z741 15),(R Z5810 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2113 106),Z7353,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3056 127),Z4108⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1286,Z6615,Z1286,Z1286⟩,⟨(R u106 Z2386 106),(R Z7704 u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z344 79),(R Z5163 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1430,Z7007,Z1430,Z1430⟩,(R u113 Z2636 113),Z3589⟩,⟨⟨(R u68 Z608 68),(R (R Z5371 u22 22) u86 86),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u36 Z1821 36),(R Z7186 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u88 Z2898 88),Z3828⟩,⟨⟨(R u15 Z765 15),Z6043,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z7578 u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R Z3118 u108 108),(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4895 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1303,Z6711,Z1303,Z1303⟩,⟨(R u104 Z2495 104),Z7747,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3378⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1497 u94 94),(R Z7050 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u49 Z2707 49),Z3641⟩,⟨⟨Z676,(R (R Z5409 u22 22) u86 86),Z676,Z676⟩,⟨Z1929,(R Z7236 u82 82),Z1929,Z1929⟩,(R u113 Z2946 113),Z3873⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6139,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2249 44),Z7609,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3165 127),Z4420⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5043,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1364,Z6920,Z1364,Z1364⟩,⟨(R u113 Z2537 113),Z7817,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨Z486,(R (R Z5259 u84 84) u102 102),Z486,Z486⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7109,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2778 u22 22),Z3697⟩,⟨⟨Z712,(R Z5721 u102 102),Z712,Z712⟩,⟨(R u104 Z2009 104),(R Z7280 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u106 Z2997 106),(R Z4028 u72 72)⟩,⟨⟨Z979,(R Z6231 u82 82),Z979,Z979⟩,⟨Z2329,Z7648,Z2329,Z2329⟩,Z3220,(R Z4616 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4764 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z6547,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2364,Z7685,Z2364,Z2364⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z5085 u22 22) u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1405,(R Z6990 u94 94),Z1405,Z1405⟩,(R Z2593 u82 82),Z3542⟩,⟨⟨(R u79 Z551 79),(R (R Z5339 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z7149,Z1712,Z1712⟩,(R u127 Z2852 127),Z3762⟩,⟨⟨(R u79 Z747 79),Z5823,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2167 106),Z7367,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3063 127),Z4120⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4855 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1290,Z6627,Z1290,Z1290⟩,⟨(R Z2398 u102 102),(R Z7711 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z5178,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1439,Z7014,Z1439,Z1439⟩,Z2665,Z3613⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1873,(R Z7217 u82 82),Z1873,Z1873⟩,(R u88 Z2903 88),Z3832⟩,⟨⟨(R u79 Z785 79),Z6067,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u44 Z2192 44),Z7588,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R Z3122 u108 108),(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z6893,Z1307,Z1307⟩,⟨(R u49 Z2515 49),Z7764,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,Z7065,Z1506,Z1506⟩,(R u113 Z2732 113),Z3649⟩,⟨⟨Z689,(R (R Z5413 u22 22) u86 86),Z689,Z689⟩,⟨Z1933,(R (R Z7240 u82 82) u94 94),Z1933,Z1933⟩,(R u113 Z2955 113),Z3878⟩,⟨⟨Z917,Z6159,Z917,Z917⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7627,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3188,Z4456⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5052,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,Z6930,Z1375,Z1375⟩,(R u49 Z2542 49),Z3467⟩,⟨⟨Z496,(R Z5299 u84 84),Z496,Z496⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7116,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2800 u102 102),Z3706⟩,⟨⟨(R Z720 u94 94),Z5738,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z7322,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,(R u106 Z3007 106),Z4052⟩,⟨⟨(R Z1046 u22 22),Z6287,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2340,Z7654,Z2340,Z2340⟩,(R Z3228 u94 94),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4780 u72 72) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1259,Z6567,Z1259,Z1259⟩,⟨(R Z2371 u42 42),(R Z7689 u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z308 15),Z5116,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1409,Z6995,Z1409,Z1409⟩,(R u113 Z2621 113),Z3561⟩,⟨⟨Z565,(R (R Z5352 u22 22) u86 86),Z565,Z565⟩,⟨(R u36 Z1770 36),Z7167,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2882 u24 24) u40 40),Z3774⟩,⟨⟨(R u79 Z751 79),Z5854,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2171 106),Z7413,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u44 Z3087 44),Z4168⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4872 u72 72) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1295,Z6671,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7731 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨Z406,Z5182,Z406,Z406⟩,⟨Z1452,Z7032,Z1452,Z1452⟩,Z2678,Z3617⟩,⟨⟨(R u79 Z647 79),(R (R Z5392 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1896,(R Z7224 u82 82),Z1896,Z1896⟩,(R u49 Z2914 49),Z3849⟩,⟨⟨(R u79 Z791 79),Z6091,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2230,Z7594,Z2230,Z2230⟩,(R u63 Z3140 63),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1318,(R Z6901 u82 82),Z1318,Z1318⟩,⟨(R u113 Z2527 113),Z7773,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3434⟩,⟨⟨Z459,(R (R (R Z5206 u22 22) u84 84) u86 86),Z459,Z459⟩,⟨Z1513,Z7097,Z1513,Z1513⟩,(R u113 Z2744 113),Z3665⟩,⟨⟨Z695,(R (R Z5417 u22 22) u86 86),Z695,Z695⟩,⟨Z1943,(R Z7248 u82 82),Z1943,Z1943⟩,Z2978,Z3885⟩,⟨⟨Z960,(R Z6195 u82 82),Z960,Z960⟩,⟨Z2295,(R Z7637 u94 94),Z2295,Z2295⟩,Z3197,Z4508⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5062 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,Z6973,Z1390,Z1390⟩,(R u49 Z2546 49),Z3493⟩,⟨⟨(R u106 Z501 106),(R (R Z5313 u22 22) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1630 u24 24),(R Z7120 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2805 u86 86) u102 102),Z3738⟩,⟨⟨(R u15 Z726 15),(R Z5802 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),Z7339,(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104)⟩,Z3013,Z4080⟩,⟨⟨(R Z1074 u86 86),Z6412,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2344,Z7659,Z2344,Z2344⟩,(R u63 Z3235 63),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1274,Z6591,Z1274,Z1274⟩,⟨Z2378,(R Z7697 u94 94),Z2378,Z2378⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z320 15),Z5146,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1414,Z7000,Z1414,Z1414⟩,(R u113 Z2632 113),Z3574⟩,⟨⟨(R u68 Z593 68),(R (R Z5362 u22 22) u86 86),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1813 u100 100),(R Z7176 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2886,Z3814⟩,⟨⟨(R u15 Z761 15),Z5864,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2181 106),Z7451,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3101,Z4188⟩⟩,⟨⟨⟨Z88,(R Z4890 u72 72),Z88,Z88⟩,⟨Z1299,Z6699,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7742,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u1 Z415 1),Z5188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,(R Z7040 u82 82),Z1492,Z1492⟩,(R (R Z2697 u84 84) u100 100),Z3632⟩,⟨⟨(R u79 Z658 79),(R (R Z5405 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1918 u102 102),(R Z7229 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u49 Z2927 49),Z3860⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6107,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2240 u108 108),Z7601,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3154 127),Z4376⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u84 84) u100 100),(R (R Z4950 u22 22) u86 86),(R (R (R (R u68 Z192 68) u72 72) u84 84) u100 100),(R (R (R (R u68 Z192 68) u72 72) u84 84) u100 100)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6909 u82 82),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2531 113),Z7812,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3454⟩,⟨⟨(R Z482 u42 42),(R Z5230 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1526 u22 22),Z7104,(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2767,Z3680⟩,⟨⟨Z704,(R Z5620 u102 102),Z704,Z704⟩,⟨(R Z2002 u40 40),(R Z7256 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2990 u42 42),(R Z3992 u72 72)⟩,⟨⟨(R Z967 u84 84),(R Z6219 u82 82),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2319,(R Z7642 u94 94),Z2319,Z2319⟩,Z3201,(R Z4604 u102 102)⟩⟩,⟨⟨⟨Z256,(R (R Z5075 u22 22) u86 86),Z256,Z256⟩,⟨Z1395,Z6979,Z1395,Z1395⟩,(R u49 Z2550 49),Z3508⟩,⟨⟨Z512,(R (R Z5329 u22 22) u86 86),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7127 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2834 127),Z3745⟩,⟨⟨(R u15 Z731 15),(R Z5806 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2107 u42 42),(R Z7344 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3045 127),Z4098⟩,⟨⟨(R u88 Z1158 88),Z6477,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2350,Z7666,Z2350,Z2350⟩,(R u63 Z3241 63),Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17575 ok17575)
