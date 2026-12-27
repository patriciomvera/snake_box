import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s31635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 1062952873401057340) (lf 57349)) (node (lf 1368103) (lf 1116978477548273692) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 860278798225293332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 8117450172732132589576) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 864786790262095916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933445) (lf 1004413778987139114) (lf 5704933445) (lf 5704933445)) (node (lf 113643749955258445950943288) (lf 8117477196528920117260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82814444134824463330082835) (lf 7084369458605781860368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 1008911876090232884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1098983324787834936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 9003001981259928535060) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 119858445107246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559227) (lf 1004403881100640264) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 122609640210514) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 1098986069003108400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1062957271447568452) (lf 1089541)) (node (lf 1035923583082487942) (lf 7822284264148849655836) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1495254456089526284) (lf 909808494965243924) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1990771) (lf 8707529812508821061644) (lf 1990771) (lf 1990771))) (node (node (lf 3020136461) (lf 1117009263874179107) (lf 3020136461) (lf 3020136461)) (node (lf 26941189333009) (lf 1008908577555300396) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 122608700391472) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056411) (lf 6936741465019331723284) (lf 2056411) (lf 2056411))) (node (node (lf 10182981059645553156114) (lf 9150593946049359642640) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953558581) (lf 9150449853951027707962) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890978005) (lf 909834883244310596) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018049) (lf 1098969576328986662) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117288054694580748428) (lf 116560447045686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 105012488110088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 134153237332072) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 9002839868166017318962) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 8855419025868775440412) (lf 101166412513416) (lf 101166412513416)) (node (lf 1974479) (lf 122606686961702) (lf 1974479) (lf 1974479)) (node (lf 66528305913909) (lf 846753699786522636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301723143) (lf 136349106503696) (lf 5301723143) (lf 5301723143)) (node (lf 91882494649641645491191848) (lf 1008923970718318636) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098995421161226388) (lf 1004403883919212594) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248919773) (lf 7231952420594004721684) (lf 17248919773) (lf 17248919773))) (node (node (lf 14429642899) (lf 11274649640) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 8043744299713359953998) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 909835982755938374) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 846770195413827626) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 136352327729216) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 76972189679628) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 9002641686692668473352) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 846777891995222072) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 837761893560385576) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 1062954526560845862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 7748461250260765179916) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 864770297587662864) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 8265069182209072152622) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120885333) (lf 1004406083345154104) (lf 8120885333) (lf 8120885333)) (node (lf 1007727) (lf 7453367392674450538516) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 12482723884) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 122606687084582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942115) (lf 945866985240674378) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 945857082320945200) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 123159932829786) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 909804096918732812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 74773770403848) (lf 16175177957) (lf 16175177957)) (node (lf 3244363) (lf 9002956965054864048184) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 8707755023276515573828) (lf 155655)) (node (lf 88859811084653856798556166) (lf 8855220867485170778140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738821) (lf 105013292957716) (lf 6241738821) (lf 6241738821)) (node (lf 62129856913457) (lf 8707854069482969071624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 1116988373152940076) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 93465468461098) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 945832894541742092) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 7896071233846752313360) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 981897974504865844) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1004410481660166204) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 6936741474914936373286) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 12214255668) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1004410478170505224) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1098993765584724050) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 1062960569982206000) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 945866979402203210) (lf 1409392645)) (node (lf 26940786663433) (lf 9150449837458353291292) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322920488879339945998) (lf 1004418175557320724) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 6936723446222775697420) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 702640716170477700) (lf 9664036880) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 963875879145439276) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206611) (lf 122609103093808) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250203) (lf 846758097833033748) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 95667980976156) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 9150512907644345892928) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 1004418178778546244) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 93465468076074) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 105565599039546) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 1098983321566609416) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500754985) (lf 1099008059235991647) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 7748515314347014651954) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 837761893560320040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974497) (lf 1004403883113906214) (lf 1974497) (lf 1974497)) (node (lf 16712114419) (lf 990868890009862156) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745239183) (lf 7084252365015470014480) (lf 11745239183) (lf 11745239183)) (node (lf 32439284441139) (lf 1117015860944044076) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 891817741525762098) (lf 5839151175) (lf 5839151175)) (node (lf 16443613373) (lf 8117396136133673811988) (lf 16443613373) (lf 16443613373))) (node (node (lf 963870385950048390) (lf 102265856147496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 9150566958536455831630) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1004418178912763974) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1062942977796407338) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 123159127523406) (lf 1237135) (lf 1237135)) (node (lf 15369674949) (lf 860288693293219852) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 666607518621007880) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 7748515317645549535288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972292932182022) (lf 3441023) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 59926403964941) (lf 8855364989270316662824) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953392339) (lf 1099000915765919782) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 9002839847275296391180) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 1080943082922672144) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412501) (lf 8855401021365870575662) (lf 64324987412501) (lf 64324987412501)) (node (lf 189122443133012) (lf 891813887665029176) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105595) (lf 8707745989688981749780) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 14362001452) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 1004379691844468744) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 111057654505546) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1098979471933243440) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 136354475212896) (lf 12953329809) (lf 12953329809)) (node (lf 1613961) (lf 1004418175020449804) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 801715507442368520) (lf 7584211047) (lf 7584211047)) (node (lf 3391821) (lf 9003074058645175894072) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 9002920942854914785348) (lf 1106053)) (node (lf 127005338443943) (lf 954848888547082268) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241738765) (lf 860288693830090772) (lf 6241738765) (lf 6241738765)) (node (lf 111225898279995991999184944) (lf 6124985642184786214924) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 116553870114860) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1099000916034355242) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200461496) (lf 1062926485121990668) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14161240211) (lf 7896134284241535614992) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1080980466318344244) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1004418178241675324) (lf 6241869909) (lf 6241869909)) (node (lf 8657969217) (lf 1062940778772693030) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 14227767348) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 909832137216704520) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 122610311299164) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 1062970465587003440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 1098989367538286666) (lf 10000343173)) (node (lf 31339370061833) (lf 8855364982673246896156) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197967) (lf 81370840555540) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771370446980) (lf 102264245534736) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416605713) (lf 1116998268757737516) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470319253) (lf 12818645040) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846332125) (lf 81370840170516) (lf 16846332125) (lf 16846332125))) (node (node (lf 116558702747794) (lf 105563585773596) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279119913) (lf 8265105220901695832128) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101304989) (lf 107759119622212) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 7231925411090868355114) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 131953878499386) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 666609717040283660) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 108807751488355205487820840) (lf 6272523563778688778248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 9002893911361545863218) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 1080956277062205480) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1004410480183771174) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 6936777489418304241676) (lf 16712114389) (lf 16712114389))) (node (node (lf 11745222791) (lf 8264843985735028801552) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 864786790262145070) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1004423675128807474) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058959936815292) (lf 7231970434992514236436) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 3959660571) (lf 117659019165736) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 8265123246295321624660) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 108864469794886) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 882803388063301680) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 119860995244116) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 846753702135431180) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 8707610875103090622472) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 9002893914660080746552) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454789) (lf 10469269532) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723149) (lf 9150539916047970631720) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 860288695306485802) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 846753702739410956) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 7895990169053459496976) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299797) (lf 864791188308672564) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978075) (lf 945860937456959544) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105535) (lf 8117477200926966628372) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 16643981356) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 860278797419986952) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 1062972121162809418) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 990895278289027120) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 6862945485923151052828) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 76972794044428) (lf 7181295691) (lf 7181295691)) (node (lf 7449731119) (lf 7305739390291907379208) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 8707746011679214305340) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 9002956971651933814852) (lf 1138823)) (node (lf 127005875364007) (lf 7822257242551085383708) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315431437) (lf 1004410478975811604) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132188991536) (lf 6936642381429482881036) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1946263563) (lf 1080949679992627228) (lf 1946263563) (lf 1946263563)) (node (lf 35737416622125) (lf 864791188308672556) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433477) (lf 105015977410608) (lf 7852433477) (lf 7852433477)) (node (lf 8255266875) (lf 747678908983590932) (lf 8255266875) (lf 8255266875))) (node (node (lf 29139004465171) (lf 8265105194513416765456) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 1099000917242314812) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105569) (lf 8707709970787567370278) (lf 2105569) (lf 2105569))) (node (node (lf 121506572181645) (lf 16107044916) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1099000919389798492) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1099008059235991600) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 1062970465587101788) (lf 13221601413)) (node (lf 12416524455) (lf 8043744272225569259548) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 1098983322371915796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 765688909446594572) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 117657408552976) (lf 1140973575) (lf 1140973575)) (node (lf 62126769446953) (lf 1008919572671741996) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 134153237332016) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846135485) (lf 6936777493816350752788) (lf 16846135485) (lf 16846135485))) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 9150666030031676768320) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 1062972120760156228) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 828755796904312874) (lf 3383707) (lf 3383707))) (node (node (lf 1319063) (lf 117660629778496) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 860280996711710732) (lf 614467) (lf 614467)) (node (lf 13282196226605860028456) (lf 7231754255613330292744) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3350935) (lf 9003001997752602951730) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 128654538793098) (lf 6862972514117985091624) (lf 128654538793098) (lf 128654538793098)) (node (lf 63227623530515) (lf 1004418176765280294) (lf 63227623530515) (lf 63227623530515)) (node (lf 2023543) (lf 6936804511016068513804) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 133053122240658) (lf 7822284274044454305838) (lf 133053122240658) (lf 133053122240658)) (node (lf 1108007568553951382) (lf 1062972119552196658) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153055660864929980) (lf 8117414150532183326740) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10537361555) (lf 136350717116456) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 9150566962934502342742) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 1062972120894373958) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 846777889042399280) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 119861129461846) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 1004410478438940684) (lf 14430101703) (lf 14430101703)) (node (lf 7584194661) (lf 801715503818473480) (lf 7584194661) (lf 7584194661)) (node (lf 3260743) (lf 909828286778523704) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 548908) (lf 1138699) (lf 1138699)) (node (lf 11068532865974057410572) (lf 9150666016837537234984) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8929206032956583854226) (lf 882798991828877354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 882782499758440460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 927820693310439440) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 864793387331960884) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 105015709335608) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 8117513229723985657876) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 105564793733166) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 122604673695752) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 990907373118521426) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 909834881834975280) (lf 3227943) (lf 3227943))) (node (node (lf 1376388) (lf 837755296490553372) (lf 1376388) (lf 1376388)) (node (lf 99740291233317385788735498) (lf 1062972117002059788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 828737105206640648) (lf 16175194287) (lf 16175194287)) (node (lf 3195219) (lf 909830485801779260) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 1098981670956892220) (lf 155653)) (node (lf 30239724216359) (lf 783712100559470620) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 1004393986301149204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 882780300735184904) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 954858784151683116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852433491) (lf 1004418177033715754) (lf 7852433491) (lf 7852433491)) (node (lf 136905775554745) (lf 909804097522712588) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 8855256889685120040976) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1080969471201902644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1099000916973879352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 1062930883168501780) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 123156980039726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 860290892048072712) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 1062964968028889170) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 1062958370958917680) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3539297) (lf 1098986069003403332) (lf 872488965)) (node (lf 1035927981128999046) (lf 8043645193033766928412) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1495254456089477132) (lf 1004413777510744084) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7852679251) (lf 9002677717688710758412) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 1117010363385823267) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 1116994970222805036) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045589) (lf 108864469516336) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056379) (lf 9002776801278559600660) (lf 2056379) (lf 2056379))) (node (node (lf 10182981059645083369476) (lf 9150666003643397701648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 8265123232001670463546) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1004413780731969604) (lf 15101305051) (lf 15101305051)) (node (lf 17248952513) (lf 9003074048749571244070) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288176160) (lf 74773770788872) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 134148204068959) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 9002857882564526833714) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 1695889) (lf 860285396503117862) (lf 1695889) (lf 1695889)) (node (lf 13724918087124272316500) (lf 882782497342357516) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 702640709660016656) (lf 5301985295) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 1008926169741606956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 1004406082942500914) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248919741) (lf 7305739396888977145876) (lf 17248919741) (lf 17248919741))) (node (node (lf 12282159239) (lf 95668786282536) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 8265105228598277226574) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 1004413780866187334) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 8707709972986590625834) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 116562057658446) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 122604942131212) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 666607514862911496) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 8707709980683172020280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188959098322862084) (lf 3359103) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926672416811) (lf 1080956277062271016) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438002440724053245970) (lf 1062972118746890278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 8117396131735627300876) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035244966473436872716) (lf 927820693310373904) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 64325255864371) (lf 9150512897748741242926) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967255) (lf 882806688410271800) (lf 8120967255) (lf 8120967255)) (node (lf 974959) (lf 7748515297854340235284) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 12885426220) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 122608834625599) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 1004418179181199434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 990893079265738800) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 131956025983066) (lf 10805813393) (lf 10805813393)) (node (lf 1630405) (lf 1004413776973873164) (lf 1630405) (lf 1630405)) (node (lf 131957302051044) (lf 1062924286098276360) (lf 131957302051044) (lf 131957302051044)) (node (lf 3260747) (lf 8707854095871248138296) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286727) (lf 3293529) (lf 8117477227315245695044) (lf 286727)) (node (lf 88859811120682653817520134) (lf 9150368772665060474908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 860285395295158292) (lf 7315480645) (lf 7315480645)) (node (lf 62129722695729) (lf 1062924286098735112) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 14227767331) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 102258474123308) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 122606955855914) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 8707809035685718540300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 8855301925681393827856) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 963886874261880884) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 1004411581171810364) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 8707628905994274553894) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 12482723892) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 891817738707189768) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 1099000918718709842) (lf 2007269) (lf 2007269)) (node (lf 3506477) (lf 1098989367538040880) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 990902975675990090) (lf 4630618117)) (node (lf 57727649128487) (lf 7822347314543632957468) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339913230) (lf 990873288258060308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 747674510937079820) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 95667175669776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416605737) (lf 981890277923356716) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 115461539381296) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 882786895388868628) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670533) (lf 10469408796) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136297) (lf 8043735284817523802176) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 990899676537126980) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 1062942977795948586) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 116560715481146) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 1098953083654496264) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642341) (lf 1099008066416705644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 8117450195821876772914) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 864783491727196200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843345) (lf 860290894061338662) (lf 1843345) (lf 1843345)) (node (lf 136905641320661) (lf 76972793659404) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892722831) (lf 7600761199080276983824) (lf 13892722831) (lf 13892722831)) (node (lf 63225878437907) (lf 1117024657037197356) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839151127) (lf 891810589130145842) (lf 5839151127) (lf 5839151127)) (node (lf 16443482301) (lf 828743702276407316) (lf 16443482301) (lf 16443482301))) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 9150593980134220103758) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 990900782491205702) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 9003074050948594499626) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 131955220676686) (lf 1564823) (lf 1564823)) (node (lf 14295801989) (lf 828739303625916428) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 8117450199120411656248) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188972292932182020) (lf 3473791) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 33538393350157) (lf 7896161319033439420456) (lf 33538393350157) (lf 33538393350157)) (node (lf 133605092925651) (lf 105014769352746) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 7231970430594467725324) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 1116971880478507024) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 8855419035764380090414) (lf 33538930286613) (lf 33538930286613)) (node (lf 189124053745748) (lf 1004411580903374904) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105591) (lf 9002893894868871446548) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 14630469676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 860268901815189512) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 122609103339594) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 882808885621522480) (lf 3359007) (lf 3359007))) (node (node (lf 15100813457) (lf 136355548954736) (lf 15100813457) (lf 15100813457)) (node (lf 13289160840) (lf 990868890211549196) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 7453367414664683094076) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 8117513256112264724548) (lf 1138821)) (node (lf 100616656707719) (lf 1008892084880834588) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480589) (lf 1004406080929234964) (lf 7315480589) (lf 7315480589)) (node (lf 13577312605488510992432) (lf 6272559594774731063308) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 16107724912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 119852807651372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 105015306240048) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 1098955282677825548) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 8265069165716397735952) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1008923970718318644) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 105015977771068) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657838145) (lf 7231925408891845099558) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914654638221) (lf 14362001460) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581247) (lf 1004413776705437704) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1062970465587028060) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 1098999263142838320) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122437) (lf 3211625) (lf 9003074068540780544074) (lf 1122437)) (node (lf 57728186064937) (lf 9150512887853136592924) (lf 57728186064937) (lf 57728186064937)) (node (lf 16040714439) (lf 122605479460884) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 6789167508031340363788) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571798148) (lf 105562780467216) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446957) (lf 954876376337989676) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206597) (lf 6980100144) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846332093) (lf 1062930883168043028) (lf 16846332093) (lf 16846332093))) (node (node (lf 116558232961156) (lf 113260167282716) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023593) (lf 8855401031261475225664) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 122608700686404) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 8117369126630537445418) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 136351925076026) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 1004384090159480844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 630578717843881992) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 8707773027779420438578) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 1116985074618040360) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 891803992060379174) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 8117369110137863028748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892706439) (lf 756683905188560912) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 954858784151732270) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 105015306682418) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058959936684220) (lf 7305757411287486660628) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 6107144219) (lf 119858042454056) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 9150566961834990714964) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 108858631249990) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 97863514603568) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 123159530176596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 1004406080392364044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 6789167505832317108232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 8117459206319666413624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342520453) (lf 10469531676) (lf 11342520453) (lf 11342520453)) (node (lf 11068532865974057410602) (lf 8265105207707556298792) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8929206034056162730178) (lf 860290894329774122) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 8707709956493916209164) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 8855220860888101011472) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966136882) (lf 954863182198259764) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104575551798932480008470554) (lf 1004418177973239864) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 909808495569223700) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 11677368366) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 1004393985495842824) (lf 33539064504349) (lf 33539064504349)) (node (lf 1089999768121016514) (lf 1098989367538212938) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522847) (lf 103361072824368) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 8855193845887406506012) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 122604942589964) (lf 5302214667) (lf 5302214667)) (node (lf 16175194347) (lf 7453313342881852227592) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 9002893916859104002108) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 990899677141106756) (lf 1204359)) (node (lf 127005875298439) (lf 8264979100320919928860) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628045) (lf 891817739512496148) (lf 7315628045) (lf 7315628045)) (node (lf 16175194349) (lf 7231790286609372577804) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957921293) (lf 107215269134380) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 1116992771199516716) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704818709) (lf 122608163455024) (lf 5704818709) (lf 5704818709)) (node (lf 8255135803) (lf 8707610881700160389140) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004465157) (lf 8855401004873196158992) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 7822284280641524072506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 891820484734795844) (lf 6510321693) (lf 6510321693)) (node (lf 2105537) (lf 882796793409601574) (lf 2105537) (lf 2105537))) (node (node (lf 121508719730837) (lf 16643981364) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 990896930509520904) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 129755190755432) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 6936804531906789441586) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1220741) (lf 3342697) (lf 1098999263142936668) (lf 1220741)) (node (lf 11342766217) (lf 8265105201110486532124) (lf 11342766217) (lf 11342766217)) (node (lf 131405532717199) (lf 1099000914557960212) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 8707628891700623392780) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 119856431841296) (lf 3154255887) (lf 3154255887)) (node (lf 62125695639569) (lf 1117005965339246636) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364932) (lf 134148203995184) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985325) (lf 7231925398996240449556) (lf 17248985325) (lf 17248985325))) (node (node (lf 3691175955) (lf 123155772080156) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184553) (lf 8043735292514105196622) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 1098986074036666436) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 8707691958588081111082) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 119859653066816) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 765688908842614796) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 8117197971152999383048) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1062947375842918450) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344099466) (lf 7084333443002902364200) (lf 128655344099466) (lf 128655344099466)) (node (lf 63228026216531) (lf 1004423674323501094) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 7231952416195958210572) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 9150341744470226436112) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053390676114) (lf 7896071250339426730030) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553853078) (lf 1098983324385181746) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056891) (lf 846758100785922068) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 11677319212) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 8855446079352376918102) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 1098987173548294214) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 882806686598234160) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 123159664394326) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 891789698409218060) (lf 15503843527) (lf 15503843527)) (node (lf 7584194605) (lf 828737101985349640) (lf 7584194605) (lf 7584194605)) (node (lf 3293511) (lf 8707773031077955321912) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885787659) (lf 1597484) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 95661001654316) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1004410480452206634) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 8707745985290935238668) (lf 8121131065) (lf 8121131065))) (node (node (lf 3422724115) (lf 954842291477315600) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 954865381221548084) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 122607895380024) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 9002956945263654748180) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 113261375242286) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221912093) (lf 860285394489851912) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 1004423677276291154) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 990899676335603760) (lf 3309863) (lf 3309863))) (node (node (lf 1867944) (lf 864776894657429532) (lf 1867944) (lf 1867944)) (node (lf 129207314800843) (lf 1098983321835044876) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 8707691939896383438856) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 8707773033276978577468) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 9003074060844199149628) (lf 548869)) (node (lf 88858040197222780681601030) (lf 6862972507520915324956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173196812426) (lf 765693306889125908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 8707745983091911983112) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 12482797626) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1008901980485435436) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 1004423674591936554) (lf 5704933397) (lf 5704933397)) (node (lf 141303956283577) (lf 8707773006888699510796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 7822257235954015617040) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 954876376337989684) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 882810542942093372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1827007) (lf 1098959680724336660) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736230924) (lf 131953073193006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 1004406080123928584) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 1062972121699680338) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 990902974870536240) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 9003074065242245660740) (lf 1409359877)) (node (lf 1035927981531652230) (lf 8265006121918684200988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 945860935041040404) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 6272640659568023879692) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622097) (lf 927847081589604396) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 122608834625584) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 801722100888240148) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 92369446043676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 9150593969139103825978) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 945863686705791044) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248821441) (lf 828755793683021866) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615939724) (lf 131953610063926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268019740704) (lf 122604674154504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720617126) (lf 134155384815720) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506485) (lf 7305793456577180106802) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 783718697226567720) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079631) (lf 1004400584578973734) (lf 16175079631) (lf 16175079631)) (node (lf 112434528969722038816768052) (lf 891789696731316236) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 6420169578360718196752) (lf 9731956875) (lf 9731956875)) (node (lf 91882494649641645356941328) (lf 1117012562409111596) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1098999269653250196) (lf 882810542271004722) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248788669) (lf 7453313349478921994260) (lf 17248788669) (lf 17248788669))) (node (node (lf 14429642887) (lf 11274715176) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780456) (lf 9150548944137946316878) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 945864786217418822) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 882798992432857130) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 117661569302606) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 801717705861644300) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 6789068426640514777096) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9002857885863061717048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 8855301938875533361192) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 1098983323579875366) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 828739304229896204) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035244966473436872712) (lf 954842291477250064) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 33538661834773) (lf 8855392014166615818286) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967253) (lf 1004410481391730744) (lf 8120967253) (lf 8120967253)) (node (lf 909407) (lf 8117450179329202356244) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 13825065004) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 860264503768612872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 990902975072010314) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 101162049536048) (lf 3440925) (lf 3440925))) (node (node (lf 12953329821) (lf 136354072559706) (lf 12953329821) (lf 12953329821)) (node (lf 13356277897) (lf 945860934504169484) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 1098953083654111240) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 1062950674377801784) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 909834883848290372) (lf 155659)) (node (lf 100617059377319) (lf 837755296490618908) (lf 100617059377319) (lf 100617059377319)) (node (lf 5033730061) (lf 801722103908155412) (lf 5033730061) (lf 5033730061)) (node (lf 70926084153393) (lf 1098953083654569992) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 105557411659820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1062954526829281322) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905708437688) (lf 990868890815528972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 9150449830861283524624) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 981901273039798324) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 909830485197799484) (lf 6510321755) (lf 6510321755)) (node (lf 8658034753) (lf 846767993437683750) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 12885426228) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 891787499385962504) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 120959097700444) (lf 1876165) (lf 1876165)) (node (lf 3522861) (lf 1062964968028782640) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 8707854105766852788298) (lf 4630683653)) (node (lf 57728185999399) (lf 7896134290838605381660) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893198023) (lf 1004423673115541524) (lf 13893198023) (lf 13893198023)) (node (lf 16846332147) (lf 8707610877302113878028) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174300680324) (lf 9664102416) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055115281) (lf 1008911876090232876) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704470319301) (lf 122609640030256) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846119099) (lf 909808493555744788) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 100066027552796) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542185) (lf 8855392024062220468288) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 1004423676336767044) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 1098971775351783466) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 117660227125306) (lf 270359) (lf 270359)) (node (lf 1153027620231151800) (lf 1099000913752653832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 5460866824533992112136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 882803390479368242) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 954855485616783400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1974417) (lf 1004406082137194534) (lf 1974417) (lf 1974417)) (node (lf 16443662549) (lf 1062926485121531916) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 7822122127965194256400) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 819750793317351470) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038389123694614) (lf 1004411580500721714) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 15906611389) (lf 8707691946493453205524) (lf 15906611389) (lf 15906611389))) (node (node (lf 1946378259) (lf 113260972589096) (lf 1946378259) (lf 1946378259)) (node (lf 94902964506261946789871642) (lf 8265105231896812109908) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17248821469) (lf 990900776048754758) (lf 17248821469) (lf 17248821469)) (node (lf 3375377) (lf 828760191729549360) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 136353267253326) (lf 1826967) (lf 1826967)) (node (lf 1026937276495052932) (lf 1004403881369075724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 9002677715489687502856) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 882806689014251576) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477755949) (lf 8265096200508301541416) (lf 59927477755949) (lf 59927477755949)) (node (lf 118211795902611) (lf 860285396771553322) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 7453331359479384997900) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 7084333429808762830864) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 9150593962542034059310) (lf 64325524332597) (lf 64325524332597)) (node (lf 189124053827668) (lf 909832140437930040) (lf 189124053827668) (lf 189124053827668)) (node (lf 2105583) (lf 9002902902068126203924) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 15033172012) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 666607518017028104) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 1062960575552520266) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 909830483788398640) (lf 3408159) (lf 3408159))) (node (node (lf 15101075617) (lf 756690502258327580) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 1004423672578670604) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 6936804508817045258248) (lf 7584210991) (lf 7584210991)) (node (lf 3408207) (lf 8117450201319434911804) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 945863680867319876) (lf 1204357)) (node (lf 127005875314855) (lf 1080949679992504348) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628101) (lf 882810540257738772) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323242032) (lf 666609713886167052) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 123151745187884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852499029) (lf 122607492284464) (lf 7852499029) (lf 7852499029)) (node (lf 8255332443) (lf 9003074034455920082956) (lf 8255332443) (lf 8255332443))) (node (node (lf 7748434236364146507923) (lf 8265096187314162008080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 122608163815484) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 801732000116785190) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682637) (lf 14630469684) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 945860934235734024) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1062972122370768988) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 129749620686896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 9003002015344788996178) (lf 10000375941)) (node (lf 57727649128457) (lf 8043735265026314502172) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 1062930883168428052) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 6936741460621285212172) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 113259361976336) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 963883575726948396) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 14966128688) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846266589) (lf 1098959680723877908) (lf 16846266589) (lf 16846266589))) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 8855419045659984740416) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008927827197329564) (lf 1062957277017636932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326211) (lf 9002812842170206535722) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 113262583201856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 860278797688422412) (lf 565315) (lf 565315)) (node (lf 13282196222757368004648) (lf 6789032397843495747592) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440955) (lf 9002920932959310135346) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (node (lf 102266259726474) (lf 783718697629237288) (lf 102266259726474) (lf 102266259726474)) (node (lf 63228026200147) (lf 1004411579695415334) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443547861) (lf 801717706465624076) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892968591) (lf 6420223621556246741008) (lf 13892968591) (lf 13892968591)) (node (lf 102266796662930) (lf 1080959575597154350) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951430) (lf 1062954527366152242) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058959399813308) (lf 7453331363877431509012) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 3959644179) (lf 123156577386536) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393267) (lf 8855446078252865290324) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 122608834904134) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 1062947375842476080) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 882810539720867852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 6936741458422261956616) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 8707755016679445807160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342585993) (lf 13087604776) (lf 11342585993) (lf 11342585993)) (node (lf 11068532859376786292748) (lf 8855401018067335692328) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8043744303020015894674) (lf 1004406082405629994) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 9150368766067990708240) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 963870381587218484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 990896933730746424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 8707773011286746021908) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 100067235512366) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 1004396184519131144) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1099000918181838922) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1062952873400696880) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 783712100156801052) (lf 417827) (lf 417827)) (node (lf 7181393995) (lf 1062954524816015372) (lf 7181393995) (lf 7181393995)) (node (lf 16175194343) (lf 7748461248061741924360) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 8707755018878469062716) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 8707854102468317904964) (lf 1204363)) (node (lf 819750800968704134) (lf 8855274910680699322396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495254456089526340) (lf 891794096455729172) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 17248952557) (lf 7453151215494289850380) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946296333) (lf 954868679756480547) (lf 1946296333) (lf 1946296333)) (node (lf 62125695688749) (lf 864793387331960876) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852433429) (lf 107764957872176) (lf 7852433429) (lf 7852433429)) (node (lf 2056435) (lf 9002758786880050085908) (lf 2056435) (lf 2056435))) (node (node (lf 46732801187861) (lf 8265123208911926280208) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8265006138411358617658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1004411581708681284) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 8707745999584586399782) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730829) (lf 102266795671606) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222010417) (lf 990866691188293640) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 129749620686943) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 7231952437086679138354) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 9003074078436385194076) (lf 13221666949)) (node (lf 101716168335497) (lf 8855401011470265925660) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 1004396186532397094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 801717702841729036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 123154966773776) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446929) (lf 1080980466318344236) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 134155384815664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985309) (lf 9002812830075578630164) (lf 17248985309) (lf 17248985309))) (node (node (lf 5838921751) (lf 131951865233436) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897448) (lf 8265096221399022469198) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 1098986069003329604) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 7231970447087142141994) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 123158187999296) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 1004396184787566604) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 630578721601978376) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 1098976173398753330) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 8855220874082240544808) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63228026183699) (lf 105014501376038) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896951) (lf 7305739392490930634764) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175837705) (lf 783705503087034384) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 8855301942174068244526) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 1099000916571226162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 8707709960891962720276) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 426028) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 9150593984532266614870) (lf 138001260109979) (lf 138001260109979)) (node (lf 843811) (lf 1098987168514957382) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 891813885987192880) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 131955757547606) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 1004411577950584844) (lf 15503909063) (lf 15503909063)) (node (lf 13429734148749317144620) (lf 846751500763267080) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342663) (lf 8117513249515194957880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 11677319203) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 819750793317302316) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1004411579963850794) (lf 1744981) (lf 1744981)) (node (lf 8658034793) (lf 9002893890470824935436) (lf 8658034793) (lf 8658034793))) (node (node (lf 5570207763) (lf 981863889644191760) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 1080966172666970164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139083) (lf 1062954527768805432) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 990873288862040084) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 116559910174766) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33538661785629) (lf 1004400582565707784) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852630117) (lf 115461539561554) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 107759119401008) (lf 3162411) (lf 3162411))) (node (node (lf 15302197380) (lf 1008892084880769052) (lf 15302197380) (lf 15302197380)) (node (lf 129207314768011) (lf 1098955282677751820) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 9002839845076273135624) (lf 16040943791) (lf 16040943791)) (node (lf 3293523) (lf 8707809062073997606972) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 891820485338775620) (lf 90119)) (node (lf 88859811120685952419553314) (lf 7084333436405832597532) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 1004396185324437524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 909801898499457032) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 12885426211) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1080959575597105196) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 105014769811498) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754200477940) (lf 9002920912068589207564) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 7822284257551779889168) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 963883575726948404) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 882808887433527356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 9003074038853966594068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 136351119769646) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565801365660) (lf 882780300131205128) (lf 105565801365660) (lf 105565801365660)) (node (lf 1941733) (lf 1098993770618060882) (lf 1941733) (lf 1941733)) (node (lf 3391789) (lf 111057654333488) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 909835983359918150) (lf 4630585349)) (node (lf 1384489) (lf 8855301932278463594524) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339946054) (lf 945837291984273428) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 747674507178983436) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446959) (lf 954868679756480556) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785989) (lf 111057050353712) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315707) (lf 828743699055116308) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156100) (lf 10469343260) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953558569) (lf 7822347334334842257472) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853205) (lf 945863680263340100) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 846770192460939306) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 136351656640566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 1062924286098661384) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 1099008064269221996) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 7453367409167124955186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 92362466754600) (lf 32438747488267) (lf 32438747488267)) (node (lf 15101190289) (lf 860288695038050342) (lf 15101190289) (lf 15101190289)) (node (lf 13724904574675183108148) (lf 909804095509233676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956871) (lf 702640710196887568) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1080987063388209196) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1004410480989077554) (lf 1761367) (lf 1761367)) (node (lf 16443613405) (lf 7748461254658811691028) (lf 16443613405) (lf 16443613405))) (node (node (lf 14429905047) (lf 100066832859176) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261800) (lf 8265123242996786741326) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827023) (lf 945864779774967878) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 8707746001783609655338) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 119860592590926) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 1004400582834143244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 6936642379230459625480) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 7453367412465659838520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972292462395396) (lf 3408255) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477723179) (lf 8265069178910537269288) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 1098969576328912934) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 8707691942095406694412) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244966473436856328) (lf 1008885487811002384) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 64325524299827) (lf 8043744282121173909550) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549304248956272724) (lf 891817741928415288) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 115457138689183988937637950) (lf 882786897804951572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 14227767340) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 630578720997998600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1004423676739420234) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 1062950674377408560) (lf 3473693) (lf 3473693))) (node (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (node (lf 1630345) (lf 945832893937762316) (lf 1630345) (lf 1630345)) (node (lf 7584211051) (lf 7231925392399170682888) (lf 7584211051) (lf 7584211051)) (node (lf 3342667) (lf 1098979471933636664) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 8707773037675025088580) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 864776894657495068) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315628107) (lf 1004400583371014164) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 9003074032256896827400) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 14362001443) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 113254932578348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1098971775352168490) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 8707854071681992327180) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013756563) (lf 7822347307946563190800) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 1008922871206674484) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555816989) (lf 1004413780195098684) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 882796790993518630) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 13825065012) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1004411577682149384) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 120953259155548) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1098993765584617520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 1062960569982451786) (lf 9463472261)) (node (lf 57727112241161) (lf 8265069172313467502620) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 105013293416468) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 9002758782482003574796) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771571798154) (lf 100065222246416) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695672361) (lf 1080969471201902636) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 120959097602096) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332141) (lf 990873288056373268) (lf 16846332141) (lf 16846332141))) (node (node (lf 954848892909928580) (lf 102265050841116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 9150539929242110165056) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890928797) (lf 107759119401023) (lf 123709890928797) (lf 123709890928797)) (node (lf 3285391) (lf 6936777505910978658346) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 123157785346106) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 860268902083624972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 6124949611188743929864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 8707746006181656166450) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 1008898681950535720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406352) (lf 882810541465698342) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114405) (lf 1098955282677366796) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706443) (lf 8043483056850111528976) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 837765192095268910) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 1004418177570586674) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058959936815324) (lf 9002839851673342902292) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1946378251) (lf 116559507521576) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 9150548947436481200212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 1004423676470984774) (lf 15101304993) (lf 15101304993)) (node (lf 3408145) (lf 846774590507466800) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 117661971955796) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 860290892316508172) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 7231871349203642138632) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 8707746009480191049784) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9731907719) (lf 107212047745040) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 8855392010868080934952) (lf 59926672416781) (lf 59926672416781)) (node (lf 133605361361107) (lf 1004400584847409194) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 8117414146134136815628) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 7822203192758487072784) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864341) (lf 9150666020136072118318) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 1004413779926663224) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 7748542319452104507412) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 16107044908) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 1004384089891045384) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 1062960569982378058) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 945859281344233520) (lf 3473695) (lf 3473695))) (node (node (lf 1008911880453062800) (lf 756690502795198492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6107553867) (lf 105012756545548) (lf 6107553867) (lf 6107553867)) (node (lf 7449960527) (lf 7231952413996934955016) (lf 7449960527) (lf 7449960527)) (node (lf 3440975) (lf 882808888037507132) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 8707809066472044118084) (lf 1597573)) (node (lf 100617059360903) (lf 7084387479601361141788) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 882786897200971796) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132323209264) (lf 6789068428839538032652) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 15944059559947) (lf 1080949679992365084) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189365801) (lf 131948911951916) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820693) (lf 105015708942384) (lf 6241820693) (lf 6241820693)) (node (lf 8255332411) (lf 6936723450620822208532) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220629) (lf 8855391997673941401616) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8855301946572114755638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1062972120223285308) (lf 6510321749) (lf 6510321749)) (node (lf 2105585) (lf 9002812839971183280166) (lf 2105585) (lf 2105585))) (node (node (lf 103914386137229) (lf 15033172020) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 945830694914506760) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 1098999263142862940) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 134148204068912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3260777) (lf 9003074072938827055186) (lf 1155205)) (node (lf 57728185999369) (lf 8855392004271011168284) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040714383) (lf 1062972117538930708) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 7231889365801174908940) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 116557896908816) (lf 1140973579) (lf 1140973579)) (node (lf 35737416572945) (lf 981897974504865836) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 129755190755376) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846266557) (lf 6789203541226405904404) (lf 16846266557) (lf 16846266557))) (node (node (lf 116558702747780) (lf 117658213859356) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184567) (lf 9150566950839874437184) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1062957271447494724) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 6936804527508742930474) (lf 3482023) (lf 3482023))) (node (node (lf 1319067) (lf 116561118134336) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 1004393985764278284) (lf 581699) (lf 581699)) (node (lf 13282196226605860044840) (lf 6936606350433440595976) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473723) (lf 8707854092572713254962) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124075) (lf 6715398561528040243240) (lf 128655344124075) (lf 128655344124075)) (node (lf 50033483997203) (lf 1004413778718703654) (lf 50033483997203) (lf 50033483997203)) (node (lf 1117027414004498644) (lf 9002812825677532119052) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7600842263877932630150) (lf 7084306408210998558736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053390700723) (lf 7084387489496965791790) (lf 133053390700723) (lf 133053390700723)) (node (lf 999917328870719638) (lf 1062947375842844722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1126034063100707004) (lf 7748479269057321205780) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6107389979) (lf 131952670539816) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 8265123247394833252438) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 1062958370959122502) (lf 876647) (lf 876647)) (node (lf 3522835) (lf 1098976173398310960) (lf 3522835) (lf 3522835))) (node (node (lf 2214830097) (lf 136353669906516) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 882782499154460684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194667) (lf 8707628889501600137224) (lf 7584194667) (lf 7584194667)) (node (lf 3227975) (lf 8117477220718175928376) (lf 3227975) (lf 3227975)))) (node (node (node (lf 756683911430455428) (lf 360483) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068532865973856059404) (lf 8855419032465845207080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929188018558074372242) (lf 882810541734133802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131113) (lf 8117450174931155845132) (lf 8121131113) (lf 8121131113))) (node (node (lf 1543675923) (lf 864770297587728400) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950966136852) (lf 981884780365135924) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 104576584825608357357895706) (lf 1004423675531460664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 9002920916466635718676) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 102266258800686) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 105012487651336) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 990907379560972370) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1098981670956531760) (lf 3211559) (lf 3211559))) (node (node (lf 15369314437) (lf 85765396987932) (lf 15369314437) (lf 15369314437)) (node (lf 58829979639883) (lf 1062926485121916940) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 8117396129536604045320) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 8117477222917199183932) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 873778601320824964) (lf 3490145) (lf 9003002007648207601732) (lf 873778601320824964)) (node (lf 1035927981531660455) (lf 9150422815860589019164) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1495245658788495372) (lf 1004411578487455764) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 140753663541484) (lf 666609717644263436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3020038157) (lf 954868679756505152) (lf 3020038157) (lf 3020038157)) (node (lf 35737416622121) (lf 954865381221548076) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 107758515421232) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056427) (lf 765693303735009300) (lf 2056427) (lf 2056427))) (node (node (lf 10182981046450943836164) (lf 8855419019271705673744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 8855301948771138011194) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 909834889686761540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018081) (lf 1062940778773151782) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241712) (lf 1004423672310235144) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 129757338239080) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 828760194950823986) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1099008059235991656) (lf 1613957)) (node (lf 12416524425) (lf 8265123215508996046876) (lf 12416524425) (lf 12416524425)) (node (lf 1843407) (lf 105014500917286) (lf 1843407) (lf 1843407)) (node (lf 2007157) (lf 828739301008605196) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 131951059927056) (lf 5301723147) (lf 5301723147)) (node (lf 91880723694654925561987088) (lf 1117009263874179116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098999269653364884) (lf 860288695843356722) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248985277) (lf 6936804515414115024916) (lf 17248985277) (lf 17248985277))) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 9150539936938691559502) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 1099000917779185732) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 7453331375972059414570) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 131954281152576) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 105012756086796) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 8707493781512778776584) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 9003074055346641010738) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293829) (lf 3219847) (lf 22541129293829) (lf 22541129293829)) (node (lf 33538393350187) (lf 819747494782468136) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020456222141603906) (lf 122606687420454) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 7453313345080875483148) (lf 7986667575) (lf 7986667575))) (node (node (lf 26940249612297) (lf 79168327221264) (lf 26940249612297) (lf 26940249612297)) (node (lf 33538930286643) (lf 9150449847353957941294) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510272597) (lf 860290895269298232) (lf 6510272597) (lf 6510272597)) (node (lf 1007735) (lf 9002857866071852417044) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 12214255660) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 9150593986731289870426) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1099000917913403462) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 909828284765110320) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 136353804124246) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 909832137485139980) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 882780298319101960) (lf 16175177963) (lf 16175177963)) (node (lf 3162443) (lf 8707809059874974351416) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033517067) (lf 11677491246) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 837765192095219756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820755) (lf 909820589593149482) (lf 6241820755) (lf 6241820755)) (node (lf 8121032761) (lf 891789699013197836) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570453523) (lf 1080943082922737680) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 954868679756480564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1062972119954849848) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 8707854076080038838292) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 117659421818926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 860288693024784392) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 115455701016658) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 1062957271447273520) (lf 3195179) (lf 3195179))) (node (node (lf 1867908) (lf 1080949679992438812) (lf 1867908) (lf 1867908)) (node (lf 1053962173398212802) (lf 1099000914021089292) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 8707709954294892953608) (lf 16040911055) (lf 16040911055)) (node (lf 3342675) (lf 8707854098070271393852) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p31635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fa8aac4912025454e351836094e713942708a72a2a3139427089daa29f17d42f9857290b3216c42c499f933e252c1948946933f0cac199899e966b2cb4599845316693a1e20584191d0d1e3e2c6878ea29b3bac2429018a2973c0480f848f206944c637586f30d9d287e1da802d024620a41e344778c7611da500d1311452287c1b68a00a293151433683dd09b5451e61d8d8b091e34fa7c7cf811d6a123c7c74477822611da521c51d0a2e290a8a2c3eb085a0f82898d13115620dbc5514363872a0d8a8a1c5bd00f6158c125882f0f0b1ee43c25141807e0f3289fc9a712b20c9c4e0513d821211e289dc031025e006c03b5139809a088a89bc5430a8a11ca89ac5a10b3a1c1a166c1f5059944ce1548adea2630dd41bd8b20a25f0f0c0848476a25b1a8c1b150b98e2e42e2895c3c308ed44a62c98045224f16d4033912590721d0e40a8742a24702ec1404365872a0d92890c3950d460d9288fc5d10122096a149c399052544761c981e50755446e2c581fe9c6338c488c8e3504c639ca88cd04104be38ea718ce311c82099c726505984d6416288bc57b0b6909260f9807b0491445614791138c0217f42b95111899213aa747c3eb08660f8273bc93f0e4b230404d897087671c941d94e759cea3a0473b840b1d1d3a0673a8e81081239ea887c57b078d3a1611c831904493a062078e759d0a3a0420a8e74a21b416c4cd898906522632885c03b0259442637986e90d1d441e11a82291c5537466e88de30456382a787cf0f045e3df2882c3950c5a18c41b351038822103480e510183e601fc12647cf902a1f3a3aec8150eb9417601b81f890c700dc0ff48298fa21d7e3dc875e8f1f00fc0fe4781882a105c6df47518b46417232ec11d02fd185e1c9872503da0eba09dc1df0e1e14e42f6839101760d2440b881d10ca21143b5878f10c61d4442190fd0502038c07286150c2e090c2ca804300f6008c2de8577049a1e0c3c0881510ae1cc44148779001e158c105813b0cba06d4373814b0d260d9287fc72503da0ec287ec5ed07220aa405d827ea1f70e1487cc71b076143de29c870f0a9543d60f483b0a1e7434c38a8706a1e30efc2a3854507c143be24e8122a1db0a5404580d5080543ae03f824a8f3321743cc50e9807607f2873c11308f50c061c78300a1cb1cf43e450bd871642f2871c3bf00a603541f050e1860a417286fc03703f943760438400a1b71514831801f02b2074a86cc8650f1d435e29c854b02fa435640c876390c21d8a3cdc70f0a7217ac21586170f361faa869c69f0d3a15ca059c5c90c0902be0578013016543460438402a19f0e4c3908337076543361c983b2a19706c407150c98d4214ac36a50c782a613da862c5ed0546185a861c08708094306352846f0a0542fe29c81e1217a152c3e0881f9042207a85ec1e1074942ee34d8157069d42e62f987068a5f15042978550a16f150c1ca86ad0e0d42d631d811305b106a606481e901e5069e0d381b7035142ce17484a501f60492858c599008e0f5a39ec85f0e7942be01a812ca15b00d4855c19702591a4635187068d1b1a44375868ca1531c5c36750a78e521f1a852c0ed0159428e3e5883d90ae20f2850c671028e0c6284fc569213b0d4416d509b892203f409250998ce2051c26c475b907e1d6a84bc1bb03720a4c37d831aa12b17e414941378d42140a098c137002a04c2849c0850151424633d849509d942361e0908ca11f4224096508d8ba20244201508b8d560d82844c1050206074a419c23903f1001606d8005106542160cb81990dad20ce419802700423dfc83dc58703fd21063cc885d10991dd68428774800b036c06c8841000941e61cc82908db3151c301843c8daf1b5c37486d8908320cc4204e45906216d2420c027004a3aac0138021016602b40cc80870fbf3dec2078f788fb7162c81147d3902a1f6a002c0db017a00123cdc8651081017e42e87de800b008c0128021000a41ec1de858d20f20f32002c05f004241ec1de858d079a1e6c23e857d00460014000867707c639143fd859307aa1ca639487d2a10f1f4c842c85d106141ce1de90728efb21743be47338fb616d43998838a107103c7bd47fb9062213483f472f8e5e1fea840c59307a920ce2c6802103fd1cb63968832a0ff16d42ac86428fab1cb43ea507d8b1a07fa83dc0270046390a3cdc0231c951dde3bb885f0f3541e670a84b91c9d41de42f8776a0eb16342c39020a0e7162425c83cc851b0e6414647e58e661f92838c77710be1dfa837c85d0ee91e763ce906d90ae1e02835c5950b6941a62c68e7881cf039c833c81d20cb21143a850638282051400f5061828604fc00f43b187260ec282fc6a102be140a82ec05904451ce61bf81e507610e8e1c583a28e6f17b4387853b0176077c2a58817103a1ce439b880d0ea2210c27b80e308261852038c10705b101b60368071003d416e82d905d064a267a82ec9c120b70cbc19089a6a0b309bc1308f42a0af139426f89dea0ab0dc458d5053820e414631882d8a09f413c7e5840d1fad413e20884171f8d41368268fdb08323f1a826c413081a3f3a7f5c4191fd5412e2bc86790c8539be7378e73082e3ffa737c419082a39ba824c3050681411e028805503a523d615382bd11e9411601c83cca08712042498ef8a08309c413682671c61) (ReplayFast.packedGroup 6 0x478631a8706a3bf07948eec7230761476e2f8827ea3b3171c8ebc5870bc547561348614a3a700ec0ff51d1a3a2105c2088f78a3a33dec2068f84a39f1aac1b251cd88d2140c37984d8a18b1a8429186d48eab02ec2f6875481cb20744179065102e436415d80bb0bda4314425822f01c904ee154813aa3971bd41b251c98b8e095a8e3c1dd0562027c8d251c5851a0a4c2fe825aa3871c640f68550a383148c2a851bf8d360fbc27b51bd818610aa8ddc6ad0a0d05360a6817ea1ab076c15a809b2312435440e81b120ca038a8dcc2bd227d46762f5919ca36f005416c51b5806a02aa8d2c3a3234a038a8d9d18f0c291d9e0c0876701c546c61688314a197432c0c051af8b0e07ea8d6c15f0a0943560ed90d48c3305a435685048c27186436e8612a357076c2a551a983b2469e38883a2a34b1d4c3e0505f8a8a11a482f51a3819241e213cc3a304f21e243df51a1806607f286ad18921aa06028cfc0c922c144fe389913f0745467605e8428a33705440c05199805e465e04380b0a32b06048c9d0d50a9546463508504a31f1f0c424518d8e4e1f1a8c5c0a10bb609e28bbc1e70aa1459e2a59163903e211a8b0c5f920f1453630190789f1f457c7c74767a0ca1d9a8a2c72f0f990ece1c983b2a2870e8489fc7c12247207c2a551198f9e1dba073cf671eb6106471f404b83be027c073854a8093012402581d2a22b1cc43b7475581c618543aa8848a21f006403b51038b0245da877c3d909b53ca67258f9504d23ca2876d093015243ae066828ca1af00cc0fc50c78bf20a3a85fc1130c760b6a09dc395027542e61cc9166a1670f048a2509783e6450a742ce85044141fe2bc907e8e6f143439b508187324452740c1db21ad267e1e090ec8ff715e43fd486b8a123a02434d15f2299219e135911890cb00948774861871642fa42fc54122c52176155916090b7104c8814857804e443a428c69f2171212e1c89122908b267c89f48438b7e43aa41fc53b218d20860de9096902b0edc84047f3805a42ca3e2c6630d0d0e961c583a484ff0e4413f424d83e60932127c1f3049d092e0f9824a87f30ee41fc454b8a72152a1e8c3b707a10f5e1db83d686070e3c181420b83e2082a103c1f1040d08260f88208840b07c4102428187220a0217fc38f05fd0bf61c782fc85070e4414142cf83ea0b3a1d0c38b07410e7e1c5839e88c70eec23143d3876e0f4a1eac3b707a9117e1dd845e88cf0eec233446187761182279c53b09e513de29d84f6885314fc21447578f8a1d5a080c7c502011f0e3e287c28f5f1f143d7478d8f8a1e323aac7c50ea906d641081b48ed320843b447b990421fca3a9c8210ea5003e3dc800e8e8b1ee43a24731902a1cc2405c81510151d2e40a874a8ffb20543fe482f908a210a3f8c8450fe11e4642287908f1321143c4462990b618a23d1c85b0f45200642d8800901f218440747e990c21fa23d9c8610f651e1e43087868e6b219439a480d90ca20323f5c8650fd51ec643287b08f4f21943d3482d907e2142409c83f1025202641f88088fc3215c3f0479790ae1e5a3a4c8570e91201e42f88068f2b217c3ca477390ba1dca393c85d0e4d1fde42e87f68dcf21ac373482b90ce1b9a413c8690dcd18a642586288ac720ac2b14825904e158a3b9c8250ac51dc641785628edf20b42b141b58ee206d23b5c76f03691d5e3b981b48e6b1dac0da41018eae0402007c735001d1cc6398800e8e571cac00747278e4e003a1c6c03d096a0f321a6c38d06990d3e1c6834e89eb14ec27a44cd8a7a1332213c53f084d10ae29f842a88cb0eec23250438936410a8b6c3bd22d9059e2a18166a2b708ec8ad5153872a454a09bc543026d0ece0f683b2a08b0ef48225141877a4502896c395225944f61e1913ca1c3168c870518983be43da85ec713217944062df9100a1bb0f0486e50e78c76439a861c3c1218514be0f3852ea1770e3485d50d187824342858c3b7216143062a190c0a12b0e6484a508b872a422a82fc52b20bd1f6e2c687da906700ec419428f87320a3a14ac399052910f62a3843c8a03150c28043cd877a0f32203c3c1080d10061e0840087ff0f041ff4317872e0c5a18dc39706350c761cb831c88e70f0c2394367872a0d9a1b0c39506c10d7e1ca835e88f70f0c23d4475878611d226ec54509b9136e2a284da89b3151426c4315872e0c5218cc39706311ce61ca873887c30efc1f044038782100a202c3c1080911e61e1847889ab151426a44d78a8a135a1d6c39307590ebe1c983ae87570e4c1d545518a821542283c5430a0d140e2a185028a0b150c2825165877e45928c3c58721bd44de1e19136a30b162c87450fb83ca43ea84cc545213142861cb90a0a0e700f48394291843a088c2ce8290a3071d441f55181821204d23b6c76d036945fe01683c6a2fb20a41e347a990b61ea28bdc841059945e62fc861ea2b3087410f801122b145de32283c70f9e214a8bac0fb143d45ce0f283b0a2e31d74429516f8b421a228b6c585079945ae2ef85e10ae5059e0b38136a2d3013402c83eaa2cf1c1c14581d2a2cb01642d183e081a30344066801e878f0ed41e351638a5a15427b8ceaf1ee205cc7245161855a0abc485515f8906127424c8ee288ef0f0c23b515d8732032484a515b806644e48acc56503f9455e0ec836f02a2)) (q (ReplayFast.packedGroup 6 0xe4c460838986824a9a04cd1410f3e4aac04c8c2f18360fa45b5802307121eb6113878e871301142c980670e761ca41eb84c9184a12b461c816f8af219dc894409987d21bfc3cf92ab0396136c04c8b8b174200a404a86f10dfe05bc0ba8b9b0966129c5d48687172a19dc26489de82df2e840de86f1038a1bfc0b78b95094e12b40d08ba90d0e4aca0b7c47d037a071426480fd126e047c0d087590966201c5d48677222102660e580290dfe1e7c95584db08fa0e54378839707264ad41138885008a019c39d87410e521d6c441809901ea03e407b816f024e0b5411c868f20b632fa0b7c0950de20e5c37f839302e202740b7923f07120c7c347910c87131e7c1c4888f05fa205444087aca47f073c0de839701e622ba447c23919f1220629f80c3036905be0e781bd073203cc45540998e520edc0148389072e0e641c9811f024605c40b780990e4e157443e888f1102221c1ea80c30a7a0c8491f48838052019c3a0875b01f6220c04c811e910b025495581cf0de206f437f8d5104721a3c67380f3194619fc06e88c0910703ec0fa8395072e019c39d87410e4e1d6c44188850592048a95ac39707324562959c677127d4ac6457832911654abe3128c64a55b1be40e284ad0966140a955c39707324aa62d1805904494a9e953867f0cf63682953ccf90cee3402952c39707320ffc200856d00320892861c5c521854a8e00c80aaa53b10b4846529b8b260f428e4c4f92185319633b849d0c8931862c484b3208931761ca83971897044c31d82dc988f20f42ee4c43872a0e649454c3f872a0e648e4475d8c4a03ec3ae8bb586522ed2600d17102452ed609191710c892dc60cb83868f3f1c0c378929b18024a74630879f1896319461f826d18ba187c3058a968f3f4a6c94e879f0df20e54378839310c60e1c2c5819d0d9d1e7e61f929d18c230043cf8703039e1bc40de8bb504de4a8c6218c47047e2dc40798c5d0c3e037430588e8a5474a7461f8c610e061bc462e861f0c162662621c395072e0b841778c4298cb0e541cb8c64a53b30041ca83972522312c94e8c6585e20b94621cc6518864a8631882d6a53b4a7c5da8c012522312c0b981bd038a067c1c9929d141d4a4694f8395037a07141c986cd25214a7694f8395037a0714625929d033e28341b689f6a53f161c431529d872a0dbc1bd8a8aa53700ec94d907b18c14a6e94c86f90de21754368929b072a0e4c1c3529ba53200ec37c86f103fe161c630929b03361b3a94dc5d50df21bc436852998076446a94bc01d02654a561cb929387260d02948c1a1070d4a3e343928d8cee266a945c08504a94a2633a8340a50f164c02283d6a50b164c88b527f8cf6266a93dc0ff08c549e62588c4f821204ca52fc6f10dfe1a2a3cfd27b072e0e641c98a5f24e2310c3c78c4f24f6319493c8c01250a00b4252927f0c4a1d76166879f0eba048a93fd27105d2310a93ccc65072a0e5c1c9922724fe310c1718c4724ef49f419f4a5fa4f22bc452f9277159949ee1cb8393067a49ea942c395072e03d407d82d518854a0e317913ca4f749ec1c98c47128a0c9c4c65281872e0e4c19e527f98ca0e5c1c98c5d24fa266c19f8679188d49f637886ff0d0d49ee37883970dfe0e4c9388c4324f231941718c470d0e0cfa93cd27118860e5c1c9918518020b8419e8c46a4ef0a7c61f5275806649ce2c581fca4e30e541cb926f85ae0b542b4801503f949b61cb8399009a08728d2c71103ba0af48d251e18e3a187a31cc63923c149ae32d82c9064a0bfa39bc2a90e6d49a604e81d70301499e32686552225478e06191e2a4cb1cbc2b152638dd61bec30f526182d21ab4281525f818a031c00f414f8132053c0c0525d8cde0c7292dc1df21e9496632f813d0605495e0f4925586764952415c7a90f691ece3d9882aa4ab1c84866502da05a3f9433d903ea05b19dc33f8fe8a017051c26e41119cea216c805841920590436088810d03a5494e2718936a4a311a426a524f80220064058524d872a05740e9524b841a0a5290ec13d2439492604292478b8e09628eac38323a949160ae912ca487054c289865ca197075c3a987692195490683380e2a47f04f432f81b5247b1eb4180523b805e02a291cc46909b148c6918816305a948de021820aa43f180c90f5231a16a48c416b52358b9e096a919c58d071948c631c8502a45f0a34128906081a30b44068522d8fe22072915c2c9217548a6164834ea44f041c16a5225828e136a911c2bb056a294a910c0d10525487e06a8292a43b197c180521b803604b290cc7570fe9485e19a90cd0dd61bb4908521582a613d2909c72d1049483e106828f051a1bec9075211841a0a4c907c1c9063505560aa834ea29b03548a6414d82320532906c72d0f91482e01c916ca413012403b520782be14940d2513f83c244fa902c1070265480e2b385710cad48062c581faa3ff159c12c51fd806641ea8fdc80f103147e61d191f783021da43e050f5817a038a10bc21705a2007a0adc72321e905660ac815b00d9436e05390daa3eb07a487c51f3901e1fb28eac15d224143f62f680bb102e207486c9065105e43f48ea80e2a3e31bac37986d49fef0fbc7fb51eb83ce14c48f551ef9c92390c2048e46a3db1fac21451eb8e3215428f4c40d1efd479e3348706a3cb0fbc8f1c5f10851) (ReplayFast.packedGroup 6 0x15142a180f501fa03ec5f48bc70c7611ea96ec5450a864b4a96dc10722154b6623e84a5091e2ffc5f492d78c5e44da96ac19f0a694b4e0848474a5a30f0c87352cf8b0e4682966c227235d2ebe2d98baf00c94b2e5ee9165176d4b260168bb3258f161c8e952c58a86151c961c5c507fd4a162bd85450a8e4a145ee916520d62eda960c409082e2f8a8f7c6ad02d20d928e8d1d123dd4afe70a8ead081a3aaa95ec71d0d1d1a4638b8690a57715ec95cc67f045a16d295bc23510294ad62bc8c64a567118c957c00907ad4ab633b84e6a54f1a8428052a58b8e178a940c5c5080549ee33b85aea4e30964936c56d044148fe2e88404a427426416c51f98b2601141ea5175860a088a89ec6a30da144a62c985b4a22341dc3955091860a0b62805c6712015369e00e80b09b4313e489e4d878e26152a6bec6c917f71b342624bf588162fd25f2c1d923f12ed617d8cfc801b00341674baf855208225b2c65106812b4627c8400959b016c00f4883a1ca019a401c395072e214c16b856910060e541cb82d505ae15a42b88399003a097431080f51a8a220c04c8b65175e218c5ea8bb9177e09f4252802d05de0e5c1cc8393159a2ed45684b65872a0e5c16b85691a8a2d945d7c863175d2d961ca839705aa0b5c2b485710732007412e862124e22f944418b6510c62f525b2c4a510c60ed404c81f117922ee411f85bd16ca2fbc42b859522312f964298bfb1afa2f945fa8395072e0b5c2b4886297cb0ed46a28c5d013230fc94f8be5177212346c38bc924e2089c11f8b6517de2efc02188570b2a09f43e3906f0411361e9488baf05de30fc5dc809907320e4c5e78bbf04fa0e745684883910616042be8d7d97aa4a7c69a4883872a0e5c441857f25422fee5fd929f1b4d35de00a801d0159358600a8d5b803a02aa6a8c4911a97188c3234883858e220a6a2c395072e489a680c32912e90b0613e82c08c8b19e43224cf980ca33d689285b299e319fc2da4ced85360ac456e4ce78b2616ca664c62f22552e6e87283c68f3f009c1e390e500c9026604c8b9b0f3d328e1128c2f802207fa5cdcb9b047649b2612ca45054a292a097c19b025d2b6615e82a915b1306e2e290d0981712948ba4ba18cf2266a5cdd2ab07d52e5606e87270e8e028a5c8c62f021212c48954b8b89920f5a5bfc011003604ca4d6c04500cd220e1ca83971a764a8466248658ba2024412e48158c1616ca04cc58d01311d7690985b4848f16f43b940998f3e4aac0e583950de20e5c37f8399072645041f484db0132087410f92810082006400d856d0ade163c347825d05ba21146388cbf19ce33e45bf875d19e2220c31382468ebb12bc2568c111a02119607d82e90ff60e268b88864848f0edc23e83d70fba1f643978247182212bc93d8cf0848f07cc1ca8399004a03ec00789ad048e25fa04cc79f22820fa404c86ff2556072c26d847d044e0e24232875d16d62e8440a8ba9095a12cc9568b9516d603f42648b9b0b26214c5bd862708c61fe43ea83d1084a4a945c8888189de2762429c395072e4a8240ac5930af219dc2da8831106e1fdc41687fb16f631745ca84c901fa188c23147fb8af20ba4957475da2820e24113847d008a1d743fd8815185e30e42c985790cee16d4418872907ae13246128c5d181618946514815808a089c23e83970726009403387410eb6202440a83411b420e5c1c992a719f2444482d8d7d10ca317407d8cd2902b089c012816f1007218c5fd47fb8eba089c23e86f1037a12b425992ad0aa21fec012804500ce1cec39487f7100635f426480fd10170f5c2ac84629007164c40a83d7084a13249528d771ac2197c1f784e313c11fee37f92ab0396136c1cb8393185e309426489df0cfe0d04608475d8de21bfc3ae47af87ae118c39bc72f0fb11196113879f25561bc40de86ff1aa22e2c23284b30aa21cdc3aec2390d1d1cde95584b31a964ab41cb83930cbe19fc1a08ce68cbf279428689e888cb1e7c9558c1b004a354437f81cb09b611f4378839707261a1c6ad85790cee277c4d389c10cbe04f4232845118ba1334664880305d21ebc3ae925888cb306c6ad8677072a26cc1cc89870af2009423e8d45097e03f431186430ff6214c42787f70a5a1d0c39689e900d616e423281570d361cda1c4d14107d211f495586f90de2071437f9073071a12bc343850311020e246a88d5b1a9635142bc86770c46190c33b92ab10a6202c11c8ce7212214344f24ca38af216d441b888f905a190a1c4c1bd0de215440e286f90a061bfc34392ab0396136c6518d8d1afa132444786f10dfe1a1c1cb83930711328e02286f10dfe1a1c11392ab0396136c1cb83931946361c264838913bd328e2c985790cee16d44188729102a0f5c21284c9254a35841f789e4910306f43788551038a1be428186ff0d0e072c26d8ca281331e7c04c83e9228212bc0e286f9071a140c83986f1072e1bfc1cc83930d0e220410e821f003215b42028845068a33d42088cec910341cc8a084af071a1bc437f8687037a15440e286f90a064aac0e584db1102328e5c58ba117522e6c5ca867716bb1324447cb5d0a1a2d62440c227110122161b7913e9107339c2648cf09103025495581cf037a03cc44080dd194632c46558cb90e6701142c984c90af219dc39983d691031bc437f8687072e))) (q (q (ReplayFast.packedGroup 6 0x31ec9708d2903e609a42de83bb104a425c3ea827b08020ffc00c856d21e2347426483d7216201146288b8904760882994c41926454c9e68a841918061bdc0e38d290c46189c69f8cc70d960d949845325a41a445a98fd31f262b025437787010c3e07442a081bf0a8e0fa498a53238f5e30dc2a1854707fe159c8e95321803a04b298fc419083634b2982c10702592d762c69140923f15142a1891e8f5f2d743d7931f1ae200ec0ff858d26094c7e9638b5c8f5f2d743d781a50e021bbc2ea861f263e4c8425b84131ae94c862098c03012a07443778545037e150c6b18ca91aea182c36591850762343c59a839d19de08fc0798b9301ba247a98fc7010dde175430f81a50f5e2d74601931f2642104c6b18ca90076182c9918d23091a2af2991c58d07994c8698f8b5d0f5e15042a1826f04e2326c0cd8534a61f4c3c3e4531f8f5e2d7425a84130832348a988c595008608bc104491f922e247c229891aa61735648b28c62a5ab171c12d4c0389564b725aec7af1846300c5ae8095034a1bbc37e8c1f1876104c61b8d9f0d0e19dc253931b099230a260fc4b30d964b52601cc1f18060f8c60c445d8e4e11743b94d91968a12cc61d86230cee1d72601c40d18452d762068c188f5f1ebc9884b458a8a151c2ca85931806459460f47af8f5e4c2c5a28411034a35d46c8867716b9364637786fd0d0d2d766c88d630a8215142a183e316ba350a98cc5450a8e16542c98c5722ca350a90cd21908514ace2af855725654b862a285470b2a164c893cc5122ca34725a2c7af2616069437786fd0d0e4c646918d3f0cee449c9918c51263e16540f886770af20ee42778d2925c22d14310856926414c8e69f86770af20ee42a285430a8e459468e8593263e13bc69483c321ce4b846638b450c4215a40fa9321904a1cb42da822723414c7e2a189e4a24f06942a285471712008c8938c51263b45941f551279a7e19dc2bc8595224d4c6620b87aea61b11342f14bf38a8a151c63491651abd2d162a2854707ee2fcc5a252e18a8a150c97047afa61606946b38d9926321ebc98681a51b3215e437786fd1b2235ec3438677262615142a3931b0992353c8b283e518b62e7c893c043045e449a98dc5450a86151c5ac83ef16891ebe23e93130002000c01580231a5a2e7c6c883e51af6353c31184c90f5d4c666b39319261a45b601e916ca633104c6ca53138a8a151c2ca859318b645946a7530ba62241cc985931326194c5e2a2854722ca316c1f38043173d4c56079844ea6271044985d30b1acd4c46616841118454c3e39685aea61b1034696530b882e348a984c631260f041c16d5305881a34e2981c58b26014276318909ca60300cc0ff52ff8a86151c86e52fd8e521fdc23184610ab20fbc1e852d598c215040df81c70a8641cc96a43d5808e16641ea509b8c46369484d52fb88ea44dc00d856f21e14be62b3825a809f013c87852f18dee1bbc2a085430a6a067436852ef895a4b5a974c5850719367e2a081bf038e150c29a86cd033d364625792dc9b0300fc0ff4d6b8a8a150c2a3840107fe00742b8847a9a6700647424d158a86151c04885d1080d33ee31882da991715042a18bf307de4bba5f9c5410a8e36420d2c1a5191633ec6cf8bf325d234cc2538d151b012fce67d81a50a82150c29a8d9f0dee1bbc9748d3325da35ac2098bf3033a318436852ed8a86151c20083ff0026159c1e652e9a5d2102c6b540c188561b742a540bf817e03043934cfba58a35ac0d286c719161bbc2a086fd0a8e1a1c67d83ef1b23272427189cc99f715042a189e119161bbc37e868725d932d62a1854712720fbc4994c33a58e4a7c0d04ba58b16218a0d2ccfb1b221bdc0e886ef037e071c9788c33034a1b3c8d7929f047e2fcc0d08cb501e62e940ba80dd114906960d28d910d92162c6cf886308362fca97bc5450a864b4297ac351070d4bce18e8340a5e31bdc37792c71aab4a643674d1589920f8c6aa41a58dee1bbc0df81c70daa345494f81a4a5df2784976c4e313c9345668a86f70dde1b4c67d8d91191607342a281bf0dfa151c0988651096212e46c08d33099235548b292ed020e0c741d88340a5db04b401a841717e5345668a8d910a8206fc0e385431866068c0bb91719276143449c4da5a2e2191a67dd2ef1b4a33ec6c8854125e20bbc9768c32a5df4bbc6c8854125e3150c4cb850d1329416e866905aa5df36449778cfb0dde15040df85430b16218c5f99299186605d449d89390a1624d4328893f065e433449852ef8dee1bbc0df81c725de069494f86d4a5df322c1c292f125e6193c94c92eea5e733ec0e685450dfa151c8868319063611dc8b28d8109923552978c385070633ec0e686fd0ca21954326910d25de0c6409482daa5df06fc0e388630341476e06191daa5db1bdc377863f258e1b3a414c829023d4bae38086ef0c3d4ba62a1854721ba4b145f984191b3d1ece34d87b324554b9e388839e991715144b485470a8a27142a189d925d24b9c1f78bf31b3e35ac134908d19154b9e2a38545138a150c4ec92c525cd4ba62a38545138a150c4ec90dd25cf0fbc6b552e58b8e0e0412d52c98fa21d144d652c1a5924b1496086c717d94b265f98bff093219dc96452e38a8a150c310862317d24b86084847aa59315ec966928510721f3c96483c6a5bf) (ReplayFast.packedGroup 6 0x2fe5b088570f8e1f443af83bb0eb22dcc0128b450a82151429b85430a8e273c4e989c313a2222c08f845b099602fc3b9815303b60fdc2f792188b5318fc96085bb092218fc96085470a8a45940268b730b5208d4620463f8a8a150c97d45a9877619dc1df85a90c7e151c2a291650dde1bf434380410b6a151c59f854316a622840268b73008220c441c87730f9e0fdc42b8c5725da2d825b1c5450a8e4c2a5b0c5450a8e449a3acc0fd01f61d64960863b25952bd623e849d090a2d8a026c3e700991d662a2854301ea03f423d92c08b5315142a186230c4a4b0487392ca809b3154026856504764682026c6ef0dfa013c62a804d259616a462485bb0ab62fcc344858f85de2e821f2c0fd090a048a026c04f18aa01340e686fd058e0f9418c823b04450f960278c551b2216ec2ad8bf305d231542ad8bf30af231543128b610f32213463240418b1e16542c9804116e6013c1f285ba8b53013c57a43e58b2a164c0208b7307ca163c62a823b2342156c2b48bf305de0bc41748c4925c64b2a2adc23b24e901062c9858f25ba010411382350b52156c8788ca48ab716ec08b878f0dde151437e85430022006c0fe85690b1611ec34384c113ad01061f285930b2a163c02092cb0ab6315487880110b760ba488d8bf28ab716542c980412596156c62485470a8a459402e82390abb1e3c1f5455b87ca0b842dd4041a5ba01742c985950b1e1bbc2a085450dfa150c2a3804118921a3c947867f13ae2fcc318855b22ca0fac259865f2625156e0e686fd18aa0c6c878801b05b1010697b92dd0b26165437786fd0b76045c0208bf30d0e19dc4eb84c107c63332020c5bb0b2a164c97b92c101fa4b742c7863100822e941b48025022e06fc0e392af033e05cc492811f04721d6462a873d256501062ca859325ee4b042dd80fd004a156c2ae858f0a8a151c971916521e24acc9708c4d0082006c39d92af0e4e0b6c03d835118794b8e38081d118aa342c18282d905ae006c1a8907904494b862ca859325ee4b0407e80250ab615742c785450a8e459487892b3189a010400d873b0e4e0b6c1a88c3d00fe4bfc98c52cb8a8a151c965528f87ca0bbc2dd4ccd98aa300611c878e96c72fcc96b92c096c30be41828ccd01f60b325a2c5450a8e2d8c8b28b6095eb315411e804d22e90f962ca859307ca4a3c5f943e5a5ba164c2ca85530a8a150c1f292c115ea4b5c256862f168a4b8423d80f5143d0f96971858925ba30042c985950b1e0f945b985bb007e07f411c80fd004a089c62a812325664c7e39e875887cb30042c9859507ca315411e878ea62b045c2dd52e3a5c24b742dd855301fa287a96ec5930b2a11f49718bf325ae4b74960848125c14b8e24e85baa5bb11f42c9859525ae4b04242847f0f5e4c4c63092ae980316ec2ca8593189219fc37e86ef0d1e15142a18547112a300407e80fb2582439c965cccd22ca3112600c5930b2a312437e86ef0d1e19fc2a089e90a8a277c26f854313ca154c2ac8547143e4b84645850d26324c4c86e8c1f255e2fcc0148c0118c94b062a2854718b245946a452b3a1e201040334b738a8a151c5c7916516e54a3e31f86ef0dfa4a3a624c5450a8e33ac8b28c48a55f15142a392caa50b0a4c9244d91847a44e26aac44d015d3476837873a984707cc12f827d1085301e042825897674bf45c5c729255d2d663a287dc969f15042a28993932e138c4c94b3589922d6257ac4b125b9247e9608bd8904b0c1416b45bb904a16ec48f929f186d247e4128af5123e306257ac5bb15d71634431491f904a151c2dd854321ba102c6114825904a16ec0cc85410a8614d441285bb033200dc48f88630162159400c90f0923f12d40cc83eb01da228e6b0910a8b7720943d781a50dde1bf45d98c0717f215dc2dd8bdd25322ffc971891f0d0e19dc451860b1785247e94c8bff034a16ec5ee8c0317d21bbc2a286fd0d0e19dc2648483169d16ee57a8c0717f2300c5f481a50e0207443778545037e150c2a39165176e2e2c2dd8bff230a1b2c11f83b11786187c14980f30c162cd448f82a515d22b942298aea8b77151c2a29165176e15dc6018be907764b8c24185bb109a2ef633b8642971715dc6018be9077611f425b8bff0cee4b8c2dd8af7909a190a2ddc59503e215dc2dd4af5834a301c5fc857718062fa41dd81cd0dde1bf45e68b8b06362edc0f88595045a2bd43448bff0cf24b8c57b84b517b24a1441885bb8ee6091c2dd8bbd1a2a2f8a57bcaf517fe300c5f4803b09062c6417d8bc7020e04d44cd819b05da2f4a57acc0317d215142a184b70d96414c5e98bc705be0bec57b8af508a62bca451c59318062fa41dd854508fa13242d788a310621ca43fb92b30ee52e2e2a3854522ca2f745e68c0717f2069438086ef0dfa2f0c119861f0c162e2c11d91850d122ffc33c8a7897172f0c2c9857718062fa45b48045256e20c43948b8a980f4b049748bd8848f07cc2bb8246904b1bdc37788251aaa301a616c2d906cd30a66b884ef1b09301e41287af0a86151c5d98c37185a43742078c22904b1ebc963929f17651ebe3d792c5104a4c8c3d781a51a3a345460385bd03e615dc98f9315094e30a41dd87ad1b214c7e97693158832306284bc4a925ad347620d8c2c904b069499185770f5e34542a18547262a4c7c60193272652)) (q (ReplayFast.packedGroup 6 0x1bb499c827b0c063a549a382bd11be23ac320934511c94d1e99c86030dea1bb45468ab10c822a9c9a2c6cf0a5a113a9a1d2b7051607dc11c85670aca4cf499f930b268315ac2b38701264603245cf80850162064c926906106814cfe2c59336a6734ce415482a711c14ce654082bd11b94cde37a86ed0d9e42e60ce80ae8523043423d428b8b16159482e81f9002200cc99b83a7051608846e8933885174cf42c5905d03f200440199337074e005400985690ace1bd437686fb03521b3c1c2838104b60b6c14591c503920c741a1428b8c061c0c37a87010dda1bec1458291061642e40b58523089d4cf62c5933b8dda1bec34353398ace15943028a450552234c06580f29ba308d46e84e95a04a3c8c74a8e0f0456037497053378dda1bec99ac687068d4cce0768240a663051c106831aa65f10bc846532d8ace159438192fb01e631440648604a6571d243bc532985620ab45325327a64e238415c88d2a64f0aec15e8a4aa64b1a1c5654f219e4208a4706532381920a3298dc9bf13320cbc4f55319854a2a1a736ce6d081639aa7fdcffb1fe14c4e04280aca617110c30252fb836e070c0795033a04a40cc2068e94a1d7159c2b2842f223e18148758402a5e3042c16c4ffb9ce610347fd52e38dea1bb436852e1804e010c98892dd9a3a0192965c1e3033d429604290a4a58310bc8685103805a12943129102a577189407d82cea56f1bd437692b38b161b42937c5670aca49ba957c03b03f14a3e0f180f2938b03ec4e25283856e2aba5d7c0430f8e1f443e4906f0e8a1cb45d7526f850e088400c8258a4cb0a1c12b42dd8ad21594182917500360b7284dc49121351d561548754a1fb0ad487e52258b921012322c5790c89190e2be86429aa30bc46a852198aee4ada4cfc399133d482e24c90e6987b454461e4bb783be2eda5a9c50f16a5481e2bd917e8c7f0ba431f4691872a1a428f2c595257546fe06191e482af055c8df51b983be46e28a0c269228145ee39190cc98c7050c63141e783ce481a42fc71910bd215e1da8856908707cc4214c5f89624a0a05fc0bf18bd450603d85bd0495449e24d83c6a1cf16041e3507d89f2101282bd1c504a904be01d812e9dfb19c49124d9f8cb60c026c8c085010241e26c0c54b245a10aa6b1c01d002a03bc0ca80aa999b057c2814cb58df61bd431e914e991707040dc81a098cb014c0e94c6384260c6a630c1e3018e074a62cc49f094a3bf262bc5950411315631c82da98a3151c06581d2989b0efc2d190d2989307640ee88a4988b07844f44c41926226dc08e898c987b415c4f442f585920bd2600c5d1012214ac2024bf38bf615ca5dbc2a9017649048c448618e2621825d9c0bd0bd610aa5d0c08f09fe10125cfc08504b52dce37686f50d9d2d8e38a868696c314348c44b5382a606060ed8180968b0ca44f44b3f870249ba57acd751a2a3242536c239235d271631282cc910322049778a6d138a307c6bd49c594da01344e28881008213242a281bf038e307c83985bb034224dc5f68029013a2bd41f48b9e95eb01141eb8b5900c529b602689c5110215042a281bf038e150c2848a6d099241cc0d08a390a3614545ab4a398a8215142a18a390a1a28ea536c509138a220497781bf038e2fa43d78117034205d42a0854322e12716440804d25de318457a89c514da4bfc6b180bf0dde1bf46458c010d1d2bd69778c61138a1324536c5410a8a150c4ec850d13b5271697f85450a86151c6bd8d67099227641f789c494d74c941e348a194d6138c536488b8c5e11ea440c04d079e0fac2ad80be8eb3162c11c81fc8bdf004c0ff40bf8a8a150c4458c570eb231442bd80bf08fa22841e190e7188a17bc1e387cd105a16ec3fd8c69212e2202450cc59009a132405f847d0eb231442bd888b18ae01045d987c7078e17be01685ba817f1d64628888b18ae02fc5db85ef1103102462d40bf8eb2314444580be8bdf1d64628857b009a0f3c1f580410a82150c2a380ed089e14d4303816d0b7616a401683c70fa21f243af872d0b5e17bc84b811f01fa31623acc88b18ae013437786fd11422edc4408c5b18c21a1c2f7875924164bc2440c8a1176e222c62b88812416103c63148819116315c02685450a862bd42568c590992220257ac6ef0a821bf42a186870bde197a450c88b18ae06fc0e380950f5e045c4508c5b034205d465a48a18f5e045c04a888b18ae013437786fd1142318c60f8d9f0d0e17bc3ac48a19116104c62b4759894e1d6498d488b809a0edc0208d15187a07cc97f8bb70f5e16a444592c518c615dc2de88a125da12cc2538c6918b203f4264862324ca118a450d2c518c64bfc5db841918a1222e97f8bb70f5e045c62d8541037e071c2a192ff176e06840ba91708eb3132462c463f81f618948bd87fa8bdf19dc63445a988b614de29b849b093a34fa29bc48508b611f496b849b1a51116e2c6845a899700944d6445b88fa4502026c04d0af62d842ba8d80809b01341fbc03f20f901361fb85470a8a45945b0845b009a2d8a22dd29f258a4abc05fc40d18ad01362a3854507ee45945b083b5017e11f40268b7310ae1f243968041256e310205fcb5d017e0fde02683ea817f16ec0268b73008218fc96083bb15ea0fdc01f80be87ef16ec2d48bf30b162bd431f92c1077601345b98041079a) (q (ReplayFast.packedGroup 6 0xd4c16d40d181a2072491740d18e061c0437d81d301a20c729a2cb03267b0ac447f47658f461d92676cb0305322b52485cced12160a644794add85560a5c56e5329a652217446c50eba56e162c2c68231268a08e40fb933d26920e9c4419355056a22b4460885f070a0e0405790eb116e19042ed9032a6ab0a7415a934f11554d2e15a82b311654d2695b8231267a4d1414e82b5056622cc4bc909f83ee08e437d909ea68f3b9c62c8f04a68b0abc15a905d267a0d1c1d3932d114d4d063058f06a66f1bb437d868ea66b0f9c26d52a380224a8a97ac13f05b529164b8896d0577138c4b442a3948a0a8c15d88dca4df217c09851c5806a4d127ecc95b05462502522c8d305522912715c41308513836041818d016137a645482a912b537264b182a712b5356e194895e85a30d5c04691c4846325bc37682d104620ecc9a688a905524d3c4ad428b91520aec4a0423185a208c4145858b0b1a4adc74c8dc9151207dc4ae8d5b1bd21f6e3ed8fcc9ab7356c6f4c32f12c5356e2b385651f9a356c302842f08163f626e4c58b0df61bb434489709ab715a4076843704812a264a082b912c51f6e20c8e6485a308c414592b715120b443ed823f03ee08e41d38883a6924cb2168c7db066a07dc11f858b0b1a15a41688e031c1a257493793451ab637241748de885a31f6c11c82270b1622a406e82d11d2641a471580272416010c441526f883236f2911c19b02612a2695b823105161f6c0fb823f04721bec54486751d32258c153909f12b542ae042828c9e4306742624a898fb607dc11f82390b161bb437d8f210d0e1bec55882a71512427e9a092f49f7706745b94f218dda1bec343934a9d33258c631c2bd11511f6e2c58569255e07e482e8011002a00cc6318fbb074e3a643ed8e0d1b920ba478a8de88fb715a42c5905d03f200540198c631e424cb446982a311ba180c3ed864111ca217c22747db8b161f6c20c8e929e43037472a8f1587020b6a74ccc630ad20e9c9968f15066e0b6474c8de91c1a0ba46e44f15a44623aa74cc5690aca088c16c8e5501ba234c1148f211d320ba478a4e559d26387c1748e549f7707e401980150022417437d9327067a4bec99681b903c60e1c937831d213e4c8c525ca4b054e0ae45224a4b94960a8c5404c63948e0ae415182bb151a29ec0d488de959b16542d942d1870a02ba145c2310c1625ba118d2b7051625bc1688fe50b161bec81f856b0ad2159c2b2823103ee2b344ae82e305de3eec7818107260e497c16c909f06a642ac631920f003e18142178092959b162c81f86fb0dda1a241188fe50ad22b347489335219a06e499b831b0476382c06e88a8a66f257417182ef1f7601c47815335a6b24d2c1979346959b1bec3768689159a4334992c1e5015d2b3681f935926ae4d2a118cfe503f200ec0198f031c160bbc1188a4685a3162c37686fb266a089c11c823f1e3e382c02182d1152e2b3406c93250b1640fc83a857526b52b3699a823f1c16162c47480dd266e3a42168d335047e382c0fb8239044e162c81f907526aa0b441d3932d01b23c7c021857526bd0b469aa933503ee08fc11c856b0ace159437d936125f64cb40dc81bb03c60e1c99e92f50682181418e82d1085e10cc1a8809315994d869aa9335047e382c11c8f1f0086162c81f907501b2089c2ba879f08fa1294781819702614d7e074935d1e0612943cf535d8e061c040cb908ea6ab4cd411f8e0b04723c7c02181f7044e162c81f90750ad215d49aa8e9101ba237c9ae833b26b623aa9aec227207e4cec9a5935b8c821e7a9aad03f26aa0cd49a28f031ab63eec174895c9ab70b5c16c837f1ab54d5681f86f50dda4cec9a5935526b3237c15e8a8ca6af1bd437693558c824d5447282bd154d4cd62c5903f0aca1bb437d92af03f24174781801100663a4470580dd26ae4cb40f49334a4df159437a926f22ea0d9a9abc8d311be08a41748f1f22ea3eea9aac6cf26a714cc057532da65a4d460e480f285170a2c4b74e95a24a0192529c52d0d9d0a2e95b828b1d2a294c985c03300ea07e2529c6fb0b161bb43448e95269a16342b3856526a2294c985824125f61bb49a6858b0df61a242c685690ace1bd430180c9050e0834079910d03c6399c1c3836705b2413400e840294a707e452980130b5a292c523832f0886399c201904ca6a3162c3768e95269a15a42b38565006e4174120930b086f1bd4376820d050e1b3c0ce8387086e02c29a6c1e92199294e55882b914a53a56376858d0b163a549a683b30df61a244b8844f085e40cc33c904d1ccd4d3e301844ea69b162c37d86ed0d1240b49a5cab1267f0af44754e958b161bb401b905d1d2a08ec99f86f50dda4ce4367819d21d94d0e46f832f11d53a56376858b20ba00dc2b482411d2a4cfe8668193015d3a5637a86ed2672083414386cf033a02a41c38437803a020c616428ba56e159c2b2828b047e4d0c1d3933f1d2a06a407984370c093a56145833b047e08e42c5858d0ace159474a8605269619dc2179032a69723ac1548a889d2b162c2c6827b1d2a19dc4b8533fa56e4d0c99f828b03ee08e49a4c5670aca4c2c2b39323173e02141bf80b0a68b065c6ad812ca6874adc145823f0472162c2c685670aca1bec9a1933d268a4c2c97ad323019203cc1a081b903c64bd418e53458dea) (ReplayFast.packedGroup 6 0x2c2544c5f912de4d7c544536387c20faa9afd35f08964db49af86ed269a034437d887b12da444c9b180d1068625c415d8efd21320efc2359112a6db4db4225935ea6df25744b3811d124d4db69b4936b81a221ec30085fd26ca15ca9b4c96712e24d9e272896ca6cb192499d53638c961a1a437c86f0ae54d8623584d4a6bf17e48f952f58ae64ace2359098a3e70a2c4b751ad81ae074a8a1c1e106f2450a612c3830da1299626d92f509a9296e044825882af055c8f991be829b258c197895c81a3053422680d091db16342c59024829b23b40a680d1115217e44bdc8ab053222ca476c14d01a217e4476894385620a6c4bc48ed829a03442fc8184854314ac8d6418592b60a944b1414d830a053445641859286235c0a688c101a211241508185029a03442fb86f5116a22f443e887fa1f6229243ec70b03b602841be851b0a96205c40c87eb0ec6478c8df818303020fb445d811d0296141429388b685430534454418581a205342fc88aa829f14ec3d9414d829a0a6c06889430bf2053c46b8986829f053414d80d10bf225cc4a1822701c2046e224898281c317dc2fc897b10fa21fc2f2870b21f624a40ef80bd013e0df428d8d810a96206440e876320ca053c08d80e0829b0a840688943029a11244b6414d94ca235c4b8870b03be17dc4b2895d10f221dc05d82270dea1bb42f2809d0a36152c6c08817103220743f5876320ca478c07083f30bc2046c1b492b2823701140c2814d02361c9c39d89ac91af1bb437d88d586761a3a150c0d10bf2256a14fc2a111aa0a7c155829711d90a7e470829f11b9235615088d311aa0a6446b42a194b60ab415b82a11501296e61282b10536296a9aec1470639250e068935d0bf2250c15682971155250e2fc88a70536250a9aec0d10bf24d6e4a088a90542256a9abc985052e255a9a4c44b13cd3f667ec82af053a250a8c9c1db0a36464c8cd428b85160abc15a88a68f670e3c3d95345866e1a2253cca79052e2bba5acc045250e2d6403253398dda1bec19d8688a65b1b348e15329836e140a993c9bf056222fa98cc52d09894bd60a08478a56f070418e473d80ca1cf4395519b83b60dd48cd41638a0a14040b1912aa287146c8a14a4b8e26450a068c58701a123a6485933911d24c6455742d185a221245258aaf053e2a1a941c37d144d49964b1895b054e25ba855d0ab137e0a644c252439d2a339a875c03526b9427e38187010df60c741ad81d2a0cf0f64302504da09a399c72d840b1cbd34767058e07082636f2623c16902c211e241acc47106933b60a3831a94cb43ec4934a638dea1bb41c186d494a3419c0704903857625c221bd02f1d2210348104353821e0d4a17bcd1d26210b464248a4b14a106ae37a86ed0da9060e0c181ab03090a8e47982a314a223a41508a86846321749938a51250623a2068c23105ee10dc67680d10dda43340dc934d0df6162c11d868906360b443d18add11820ad44f547a3a4860ad484f42d18dda43aa068c23114c64adc17b843719da01d437d86ed0b161a2411d803312160b4406889030f462992068c56b0ad21bec410831b01a24bd418b4903a4ca240c9a24a6595ba2992932c2b3056a3cec480832511ed298e118843714c633b27f4c2b3056a241a79dc2b3056a2432531c07514c534ce0b0806c94c708ec485802f14c600bc989828c99db435c21b4add9fd240b433b826f1cc910de17b8231256e1bb421b8add219a4d340dc8ced04821bb437d858b0d1234cc79d9265213e08349175265856a0a74921820d1155490e46088ad064a22ba699c5670aca1c0c37d82871a664992676cadd0dda4d3447986030766113a56ecadd0482159c2b287030dda1bec2c5868924864cb40dc81e3070e4ca46768f3b1a670d446998258a6530834143910d1e75490e485820d050e1e8c9a28f3b1207490c15883211205490e59c8325162d3cee9928e6704c23cea3d1c90b0c060acc15a890111ee24341928fe90c82241c3d1844e9fd339a41378fe895bb490c56e532584de098c719524385660abc4a5443785ee1bb421b90eba19a4d34992509f933227ac19289a4886f0bdc11892b720ba09042b485670aca162c01b84370c0a110c485c90b05660ad414e88ec99db42ac84f8ceca1570acc14e8978a13f26fc14c832f15dd2b764ab82ab137d29de02a822294d3021c0564a6592460ac459c42f793e60bda479c8f3056a0a7415788d490bb4ca442e82b3056a235a531c0cd015927ce11f90d6909327cc159829d055e296a3c6c78d109129769aa89ea94a705a41b349f395ba299414c8a5c9107016411047ef815a1fb606690aa8eeb165498887750b650bde95b85670aca1bb437d858d0b160bdc1f58687086618143f683a7035200dc82e823911051fb684f834685ef43ac95b823126ae10fc17b88be8f471bd43768a5285ef16341f583cf0b161bec37686870ace0c7c2f287ed13e60e9c19a89eb1332217c4ea83690c8226944e580bd08561fbc3d182f705e60474164893d06fe26c24f9c2b1137d1fb615683692652298c5349349074e02f421587ed0ec60e14291885f13e629dc53781d724854d260fc905d0026100c9a453578b1a0fac219844ea6ab279c27289d4a693027c73a42d183860b4414648f3a692236414b88f2a6930a6c1568a5ca45f22fc14d898486a7))))) (q (q (q (ReplayFast.packedGroup 6 0x172c12b4139884e17e409c817b035a26fc4f382b1089622fa0d6c17b0272109c15982b5137a112c459417ba1f604e42fc828b26920a2c09c842701a20abc0bd842b0dda07a41d8838106d2180c37a85e50df627a444889c9132e25544d787092226499c29f90eb1346196c3d982ab13c105ee145842702721bb49a6831f03d20ec41b482af0702112c4f48997127625544e989af21d6190408e815113460bd416487a50f421da43d387b11b3e0d340d6826102f50a2e09c85f9084e0a2c4f589e7127a22fc87f81ed0766075c156809b06d20c7c4ab90eb134a26641c089b108de217c4ea446f82a2190408e82f50eca05ea145c1390c06109c2f282b50516230445e88b521d61c2487f853f115e0da432d88ad070222c43d988bb0a46470a215c52d23850aae293846f246218f20d7c037212504e62fc842701a211c40d789eb027226fc15589570bf217f430086fb120610ac4d2832913321c2c2a4914326aa4dac49e442b913611aa09cc5f9035e27ac09c8471084e1bb49a6842b00ea0d0c27289d5256611ae27189dc88571bb40f483b10bf206a404a842b21f624f2215c70b03b6146c2a588190ec6466c1c089b08607416471841af8272109c37682af05661c3c0d78959138201d40f481a90762025487d8381127e464c4d941af885606bc88680d1084e17e4238813901920acc21581af0c0626d4157894b00ea17f437a8341060624c40f180f32582240c15085db13760fbc7ed4303884e0acc06886f50df605b427284e3136e26e43268a8908d6485c1c3863d0d9a0d444319325205906be215870f027211c431085390bf217f421380d10dda17940f4934d06860ec418f807506d206a404a890321f60e045cf9323040213c41c7865b035e24ac4398871125e1ecc93585db12721eac3d4882f104e183c34c85a70b561dbc3fe84e509c619dc49a845f0c9a11bc81b41af8cb61c3c0c0c51b03b6152c40d88190f521d8c18181af030113c64969193133910ae21382b3055e04e423885fd0c02034437d842b1296226c27189b888571bb446a84e509c6253c9598950827317e421589eb085604e423885f9084e1bb437d88bf056226fc86681b90a92138c9aa8dc913b910ae21382b51182109c15a82b3027211c437a86ed0bca10ac45988af219a0eb40db88ad06d2196c3878539070222c43d984e5117622dc23785270a0510ae213934b21d60a2a09cc5f910fe27ac43f85f9117e1c2c43f886d08e2152429c85f90c06179437d81df134a272c1c7865b017a138c9aa89dd26c211ac1e784d90856360409c81c10fea1fc428487570dce430427889e290ff109c15a88c1084e0ad415988b30e1e109c15a886d063e11c437d88af09ca138c45b88b908d6136409c81c11126235c0ed887e91af152c28490c11176143c43f48938dea1bec40d87a91b3e0b1c326863c90db21b487585f9084e21d69a5932690db17e42138739851622fc156895688e311c439c80d122260ef41df807507d51ce60689113084e17e444982b510d911c60689113084e17e444982af10e9109e39c844d084e11c49ad88d703094d6e39c844d084e4d6a9bcc03501614dde3dc87c08e731ce44b7537383b20de41d044718e7211c44b753718ade15c430249f9954e2a0c15288e488e3112423849f793f227dc1b78a8a93f30de41b589f888e31ce44b7844d084e11c40c2c185115111c64b8847112d9372623584d888e343ec238936890f706dc1d844718e1614e439c842701a225bc454895b10f6249c2fb81df0176453c4b282bb08d611c440b87358a36152a238c3910bca1bec3f591bd08e20f3c39a813909b91ce621387391b914d9e11282408e731ce42259367084e1ce4376937103d20ec41b485e50df64dcc46a896d12be25c44ae85390e1e196c1c089610f6625ac29384e312d211a491c81c1026d4d9e9b384270e724dc49b4537589ca25c29b9c4271fb14dc692b8fd88cbb05441b9865ca6db19445b1536b8dea1bb4299864d0d9d4d9e2258738a6cb01d41204a898dea1bb45445331a17e426290bc90316e527d615389f497e72a0c1538aa697672a341538a7a95131b44481c5c10bc5235619a934c90df17fc5f947399bd2109e2fc896f084e112c54484270e72235406886010bfa4d9443748d583da495239cc42708963a642138a890c0643ac0f690ff238625c4384896512be257429f865b0e72249c45490b910be25744b392230d96190446a4739a1fe0da437685e50e7214944b087b312d5235608e809d1c4511c637a85e50362052c0a9842912d60fb42388506884f109c4b6489b841a0f0a213d36b12061c3c46a8a890bfa180430180d11d3203249b886f50bca1bec03a896512c625c40f0936726c211ac1e784d9038206e407992c10a0e25ac28683ef0a9648b4213486f90de0af444d85728787051c18e9099078618ec2b948d58dda2a2437d88d512da25c45d982baa1d70cd490b8821841a20825d9ca8911ae25c44b6937501a22a249b686fb26621bb43019373176607a40648075076206a41f190eb26ce11ac25e86cb09812ece29c87090bca1bec9b3846b09b204e40e0896512be22a41c7865b03be02f45d98d810fea1fc428487570dce4304278896aa6eb0f3c9b9c0d126da1bec9b09367a6ce259a9b8c87b0ae54db643d9112a6630cd4998535f831e) (ReplayFast.packedGroup 6 0x14e424284e9275a4ed63fb8804a7671cdc9d653b190121f6294dc53f0a7a4a6a9d7c80909d14eb629d853d01fa11829d5c04507a54ea633f85b8a74f1c6c1d6424984d60d2c13e8248a74b008c032428181860a02525c1e114954e8e324864f10dd4e861cb86670e0d48fe048923ea08f411c112523586b248d29cfc63905ad4e7677f8ee908123bd29cdc6370c661c1a843d08719cd4e66940908d272f033483c53958c5a18ac38353938d460d9a584c1dd05620db41d14b078a8a150c2a38b071612114c58253918cc619842b9538f8e3a45ac33086490d114e363328686a7170af41d253898e424d329c3c6a10d3a1bcc5b186510c9e29941ee90d2a70b1c543675383812a067a9c0c1e325964dfe36681a0995f32746578c9909262ce29acc64916c501ae25683cc80d3199426d400180d6000403447f38b021fcc3128da491df3e4c2498f80854b0a94477533d8bd604828d9c59f0e0d1ff62b385710d3e1ff282ac1dd2329222e262888b09793fa60ee83a2850317c48f191b305012cb69ac8a96959718bc2394917922e2cb415e82b11579245e48b89069247248c1588aca96732ce47f48a9106d62a7a7f4c37706da2bea59ccaa720aa2bfa48bc91705662392596caa71fd22cb2581cab11e762ce247bd33d16060ad447b533d85664cf2970d2e11ef63e4c2528eaea6fb17341ff537b8a661b5a9b5c6f50dd2187a9b0d33121414d7e37486f30d0d4d6e8ed91e323671ee43c9412791020692090c71123660e7a001c12700060482921c0450c1615dc11a9242a6af45ec0dd9094a6ab03f407d8fa882f305d40bc8ea8a6a30efc9a84f879efa392c2068f86a24f00948934d518afa354282cc19920b123b62c388eca58319a49b051bd8be246f2905c02724150a8635082a099db19c467648838b46220a922c5c925811ece1c1924488bb0eec22e43bd877a1eca9a8c59b0ae54d2e27c8d32a69319ec33f8f96a42f134423d5067a0ce126424d8eb492d3137c4b4463f9d663e547aa863f1f31457e2e483fe90d321a48af849b09023bea5aad21716a94c9e0e08502a64b161c0fe52e1a5c23ad424f8eaaa5c3128c2508f80a5630324079522d8b3a087a90bc9d523ef137c4ee51678e1e459c30a51a7894e2d728c7c95909c6254258ed18f074918162cd84330c09286e50d8b1ca32b469c8c7d18f1f6d464e242849720693be624e849509063be28c0c1672501458e2c28902a2a309f486051439d823b3c2468ec6a26703f42478a1ea18308bc9705093a12612942478fe0a1273f442488fc89363149c4d850679f0212747555059806a12ac8c04ead9d5a3abc2048eaa9b4f00546d34083810602c221cc4390165278e31d89e2963b2c745124f279e4e09a47ba504184ca41047954e759cea416258ecb1d06ea2ab26adcd5b12e125fe4bf893e9e673ccc4e05059912626f25a2cb45134540de77c848d1dc90e9638883a49e673ccc4de4fb78e2218527cdd1630c253cce27289b694373ccc50d836d13f93cce1bd836f15413a3e8a8846f88de274a1dec3bf077a0faa73ac89303b224ea709c113098137262cd90669b3f1bb42a885231a67172421783fe95fb149c367485b83be2bf2088ce750222216c20d8417201d2bf604e851b2329002e00583d695df06e42a84ae98a5a1b4a572c3d909b92b6e3af883a95b30cd41d64a898a5a1b52152cad9165a0a9457248ef920e245c15388ee94a31c4c8a14a1da45a152a50aca510a9528161ec8efc93c7044c23c49cb8a461b3a4d7c8ad11660cbc4604909a5622302478c9af121223c24d7c9af05520a9459949af95b60af4574490992120a9c48d48f5935e23d459c82a515dd23d647a9132935f26bc49149b188f613024d7c8f51219267608484ba930b42fc98484bc9303030c141497f92620ca449647db8fb63f924bdc1651a6525de11f823b0635250e84c83408ffb195c367446b93d611ac4f347f192861ff423587f092871ff43f884e313720a9c4bf48d7881a3ba245dc69916062c7c1b98a268feb1fd449f405b818e016a45ac5932431226e4d28329137d224e0f081db126109762e5825c9123130429a487f803a0b6a43ec1b926a11ff63fe89ea8f4b15943d2486d85ca3e82413cfc51d7e0ba47cd47fd93820a9c4c347f5823a275a3f8c9e7137a0a9c4c147b39d1e166c1f547a58ace18123b2c65516e51d5e0ec837923ee4dca373c37906d6281234cc699142a0dbc57e469986f20dac50e463d8b92100a040c0830102074a307c0110026035a278c08326bd11c62e58258827303cc06482d0823702340e940e1884e04e408d80e11fb24d5a070c0e108961bb407084270272046c85588d508e207a41d8836901a2179487d838102f613c44c28973130624a44bb89750e1214e432d82c90f6613944c0897d0a4e48c448185db0a363eda278d0ab21f6179414e89a51332279c49e89b10cb60b2429c870b048a1ecc27289e313aa149c918851b1e6511c64f5829d130d11be27189ce85eb24ec08e899682371134070c139084e0aac070829b053a230445f90fb115a229408d88bd21fe0e0405788b102f610ac0508245116e04c408e8e12823743ec45285f7116a1bd443e40e18272109c4c388ab056a261408d88ab084e0aac15682b5130a03844b942ab928625ea145c05d07d506b61318e3882f7)) (q (ReplayFast.packedGroup 6 0x1c2449f86a901c217e44f58603139a17f437690c913ca0ffc1f789710bb63e22285c6a90e1224fc37a86ed112a142436a86d30b06499c88989d70c5a142c4f246a98e1224fc070854906d20e1435489c08e13146c4b881db01c217e44f585e50bb6459a354c5f913d6179462291950bf227ac2ed89708cb7131483e84c08c2312cc269c589079911be26983e08603176c7db4297817a4692141c54b23f613da122c40b2105056e87d893502b622dc14b894f12ce026c1568245132202bc1be8e40848b056c45b8297129e259c15690fb126a026c14189d5048a275c098899108de0c0482e81fb03f215a42f0858b002a3c5472a8237045e1c8471f8e2722f20cdc8ac446f852e435a180c967052e253c87d815b116e0ab449a809b20ba36ca14bc9670506275412289d70e420cec87d815b111a02bc14b897d22f24d5c108938e852f0a5c4e990fb126a146c0ad88b701360a0c4ea824513ae1c8419d83ad0536392436586cd2672478214bc28308922752141c96721f624d414189d313220df40f6815b116e0ad487d8935013609144eb872123161e2c2a8850921950a0e0ad88b721f60a0c49a4277817a1e6a122c15b116e09144ea896721f624d413b89d30507146c86a837d132109de12289d502b622dc4b382b521f624d404d81d704ee176c4a785ad0c26211c3a980e3017a10fc4e1427782b643ec057824513aa1c240ad88b712ce0ad487d89350136075c2ed875512fa43ac87f8e4d0d9204c44c886cd0702393c70a8e4905d2145471e923113a10916224815b116e43ec49a81d712ce026c4e98245103a419413b897d0bf2146c40c8763233626ac3f4870b0e4611bc8bc85d50882108421189c327320f1405e83ef142a274402e86a9216e133c1f54277853602ec07142458e161cd2101c7230759056e4b3815b048607a410180c920f21bb48668277040607a40ad8243019241e437683b1070226ac12289d7233e275438480e10bca4c8c100899121d6268493587ab105e176c30a4203a3ea080c0ad4245a4ae1c840f4828324ae259c0ad824303d225f412289ab070244848a983ab02c20cdc16c856903f5080e1c0897d048a26aa0adc15b0e36080c46a81e90507433413bc9f304e741740d4420382b607a486789d7089a27544b3815b0e3623544a7897d052e17b438485ad21f624d44c8837d0bb609cc3c6861082b743ec49a8393111a268438d827713aa056c9a6899106d20e0418f89ab02a20b241a687b50f6e1ea43c8921d139e1514141830105fe06cc100915d12fa080c4a792570cb61e24383866d0cd245ac30f47898bca038413f465b8d6e4daa141c71b04ee27549a6831f134226440ad838113560b2487d893502a20da41a687b50f5248744e785450f6e1e441c986590cb6275c92b894f050625f42fc91790d6e1c1a13bc9a11a4a26ac4c882c921f624d40a8896706ea0d343db87890142176c13b4d258e3607a41c083b085fb15ec3cf428384060bf417f81b30dc60a0a68fcf9b23113416387912282370954044811a99ef0cdc333868e99a3424c8a14cc59ab6258a64ec57f0af6160481f4c85a1321d4263bcefd110633b2625c71d06721a3a60ac66706312f568a7861e94fb444410448b1872e0e6453d82c914f90b364588d35059a310c5ea8395223e104c68f42cd916234d464e8395072e0e6463b82cd04c629fc53e8c1514f6489c1648cc4982b32146828397073229f41ca8a7f182a312c66282c914f5312e37c83950de20e5c1cc83931896214c6928d3b070e12443678533150532161cc839514fe1be437883690696331442986d0916332741ca8399072622c461f8c77059a097c62dca8114fe0dac53d4beda706200a578c2fb15e122c668283b5872a06f40e28393258e0e1c94f937e859b026413e8c7684174224018813282f3077445e417782f238540bb8e4080f3165417d822d0b6a20c4837879904160024166404791620fdc69685bb005a0694020857b076a0f1c3e387cd105a011c62d81271b3233443228cf7047201e46b38d15258a32141238d9480f310342058bed230e3652023c3f71a5a1c040e885430a8e080402380790802359c206840b00fe2fb46ca9285190922c62dd83f71a5a11f424c848f1af63662023c3f71a5a16ec01688b1076a07c43939317008e353a6bdd2d71af54c7e98f8066a7bb037492153db8a82151c076844ea50f132494348b181fa03ec4584cd18c4a188c458ccd125ee35ea457c8af11620b2445652158e46187a289c51324294f661c0912c8ca7199426a464b8ca6192c2b953d78732180438353b7805e4eda352c6a507821412666c1e9075518b6316862f19994f560b486a908ee1ab41b153c99b06123c69b43c18782160c9e453d3893a30c29e8c03d07994c8624c8495090634ac27c8d26a583004c990450788d24b0492884d70de619b40e090630ae60ff428351bb8d42141a354c16923751a9635286a90ae51cde39b83d2a77316049dc53cf806e02a29e6c4951a554f2e0e084d8a7634a6c9d892aca76b4ed422f53c98b8a15ca9e3c48d08be1fe440392aca78b474c61053c38a7e14ec03f85bf07f14f062b685e28c8b0bbc32253bf8e3e4e32956c53d0a724ab29dec16d015d4eee9d787cc9b4312ac6d053b9891a0f1c8a2845f8a7614f4311845ea76f021c00f53ad8a7a) (ReplayFast.packedGroup 6 0x468a6bdd23507521c1a6b3c4eb1ab7044c84c4b03960626926a7c46d1a7705043db4d358e2a1a3a696c6490c9e15ca692c1bb20f133de3908cf6849700cc1254b0393320c844df49239606248c79d933e990b321476884991dbd321624d849d1fe5317e90f908c988b463c4aa4ba18cca19c41a14b718e3644f2599cba51e412bde7e484831fa129d677584951dc928f62e7836293bf167c33283e0800f098c003424ba2361a32003c27d0b7a315c003824a939f08fc93a49b781a207fa4d9c7b70685246e27c84c091b312dc91148358b8e20d21dfc3bf07ba4bd244acd910159223e06580c5080522366c880b0849b056c4db400d86960034126486784fa0d2c53f4835a5aa095c04482929057199434747ff8e2a4d7c36847dd81920a4a3dbc66509b11d762ed851b22cd030605e80c08d371a6c3ae464b8c964e3232ec71722f101e631282e300f1000e8be80028b630da47188867208113ae338935c87a313e44f142b79f32393c1348f2c80ef0adc03b83f7083213ac7ce823907a113ae1fb841909d63d422adc595257113ae20c83f700ee20ec1138fad0aee182c9d442b788320fdc03b82270e8a0adc6f38f5107ab037400042b780ee10641fb8fad0476197203bc3f7083216c46f383e71f4a3eb403b8fa9056e3c4c2bb811f0ab63ec21e8cf13056f10641fb83d51f5901de20c83f71f5a16c46f383e71f4a164c15b82cd198e106c7d584131f4e13e43cd810d0f1a3ec433b8077011e2e842008571084a11e423d847d098e0f443ec880909d501de1fb841908263e9c20d8fab198e0b3415b84f90b62379c02487b7080a0ffc009844300ed1ede20c83f7059a0adc2d88de7198e104c7d3841b1f5613e43cd810d07ce3eb42b6857108f63bf489c865d9e260f561ea8f508b630adc20c83f7059a331c20d8fab08263e9c02e85b11f5213e43cd810d07d610b420083ff011e15c490b81d28b6310641fb8fad0fba0fdc20c85b11f620eec22880231f5a104c7d3929d085a3cc432e81f300f63c4c11780430ffe1c9c9aa87b68fff1cec03347b7a30a3aea2d8c3bb08a210641fb8fad0aee104c7d386230b623e9494e842d1e6219dc32e8f130b2a08bc1238e448cbb32148b245b188320fdc2d88fac812f121404b42b787ee10647a8826f08363eac2a781bb08263e9c7d683d51e260adc2268441211a45843ff865d07ce45949548de72142037419c87b71f6219dc47547ffa2d2220c11083eb0ada20ac20147b7a2c24aa484c84a926d10ade1fb84191ea23eb41ea8f130c1615dc137841b1f56104c7d382b7044e197494e8f310f6e4ea411c8f9c8f6f16f441a465d84760faa1eac3f70832182c2bb841b1f56104c7d3822b0b2a16cc418877d0e5219747988091253a0f547d242b79ea206e48b487ff07ce03c47d287b709f23ea426b84c9123629d404e82b7147a079459947b78f6e20ae00980768fff3eb47a88de707d6460c06e8235253a10b48b2888311b242649a591a287ab42c41ea84c9084a2b447d4478d89521e323cac77f0f2a0b0a3eecfa50b631ed47a842c1a24a16d2103c22b0c1609bc2ca85770cba09f43bf90770e5a1e5410385b106520b023dbc4050f5649b23dac02327b913f62e684fd08091eae91f914d08011ea69d787d88f37022c21884008e6f13f49be43d7807e184208fc4c90b2619dc2418623023e00241eb888f0fb1158613e8a7c823f188c2be84c90cee118c3fb8af6812f03f41dd8029008a132439b85610ab20f5c3ee875f0e8a003c08f809700c51cde07e8029008a1324231879b0ffd118602284c90e6e11823cdc75f0e8a047c04e80628f1b18bc3c5c4f908f1144e106829288a7114c37085128ebb076c28790f723f613d239ac2bd11f51c9625c81308cbb09f48a0451d8b2a1d72285c39507262dc21a6c27d26210bfe27c8c5e855b0ab44f5865d0e6a0ab44f582ff23ea147217fc50b019241e4121829304020ab44f5839906d21c944ac820d134e1e2c87d934d07020bfc49f899b063e08f44d98151059206a41a68d910f6a48d43d4870724b215144ef478b855a1d3e28e89ea8e6b0ab44f5871b0a39197632e88c085ff0da428580c920f2090c14990fb269a0e0449f899b1366054417f4725855e25c2156c2ad138225c4158844d11811aa62a291e6855b113415642ff863e080432c830d134e0b241a6882b05fd0ab64b888c1055a2564285871721f611244f490eb0d520e0430f89a7133626cc1648e77127e1c5c28583990d9a02bc28d8e53008e4e7a354d3a723ba06ec11c82928cbb0ad44b8451d93820acc4b8450b8cba142a288c47d02624b82285c6a9138214441c28603139a230405e850b13d21aa44e081ed0a2224fc0eb80e10e4a038c3a787630702266c4d9851d10be275a354c51106d217e44f58603139a1794388865d11820af40ee80bd052e3fa431687c10f7238aa32ec50b089627a228ec51d0cb918b615e91948a231aa44e0850b13d2180c4e686f50dda225439a85310daa1b4c933858313ae444c31686310f66266c4d9836b13ca34cc2888ff68e6b17e42fe850b13d21aa44e0893f13d61c4437a86ed12e2038439a86d50da61e262c185e28e6b0dec284852313ca054c384c0a117c91aa628590ff13d1142e07085f913d61794354850b0e1217548b381df03c223048fa89c08e13))) (q (q (ReplayFast.packedGroup 6 0x2df40fa86250ff621343b983f107ea2d2225fc5450a862cd21f9cbe314721e7c20881a50e0a12fc09385bb25de009411781f1008a0ee42a08547089e0364032873b0e5241bc8fc8c5707e609ec39392df01fa4924656827d190512fe25f85ba966b13bc59a44bf94721e7c3828025022e069402283b90a121bbc2a085450dfa150c3438c3d08d6197c25f86770b5a4bdc8d98cdd0e7607d407d87290e4e0fcc8fc4be394721e7c204840f0a121bdc3778d3907c635645f186ce97f31d0c8d94be38a8a150c9778d85185213244ec4a398a86151c9628a3907fd1e7e0d287050a82151c5fc90f11a4635c420b857b17c6113c9ed80d9172632a411a8c371902171c924827b0bc643042c1879f009930de0d282350af6454402688810f3f01146ba85bb09461e7a5fccbf90a1215040df81c70a864a7c5f187af02ea045c0d0917097f306943828bf91ae24f6c1f18b931a8632a43058235186d4c5e2c285e2986f06946b88577186d1c1638086ef0e0a187a61bc045034a01049ab47058e0a151c2a18c3707fe14240df81c719524c5c691844d07d22e4c94f8be30f5e037408b81750342229298bc7050a8e150c61b83ff082e4a7c5f152eb808601140264705a5d61024208860726aa1c141f4929f17b11c1694f81a500821c1438086f70dde1bf45e1891f16d20f8c11a85a517ba4c5c0228bff0af24d5e2d988390e8646cc2dd5355834a104461b929f1786247c2c283e907c615cc5b48bdd046a16ec5ae802502de19345ff4c37986e15b42b8916a8c8f011432352ed9a524bdc6634c378dde30da878c415081e348a61bc5670ae22f525fccc3717f210446b84c378836103c5f14a398ada150c2a38d6b21ba10049ab801925da43c451c8c3708362f745ff8be90afa047c0d24c378a122fe43d78117097d28e69ab8509037e071c25c81a126aa30dc6c28bf91ab213240ba8a38a6ab14240e381bf034215042a2841b17ba2fa4264935513b54d5e9ab8d3908362f629abc415082e2fe29aac51b147143de28690f6a21f004c8874e5392fa13944c3480b92aa394c4ac479987261c8c9cd4647899203f427488050e521fdc405400d8c4a15f42de8647109a1df43cc800ca69716348e949819302050426b507f8f9a1f24416872d20fd4cfe20d8f7ea223146c88851ed8f821ee4209919ca34b02748d2496992ce25a44b64c3d9d1e30f44eb4c6580ae31928d5c70f2355432e04e90caa38f0acc8ca40918122174412c46dd817a0ac40ee809f238e0fbc07186dd23da1d3299cc5eb0566176c8ca53178402049c89a40d381a6007a97ac37b227d4506365862f188e44b2141c15303b60a0a4c0c4d51dfa19a416c479584c21e548a045f18be226023aec1db0eb916e637d86ed0d110b7611c82dd03f916de2908551037248e22a9c5b90aa616da8d9c02500cd19f6306867d0b7139562cd91b2802f005c72a4d2d802e34b27d4c0171f51488600b92208c97005c32546a5802e1a9296bc017276d141e00b850697ab005c5ea50db802e436a95cc017270d4a1600b9390a4eb005c9d1497b802e25ea0acc01702b121be00b886e996b005c65a525f802e497a889c0172225085e00b8216a2d7005c8b5514f802e453a840c017210143ce00b90f2a1a7005c8695061802e4182831c01720c501b600b806c803f005c00f4573802e15ca3d5d08d0f56457c9cb526d9326266a3cec1c50f393dc624a8f7095fb1a8457e446f8b3e11ba0bcc1e102f149ae0ee938aa4cf19849ac5259810a48d28c9c49d23251d563878754a18b1c648624e35814238d2920d2410a9548c619d9092a42f4e4c1c3462d83ba18b28fdc51b227d479e2fe82949f933f2424084851d813f26763849b1f9147768c5868d236b199c19e51ad98be4c8a8cfc65126bd466e04391b494e7186c30e9394914329cc4504829805a20a2809c02d01fa20a641483c69ef341cc0884f718932120c809447f892a124c23f901882ef05dc7b84a1583b6146c04e8a149c8f391c7bc84191f111d560ef8754a31f145c430518b8e3a1a1a8bec6f50da53e168278e62848b3e441228f84a0671bcc3695011a23a3334055470982a614541bd87089d0f40cc7439011082639f230ac2b50c2944662bd92070b2644628b3c5330985457638d934ca287216c04e82eb1d0144f60648512a273410c7728485202518b62f5862c9a0b11fc77148479a0a211a7f0cf5b1ebe102c7b34af795ee12642408fe0a2471c841d84ed789923b5a0bec09d02f9444604e8bb6a203199c796479d838e1c1a167c34b059e1e7488044678a7a14ec23350c9801e1f9c1fc40e581ca04ea849c7210759312e3338c4aa1071bcc36850418a1a055a7fbc38304b53fce18682229fd3077c8b3456b83ca495200bc56b002e07fa7e8c1e5070a0eaa7dbc72322f121ee38d838110f644b20d1c1c10372068a36cc0d50db13eae67d90bf021e04da7d4c5650ade2f527d3c63708e53e96350936d08f13e7636086b50e0d3e6e0f490ce8d37054434d4f3b885a4a02798d39b08f1366e6cd841917dd35b620c840d1ad93cb638f868e9e4317042e187069d773aec1684f13810246b275dc23101c21f721e1c3dd0ce20f0a72ad1130ae6171c83c4e5389ca253a722c93d023a26626f3c6af0d6a13126ccc6bb0d8213126cac46b055e31126c8c5c10b8e) (ReplayFast.packedGroup 6 0x150c2a28be309223254968804f06d24c542dd8247197a12740fa854107ee1304126913f13a5124625f83f7262a08a402185bb048e2f8c37785410a8a1bf424881a50d0e30f48d984c10e8a11443e8885725d912fe1fb849107ee073425f89f3262a091c5f181f5008e15042a2854316fa4b4444844bf84020744380829307ee013c0fa8047033a073498a824717c61bbc2a286fd0a8612fc5b48bff178e08fc96881a50d0e130433b822b14e112fe0e684bf0b7e34544f98b93081a2e222dfc1cd262a091c5f186ef0a8a1bf42a18c6f16ea4b4411f84c1034a1a1c1158726897f073498a85bb048e2f8c130827d1506130422892f725da0eec20c823f235e12fa248d315048e2f8c2a28543092233749689146892316ec5f18491094a4bb2265c22b0ef50eee2a2854316fa4b445cc42f38b76091c5f18b7d097e2f1c3da8c94848f315c02741c7834a4bac02085410a8a16ec8d98e8f0581013e5f181f5008e013c0e3909725ee33720e3c04f039a2f8c0fa8047038e337466789cf16fa06940938247183e331a123c22f00824c545f18c0f004a15ec2478857175e32520e3c6f7038e0bcc1b2804f048e0fdc2dd802905ba069498a84cb1b1632445d68d3f228e0eec07e81f300f64bac8c6885685bb27cc0e64247809e07342a38247047e273c3c791a1259e2ffc2b38dab21a21eba123c6f7038e0bcc1b2804f07ee069402081cd262a132c6c58bff19222eb469f9147077600dc94f885705ba36ac3e38c6920de091c11792370c420be416b44cb8b7607340fa80470e02074437785410a8a18c42c5812719f6209416b8015052a07f4113833506721b1c3738b7885e70bcc02781cd262a06fc0e385bf033e06942dd80410996273c2c5812703f6089c3958bc316d22fa40128bf917b215ec247877b975e215a395c1d1039a06fc4e785bf01e6089c68a872b172607d4023840d0ee3307c5c4472b824e069402085bb1a2a4bac3b8872b19511dc62dd817304d60374461472b80fa0ee401481f10c6232b407e872b20ee48dc17c8c7c899716fc12181cd15ea2ffc26589f31759132e0b9802900fa362c07e83bb039a4bac265823918d232f40f8826b1729132e3c7840d1a7d0bce98a8d1118260eec07e87710b7e2f4c68a8d0f00fa073498a8c13009e34644e78b85004a2f8c26582f30f421e9c318870103a21bbc2a281bf034a049c02092eb045e07c453e873104f61dec91b82f9243a0b6400e92470c3e326c1d880f311e11dc60278d190b1618c40e681f5008e1c0437b81d10dde15042a281c706ca33ec41282d7002a0a540fe83350672326c36386e78c3e1fc2027c5bb05e21b9c5e985bf18ea07cc02745bf806e073438081d103fe41742b382390526301a027c5430a8a4c545e692d10b760bc43738bd31a2203f431183bb034a15e402085bf0ee2013c5c2802525d6003c03f92ff1a1d013e2a18545039a4c545e692d10b760bc468884910c460eec0d2823f0f1e468468485652232013c68546e78a8615140e69315179a4b442dd82f11a2203f431183bb034a15e40208029190231d40f9807b0b7e1dbc39892eb170a08fc3c792cf1a12106468b45bf8a86151c2de85bf0dce345a640c5bb05e232041fb8d08990316ec1788d15081a343a5e6cbe319860bc460741cd899607346818bcd19c20bc42dd4bcd89960fdc67281f5008e1b3467f8c8110c62f32640c4cb03ea011c3668cff0ace163467285430a8e0ffc6404bcd88322f32640c40b19dd07362658be3198218c437e81cd024e080418d8c7d85b2005488d4be397c60b942dd4be3858e132c0fa80470dee071c2dd82e917c633841b18d19212e273c6888b85004a06940938041045e010c24280670e761d1483787d1246e215c1648d09096626aa5f1c5bb17c6132c1748c571a052f8e4f985bb17c6315e0fa86cb008d30de0208baf224d2de60d28b791942010c2bd9127185343948d94bf983ea307c0234be3834a0ba41638bad17c6089c11c8c69197a2fe44318bff18160fdc69f479584fa182c3ca4c0b81ba45442068af497f315d42c3858d097e34fc305877504fa102c57a4be385d20b1c3c7905d235e34fc5ff8419097d2e3e45e88b909c623025b7c011243516a60088220899706942dd82ef16de049c05f85a9039a1bf41fb8d3f240e1f443a284cb22b625de4bb90d68997132c5d64b6f863e1bf40e6820106361bbc0df868f20b52d26018930489df0ba460544cb846e009403384cb09dd2cd659a802d004e2dba59acc19004a2e22573c031025928e6020927a800700b4001491f9a72182c65048a1899242c23f9c2e90fe51ebe69f840b1ae91e7e115822f16f11c9e2a08545114229c2382c7af17d111d62a2854301ea03f423a8d8a8dcf4b0c68744ef8086013225fccd905d236aa1fac5710ad2178a1f9c2a70dcd07d651c87050f3e10442048be303ea247c9ed8b89034a328411a870103a215142a383eb079e45940268293008649241f98c7a83eb2f8c51c879f082207d40d2804d04021c040e883e307d22e3c5ee8043045e0a4c652924918fa0fce13e93110b760fc65fc877a83eb2f8c51c879f08221c040e885450a860fcc1f48b6916f207d409392ef04022e6414984ef09924924573827d16e907d61dc81a500821bbc37e85430a8e2eb434385790cee12fc5cc92f70b76)) (q (ReplayFast.packedGroup 6 0x39ec583847d1617215c3e8874500012c1e0988c411c412bd638a86d0808f0fdc100809915b6468c02383ea95b7034443149d98b0e276256ac37522422c7a569d06102452a5e481828e8f4f1bcc3748688852306540c78122842f19c42a3415d81920e64053815d0f660a4410b870520c61e9a0e8c49b224e20a43e8800903a1170637d86ed01c217046968688950745342274a7d8cce2d8a539c54909cd29c614d82b5218123e60a481228b77178438b85bb0d5e23e23add20b0cee1d6c3e441d3a50a074a345c7150d1529b635d84ca94d710f42274a398cee126483f920a93b336442f149c5a3d602ba4c9c3090ebd25462658572923f242c03a88488537010c2ca8235004e15ec14d45b387261c6c3af887a85371dd42d9829b1d29230e461829e91ff010c2ca8cf891fb1c748848c4b03ea089247cc1f50ae5230e226884891370a7c10188f29123041c00f4881916e22b408e88a490a3434c367484197662a5a412c08f02451ebe00d847a8f4f042c0a447a1913627aa3cfc6f90a091e663cc8ec7094e3b223ccc4b5095e3f723bdc80909cd1dc600e92208ebf0eec16c475b8e5a154a3a0c4e313b109461288165239641e2395c49309d11c9e38c91c08e0f10b48b2470580aa01440914701822618ec848416f89564b4a035cedd1bfe3fd4380873b0e8a1ca43e8806b1ffe05bc7f89287234e3ff20b7cdff0af6449a035cdff0e021d143e887051ce601ac7f884a1240d01ae38080370e761ca411b80250b1a4a1c0b78ffd00d64012382c5091bfe1c0439d8729046e009408b809502ea105c0d38ff1092e4a1c0b789351ffa12b48024701808a08dc8d946fd8af241aa37bc35b02451bbe2c0917e891308d42ca8bae890f1bbc2438efb093e3b8a243c48709123baa377d0371e010c2e1c9830d06161504373c08d02451a46333934486ff07940ae837f033d140e20184010b9a140a020c0410f3119160208c648c73010490445bf808239522ddc04114e515be020939e8ac30104789454780823c822a2c0411e61150e0208f9c8a8301046bd411b8082046a29bc04127ad082e020820a89df010462a40818082020226fc0412735132e0209394897f0104823449180824e8223ac04118c10f9602086908777010431c429180824932086c041021901260208048848f010442841f5808244d20e9c04121e50696020908e830f0104844412780821c1a091c04103a502fe020939b052101664a7895109be2552027d2850d1501360208187211d011e02c8037010a4c4c05880ef01d2110c86d916480830694026804109920f941e280bf03ea011c2dd8537240e1f443e4875f0e5a013c84b8127139e4794679404f87ca0f142dd8537005a069402786ef0dfa1a1c1238d8b25ee337407d8122848f013c946404d87ca02fc0d2857b009a0eec23a824717ba4f6c2dd8607005a0f1c3e4872d23ca28e467589cf1abd11d61f380be877702fc1f381a5009a0f942bd802b012a11d41e387c90e5a479467580bf009e1bbc37e89cf0d0e4a346af424787ca0f140fa8047048e12041dd4041834a16ec1f2857b00820f140278537240e287c5c587c688eb0f941e281f5008e091c2408537212e1c121f2c47507c9047e2bc811e88eb0fa405f43e587ca1bbc37e868707ca34fc027928d03490f9605f89cf009e1bbc37e8b4f0d1e266a1ddd0971a910bee27284e116250bce58784e31615091e0fa80470a6e091c69f8c3b0902300c6c542478a6e07d40238499090630646018d28837f160427740bf817e15142a0804f132502fe37e80bf0dde06fc345804f1335071e31282fb138a210432241bf834a07d40239097017e013c44085bb262a06fc0e384b319ca2cd45c48d2907ca08b4975931e838f02fc2dd81bf038e07d40239097048e2d746944247910208bc2dd92eb004a019c3a0875b009e0f920e3c0bf0b7606fc0fa8771008d06fe44081f5008e425c12381bf0af608bc0e34247910207d4023909708fa06fc9758857045e30a20e8c745236506fe016804f17022e648f28adb07c902fe02785410a8a091c11381a50b7601040df802d0af602fc23e899314d502fe0fa80470776425c12382270b7608e405f81bf05e606940e887010526013c2a184751732123c5838b0d15a609f45ba8d1507de2e4a23ac57b005a30da1ddc247044e16ec11c80bf037e0bcc0d2857b005a0f1402081d10e020a4c98a84bf07764bac26584a508ea451c605913725b235ac2b88c071aea07c464843bb975a12942488bad0af613bc1dd44bf848e089c2dd8239017e06fc17981a50af600b41e28041262a013c23e84cb175a1304228867722060eea248c0fd0af6013c50f42f3878a2de20dfc3f7037d07c61dc81f100fe15820dfc247194207443808239052602fc0d2804f0dde06fc94f861f123e2b5413e8c7b05bb301c2b38862837f32845c481d1009e06fc2a1854701e62f6416e80dd258623f447c83ef1a450b765c48bd9034a013c38081d10dde06fc0798ca10c3e247c06e88fe848f06942dd93150f1e0b742bd8b350a6e091c1e342dd834a013c37785410a8a1bf45c4899313362514343822f024d091e906878f0a8a151c123931d017d091e0278b4f034a01043cf9116839b15bc32b404f85ba073402782470dde1bf40d28687017e013411c8a6d20ba0d0c18282f2809f) (q (ReplayFast.packedGroup 6 0x21762b38b9e86af0e6412983570ae6048c35481488d0b1a0c34281268fdf1294251901c8c6b20d414745c18b8e15ca2d9c01d02910eb673286771cd10eae48082b5162d0dfe8e1844e86c7499c889430387b2113a155c881056a39140ad42998d6e1b0c093426d81a20a4a12fc25f0cfe19ec801426b8de21c0c30f423398e6454468941259b4a0492035c97b06c9011e0358fc2804300843c7905d03f6435c2c3826c804309ac0108233223a011c1208075055509ae1b1802104664474023824104d600cc03a8303118607fc2b380d1053222ba1b1c02104664474023929f048201d41b1890912150d8e0238233048201d401b87ee84d7226c159829284bf3f1433b8fc080f319e42bc807884670084023823f07ee08cc136858703fe004c12f924704d5097e2c3889b05264254481423387ee08fc023803710c64a7c2b380d10466097c60342b188de0faa12fc7dd26250086010804704be47d4158824104060eac1d6803303721bac39081ff0636161c3d188c285630fdc0238335067608fc070826d06c609ae135837f056221741308f4105363cf21b1c58703fe00542d9883484db011c44a83630b822174137900105363fc2131c5670ae246dc0ff425f84da02ba119c04704be18d44c9823305363d04131900084db47d4010425f84be09b47858f491bae0a6c7a349939bfe098c6ea42339e7a098c7f84021808e08cc0108033047e07fc2b3858701a202bc18188c3115e0a64484891e85330a4c91081c9011246c412d402184660fdc11380470482008414c80af14d90a6601083f7008e487c14c8303211a289a1b1cdff04de36da14cc03721d900861fb80470b0e4a7c0ff801300420d8c923826b05620dfc14c809f10bb39c414d8e6a8533010c032873b20de217414c827d1c6a232242ec8c526220284738426b84be09ac7128e391b620a6c71b43638b0e011c1b190c7152d0d8e1cc858703fe005400980470b8e4b542f1861d0c3642541f281c3132644b2119c3f7008e01d4120885d089a0d8c1198a6d86060244513cb07112b09b413586999b7e3a447168e7b053729c414e829a846703641fb8047006e020c4318567180e02c46d3808701de08cc34c86348467218c2b38c070ad2097c1368233191a0b64183808086c701d402387dd2646032437a80d101c2444c56d81ff25f6004c82b83630c624cea42ec44d13b242aa34ccb75200237fc7f891511e8518d678482631e311706714826f1e310dfe78482611c510ace30085c0856337541308db684670d7c51382b30d31011e02382b10c6a08cc47991df053d08ce31a82b1112a011c536830303f207ec009803b0ace096c1bf885d22f2110438e908d068e230c4d78233013e2b52119c26d04d60e747488233129529b68d786358562011c11c911d0c6a0aaa463c5b923c118d644a82390c6a230c18182b1223a011c1068287115d18d646382b10472447431a48c78b0e08ec158889504020264108889b002e231c2fc871721a629b422086d30d5214cc5ae931c918f161c44d83f5002d226e0e181bb258e067a158c895008e0ac446388f311360a7c8d78303242a2cd400c8470918f0ac444a88c7274e46bc18181f903f6004400985650ace45d443d825a95ab1e3c56a48c78562011c42e88c70cb92b5656a8e72918f0ac48d745a18b423fca158c239274e0ac44638239008e23a4484c7170c3e0344070914f0c9216e2463c89504720ac44618047041a231c10183ad0e421e8a463c89505620c0c143820d0472230c02388af90ea19a68f0910c856308e49d382b10c6b011c15542b18b0e07fc00a823b008e080404c8211041a2da42fc86690c6a0ac413088af03a6027c48448af8ae2171c2e182d91baa0d8479780dd115d0ac62fc820d0422161c44a8047040202645bc92c71c32161c0ff80150ae2171c2e182d906c2394417088af0562263231ac5f90422161c0ff8013258e08ec11c8895008e080404c8b1f1cb237b414292d501ba028400b83e5118e29b431a88268cd32da42fc820d0422161c0ff802100264b1c1fb823b0472089c10080990cd2177c5bcc1d3221919a613585f90b0e22541008099163e39946da8e5b050a4b5400b83e514da1104334863322ca334472e92c910ad2da602388749187230c136826b1ccd2c7e58f825f04d638ca44ad05d008e08e444a8b69223a0aaa5bac2631e7a102c79f4b69808e02ba44ac037008e22525a7c20101320eec18985470ae5225656d8894918739641378fc2808f011c5a791f511852d3e11c8ccd089a011c8554b1f9cb2098479b406b80d64002424d1bb0a69011e4248047088611344ec8303211a0fdc583cffb15ab09bc736404781da011a424c26b04da097c1008099160e2b544248e3b163e33340f48b3500de4bec3824b358472088493885650bdd2c7e22690aa90932b54583844d04d6097c2c385e323ea171c48f884925f608e48908e33073a289c8e992ca944f289c14e8b1e95ab4174583844d047233348554a2795aa289a58fcad706ea281a25fc2010132048c83084be960f2c1c589c23b21ad2c1e22689d904d609b412f80471c763a440d492fb1b7e08d45838b131cce0e744a54b1383f207ec19e80130ace0c14896825a960f0324136804701e6078c135844d13b236fc0d4823907ee09b413589d91cce0e74748823501b2) (ReplayFast.packedGroup 6 0x19cc2a083eb098a133c4d24691a6c2459215ac2b5245d09be12081f504dd0dfe19d804e856b0ad414e88aa84df09042c38ca284c306940968b6f132506b613081ad1d210986130826f1e91020e2a0839300de020c1bf88f3066a0ecc01b8ba509a202bc05681e50102051c45744d18e421a421bfc0830a82417438d88d481072bac01b8021010615041c980af217202b40f2801911360fac1ec837e81071504010886301a243ec5d280370726020c221924f1b4e16e4111814905620aac1f584c509a22696434815a9327007406b4981844602040b54901802200648ff81fe912b078c0d048758d721a849be811086270c4c1848240908b1bcc1aa831c8e73277c5b146998a0604422a0c06f21550aae35c8a96844703bc074812283031a647d7840d1f6501be0108223055601bc2fc8845242901be155822300de038419b854080df01bc0c091a30e710aae155865d0556088c01088458bf20e64382c5df0e2e178435b83598cde049a155c06f030208c415591a2844701bc0c081fb03f21594068801104460a3a037c06f03020d6401045a18a5e113a1acc38103f207ec00992f88617487c2274287874e0c2a037c06f10ea1972037c1810462032414385a1251e21d4010806f030208c406482870b424a3c1ac81810462032414385a1251e240442281810b4208c4064828722b64a3a2d0c085030208c414380a703c60e640648021031a048c83085a1112a16840c08231050e029c04281e307320324010818d0246418492c87050e2a0d5a44ac18104620324422c293067a4cda2d0c18104620a1c04280a703c60e640648021031a048c8308ebb14ee15b47fb4287830208c443a802112f60a1c422806f8e2a032422183e900de423408886cb26761a3434385a1052521161438181046224041acc3e708962602143c97b030208c4010887d108a225438a83990cce0e1c1a88359063a0a1c09348958302211438a839900420e1c19e825306b215040938663112921160c08231019225ec07981eb10ea00844228387068e0d448508d9493033bf46ca497b810a00dc0584901a2b63aea422c231068a21143c788f7a09a110c84646018e2a12422a0c6010a8121d60c091d90f4717840fd45b99b4e42ba1abc1f5044506060c0835722c2431c0dd85b9047245ea3b8d0b5130116e60c085b90cb917be3f7903c8b7316e40c0835722c200841c386cd0bdd1aae25084868cfb121c252914a8bdf06ec0e18c328b7306041ab90c7042245840e185f907321c5c9c99179077645aa1abc1810e2e45e42f0835700e607fa2d2c6a90cda15ca2c8c57104b50eae1ee85a486af06042fc802106ae17bc90a43578302008438b91790b0e171c2fc83990d6e049c942866f03fe0d040088013002a090496a8211050a0e0c1ab8449089a07ba159c3eb088245920c0c18107560acc2c885b912f60ecc54145b983020eac15988750b230eac06491a315b64a3a1d5c033047626dc14742b383020acc4bd824104220eac92a81bb0a8241e21d5c0e120f206ec38d90cc86c7468c376934c856706041598021070e1a8c1b1920f048208442a091a320f223dc0e180cd06ce4f3c2c8868d075516468828c7c8a8303842fe8d2d0b710d8e0c08239051e0aae068836283a71aac2b9418183a643ec0c0429b92020a6c1378b07207d0a6e73e8e93053637020c0c1d3004215040c0824100661dc20c0c287047608040e9854107ee43ac159802114da06bc4c9929903021c8441583eb0e0e1b2c0884181844e0ecc3d182ab08fa06041378fcf1bf63f9442b87d10e8a0f520c0c02106d2396c7328db51cce15ec42b860b0f921cb490c859113ce24f44d2867d0301264e0e9823b050e29b42a0868d035e15040e990eb05661e8c53842ab8f460aac4c94a6d835200dc446454183a60e64010823907520cec90f80e10fba15042c584cb0cae10ac227454183a600841cc833b01c208e414980cd0a821f741d489f3056629b4137802101c20a4c0669235035e0fdc1cc8b1f15ba0aac26083eb0b7e133c8714b17873216fc8714add962e2b746e5829b1dd12c1e79190250536383a536c2b303a643ac01089f304720ea419d80e10fba0e6414980cd0a822c7c91a81af07ee2c1c15584c107d6137c2df8a6c960f2c1c58b4b1f804200ec3b8c3810ee12b7670f826f1e05248e01b93128757248c56e8325065e0eaa3b8c1ff0ace03443b8825a960f36b470d829b1c3d074e0e9887484db277c1f541d38042032413681d307064a3c42ec85d10c5074e064826d05660e64010838704a62c1c01b81f7163e0904108820d050e15cc0e9910d14e21afc2654b1f819208e4149836386c6038258bce1104de3a6a583c2b303fe162c06887dd04720834583868d221a29c2583c0d1111909b6019823b04da07fa56ac10d22552a5e362812694e32b741564a6d899e19ca46bc8d71de9289e70d8e21081638724c9ce1704de3b32480cf2304de38ba2f7c5870bde4b92159c9010b0e00840ff801325ca1b0c4bd82b31a4a43324bdc23906760384147490b8936127424b901e9203008496385870732218c0ff801523b2242c159920f20f2070c0dd937f1201242e8ec858704722a5a480c3870d861d7c9c9466f8cde19ac2b948c38ca21a32457c46b056a2e3a44dcd77015a052404045cd8b9a049a44acd2d0d19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffa386c71b0e19173648d84c48b9317242e64ae395c64b8261dc42723460b42571c4f91f1d29665718a58986f180419e435789220d5a4c4c1071c25173e2e785cb0d090cae195898898671c541898686985b413c72d44a1a68e3164250903a809f1c540274359872e0d62614cc2923d23932614c40b185113f631e84fd024d30a62098e42983f474421f9280983314ac0d34c13a29a447c36c432792820c9c4b14c0fa3ee279a0a0c4db09aa05043c6446d948a11b49b448ef981e23ba59ac7151669303e24c84951ef5302e9a48f650cee3da2601d11305252ffe81184a320350c4e2c186bb06252fe62b293c097d31bec18e4be39f023e2c2068e4e97bb00848e84bd98af64c3c1e34bd39ebe38fc2068f5a979b3d8c71f84171eb52f1e0dc819e93b311344ec41c785de071a141c50f05050036173800c975f123c8094b338d3a2eba4fbc19716651fce0108f2880970084025436d93ee0ddc1b6475d89524502384c0210eb911be0108708858b12943f94275804209d215fc021057d0b0e01082c484a3008416140cd819a094202bc05708dd21fe27c84a70ace101400e856908f1096e1a885690ace21fc12d41f5840207d25e1c3b921912ece28d9142975f1bcc7d24bad857a415230ac70f0c290f0e1e18efc8183077c0604775845e1dd2213c021084d29d606b812286670ccc4a0454189261502485c90b14e9150624c85408a531304262852908f52e664de8997065a2552355d0610631122e24586ab203117c686c87eb0be2478c12183ed0ba52e564dd89a9137a25e482089b49727428c2ee4b45968a26f24d1c9bd132e0c844d14b8f88163f5a5c5c10f02452e2604785d2970b32dc20c8bbe970300740b28c2c8d131c743444b7d9bde10646fd48fd8e2e3ea430f85f311f919f68a5867d22aa121a5bcc4bd021a222a5b4c10d0a8905360a689708d53178438b916b21a61aa2135c26b16f22da2135c71704d6498c7d488c7048e34b25bcc20101321c5c2f085df0b76013a5bad14f024d03c607880eb02452da68fe8240936f1c5c1008099136d16962d2812696bf0a845614b3fa50a4db259ad285053a1abc093408f811e1002193c32712bd1c363508126873f1c341cf433392e20ccc4b141f5813207d2592c4eb1106402a3cfc1c50f3d024e0e0809320c123e600e808f11f1283e1ba8a0e941b02940538b1e86db0db41bd8a0c82c30d940b0875f06c12c7e1cb9061003e048c087831c960f00749404aeda36a1a1a47cc04911f12b8e571832d06622702571cae3133511b60a0846c875719b41d54ae38666263256ec39502452b6e69686d0952f061c08684c0950715b41f048ff845e23fa2d4c1fb03f215942d44149861e052253cc19d232d29de1a9831c94e3173c0934a6d9cda104c7f546f7872e1bda52cc94512960cbc4ac46f7828e1bdc8504a578a36218252ac0211e4a3d9c1338f5894a738fc7b382711eb116c62d880211e4e38c2505c533098926de10a8982932700846358267196d260e2ef85e121a60d6248fc665029123f6696933a91e72d7c5a58b2502ae2bb246accf5000122be2bd85771efd226e92f928e856f008415b47a380421ab67928f6704d238fa353c4171ec51a4633783188c1f19bc18e446d88da135a1b3c1970b71074e1b386a703a516ce26089a48a83242c78045019ca6260a1bfc4cb09be1302189c5470bc50b266ad90a0853b4a14343426fa57a1bfc47e424b8cca2d8a068d16f0d12199c1124083814a436a037c6ad14a50086010806f010609bc14e80d105460a7c90a89f3266d034614e826f049603448f0424b80420a74037891f0676092a14ec0e104de0a7415ac7170c3d0a76041806f056909be8fe802081074c2c0104081810202c2010c02101061c5c10ec61f01c20346068821c84af0fdc1f54021810600843d14041803216ca010c083053a1c8c1c9806f00421b2435b85e10bbe0dfc07081270cde09bc041829d0e46095c2ef85e100421b241bf80e107260e0435b812700de43ec3668441074e0fdc0ff80110026005430782b12502048c0b58501008245ac2cf83ea855f45a4112429d8106177c01086b70e2e161c963929100de186c093866f04de020c2ef85870e2e008496392910d6e186c093866f250a0d0214dc4df225509b6189875e84af11340414255837a073c079421da4ce453a041c54121f6020a05ac69107d5020e03782b5016a020c2a0839300de00840f4887d25f63e6c0798c5101c2031c38d838111aa0fdc0fc81fb002a1594277822109d64d8a05ac06f016a0ad20d6c25504ae0606009856703fd02d62a0915d00de020c2a081e901e6031c05a821d072621f4010838102360ea497d8c51235e06b41fb8b3f03f6159c068858b111e0a6c0c08875024e19dc1368a788303020c037829d055e182c52c8a5714aa0b240c040b5804201bc2a0808307ee495c070839303d221f41c0811b075203cc06280c7016a4bec628844b113606b44578875024e0fac1e785bf07c2133c34c850913d60a74304860d15da282c57181db1b0122be0418541072607a4037887d00420e0408d889b035a08e41fb925701c20ea407980c5018e4bec6288875024e0fac2df83e1099e1a643658677053522ae72289d4913700842a083f724ae03841d4839307ea1b3436486b70b0e4b1c09385e30ada) (ReplayFast.packedGroup 6 0x151c3028126994b1bb48be4ca38dd640ca63bcc4916392c1e8c092c288e711cc8958b0702c504862f68120989713ac5c79098946f004c94b435d82460d74485462d946e2884466862d1455311e50885151619307e3508fa687571bd41d54bd3803645d231bc4df225d11fe23f863697271bac5c9435fa3de278c1af46379ee2407c240903486bf0d841af8637188d0f6e1ed83ea97271bcc37d85a487b70f6c2274b8f93c647bc85f4b7d9c32103476a4b2f965e0b5c9b8856e965f0d940b081c326e20c8a594c6f30df61bfc2d24add95ba0b6258cc5bf0ae52c562068419205d15860ca818f0ac11e063c08e05083636e2194c19b22610c961928329065e0c8458c432586522c541928b2e95e7239c04e89fc95e33a0c2058e7894e319ec33f8e928653266c57f832915e5295652a82ef05c63ae252acedf05c23e8a373c2df15e1022604486e694a7041c27749d793ae093419789908537005414d46a78d4e38fa513c021144d294620c8e0092bf257c4b8832512b9289e7598e9f04d238524f4c27d0ee927166218a71173d269e5be8db4812707240494959a6862382405c997101626f2199c33312b2105c20c8fe292b3399c20a8e6292a71a8c1c3494da5321b5a4a5c9fb013a23824a3d12123de023a4a2ce6f1cd63fc420d8fec917b15a40ff486b85ce0bc475b480b865e27a2203c80b080e10545c7480b9f9e3f8c2048fda8f47075c45e471f8482030237bc64d0caa15ca203cfcb081e3f1a199cfcf1f96106c72d432789be11ca17dc57f17260f1a179c99b05f60bca0f3c99b09ca265a060c0c1080e1e3c0f380c107660ccc1938449089610fc4e282311eb638fc5e984172586196e2918f62864f1e3c060844b0dee0ecc118843f07d6079c32d871f22021a3c19389df0022006405680e68cb70ecc11883331eb6039c32d8f668ef711a42678c7a8def1124060465b882a102c0578f631ebe149486e41e78182079c203c68d0e3e1a3c3c7927307d6004421f89de86c7028404f88cc83cf00840f384070f1e03041b186cd183e004c992440781820ecc1b1840714b21e8a203c78f06c60304010843f18950e7e2048f8886c70304198c44b1389026e04d8e4083cf030422581e68647042c16c41e7a35e0304198836303ce00841914363a30e030430b8a5912462952198d1af0182008486280af064716c43c78322865700845294323a47e30a2179c2f313350a56337831a81ab180c06a82948593049c2df867284ef0b241f5427380423dfc7b582711c85018e013806284bf009c0168dc4837f1f3433b877a818332940608b2926d21e3c0fc905d240207ec95780130ace161c32d904c818300840df8ca504be2964060827304ee0cc41958c7724d909de622894518ee251a139cca3181503066528021037e11344f488c10882273404f925b0e9a41943f5881d0f1e07e482e81fb07d6004c2b38587079e100c43580c084bf06fc3c781f920ba07ec00985670b0e110451341bf994a06fc594878f03f2417490081fb255e0fac00985670b0e29149b483d9098211a412f41bf994a00840df899b2402302a0dfc277194a06fc139833113d509ce0df8ca508d629743c781f920ba48040fd92af09820fac00985670b0e11a41ec825f880e41320dfc277194a06fc52c83310646269c3c781f9240207ec9578011002a15942b4858707d616cc12f871b19520d8c895425f84e6110c63b83e0837f09dc652878f03f2417490081fb255e004c2b38587037e097c2218a2684bf161c010825f1fa227043d18c5906ee096c7ac425f804239dc71f41bf8b0e16b48168fcd1cca3f9c76581bf04e209a47cf825f04b63ce21b1c1fb0b0e15a40fc801524021e3c2608afd060611ea164c44307c109de0108ca5188a202c4a2839f14b2251c4aa8a0518ee42841648efd2566255c16d83cf06c625644a688a70cfe09da1b1c1e901921bdc1b1439f994a25144058c45004232b44aa895712b2252c1bb839f03c21f0440f8a5121ee249482f8952995b25144aa89571fa224941be87090a3617ac86a894d0886229a4a3c959064a251a654d0a105920b6c78a8b70908f211c3094ca5a4021a32651c7230bf2246c30f4b29928225c4198895c9643043c1b2490b82160b6a31cc2d9216a34ea2a0d0432272125c682418b8a82242a018c0310322062c31c4adf96522b7c59b815716412e264dc89c109c209320b2c01d02ca048a1dfc3d917120efa650c9b909c62702279c15309e52f1e0e08bc689f7131427d84c09907113464182d09937302465c82c51925064e0c9818d02453256605899a99230b6c9b884ee97173aa47bb82e91e9d19f60108fd912dd042e0858b8a87570eac86944a39d523dac7bb82c51e9d122e0c38132890f19f424384a30915320e21387dc985b00849b44c0fa09e3e1461684091cbd289e201904c91af289c46b841308323b825aacc0f16a9320663d8c2882cb0c740b28cfa98f717241ff4c75868e29f419e4c6f8ae20ffa3c5d07d0ae21e2a634ceb11f2e0ba47a94c65a0a218c456ec10f02162b7416b44fb89f611ea630cbe30cee3e1a202c5c9080931667538f6905d23d3262bc3f50cad315662a8e43267e3dea62acc55082a105c7264c559f2210647244c4ba11a30a66148e468927124c24d8eae97ff171498b491b8d924e9a250d3470942)) (q (ReplayFast.packedGroup 6 0x11cc0bc91af16c61994331927d07d6499c19d83390566175418f906708fe10fc19885311a1e153c291828908760d8c0298323078511fe2399067017e1b340bc91af16c6198c1f592670e2a0cec159844f085a4cec2c38863053a170442b85c3167102fe0bc91af16c6199493e933b0e2a0cec159852d0a66149c22781ef086a02fc96384c088e705e48d78b630cca0fac9af933b0e2a0cec15988e904720a4a185c18b122d05e615989f1002e1b0c35b847302f24cb42a883f5068206f477e86710b0e2c620bcc473151e0acc18f847f06820c2c502817888ff0acc8d783350726005c35b86c302c111ce15980170d6e1b0c54789f1152610fc996917707ea11cc057847f160e245c8e84a93987a2a3e15989f10f3d0c2e15988e9235e0c2c1a0429997f20fd4481867305311e7e96384c482f317540bc43c39c2a393c1748e3c85670acc38e844908820f0c1f585df0bc2499c14e85730d8e1abc1ee847310c625a45838bdc8787177c2f08b3e8757161c61742b38e2e177c2f0844107d6112430d8a8f05661e7c1d583c325251e7e2f081ff00264a0400a8011258e1c5c1f08c3d1bce222c3cf85be85670fac38b8c4d05652a3e30d83eb0e2e11042f085df0d6a0d640ff80112526169465e42b387d60acc95585a48ebf33ac3af4a8b951e29ec5498157151527e601089f89633151c58c4b1786ee471a0c4c18902590a4e58b8292818702ec06188e293e31b3400b40d58b06113c9528313061a03520b0c3f502c10dc61be837113e12c866d9822f1c4d2be60378309216d2ba6624893095b7112461e4ad98a7214f429f8b42956747ac09845379a5a4a1429b4aa783ea0892244c57b0911298649d9253127d05de0bb89348d134a143444a49812e3f72512cb7d1da121d61cb88748b77177c2dd404d838a0132244c0270911191e2428646800f08ac003422d845a340a50fd2a319c9251e8468946801b099c006470d87261c32506c38116e127f6284811081cb1c3c072426d8dd609b24c1c1e314192606077898082bb02940ae476783ae1d9a43ac71713050ac635b8874828b0514158404d836e01324f7c49b143d1a962c186a493631c5456d44e5a63a09020bcca5d02f217ac4e189cd09ca2722472c3731491209e1be836d06e2285a34dc12b0252007a237c2d916420b5a219c43306fa0de4556443393fa0ddc5124375a5062aba181c51513f90b2604e88e48513245c55e8ab3154e17ac63b4279884e0a3c4744017a58e005a10bc9ef148e0dd4530416187d6113c21983d90591005e00b91ae821f0b6416b810f2241005e00b871b07262fe41fa858707ee47f448192a521a6085c0b093a7047218d487f8302842f1c6c56c40178baa005c1fb821704f2085c2c385e303fe00540088bf9254a47f41fb801707ea11bc1cb82890e32151c3388d0e88df44341a082d9104e422c5008b3906da1904684428983de161c2f185c5254a240c1fb80af07ea11bc11c828f11d20a248458b8b20ce2ce2144c28923a111be57c8ced1879085e2c3821708de266c00b85e30b8a0fdc0578c60842f2fe42c38ae90bc607fc00a92a507ee005c1fa8217221a0d0416c882721160db450d88bb098213142288527137626a434d8930842f005c2c385e30b8a4a941fb80af07ea085c11c908111d226c45f18b8a9363366467c42178b0e07fc00a92a507ee0fd410b912105b6428457c83171362328a57cc20d11d233fa10bc3970b0e178c0ff801507ee0fd46cc821709f509e6237906704f1283e1b68af9141e2a3213cc46f14222a4447d8b1115fe0d8c0eb871106f609e2237c021165910ee5088a9116222bfc586871108dd0a261848307072e14d4360854319f20a245c791ef05b6242c00e810f237610ec20143db98be0242144c3970512427c48542898512296a00bd29f258e005a181ccad07d60f6c1818672802f05b41fa81a7198e306429986c10b0e07fc1fb85e3254a00542b691d508f20b6c8b9801711d2128e7c78b390945079e0f38990861708341854d038cf21bf2246c48d1a952ca63758b2899ff340c67f4a5594aa209a18ac317062a34463758aee9a1f0fac21f83e09a173d647b482e71e9934266208ece9a0b085418d4d039a063ad41758f769a070bb41778ea899ff3d647b482f11d4d170e2e183952116058467cc3970612151a574c71921a62ba267ac6770af244a221ec3e3087a113a535c3e314d533ce7b986771eed33be1cb927686ab0c241aa812699d70e5416a420b8416067a0bcca5d02f23cca672cd6125ad2a5e24c82cc8553266445682a912e512ee25d899d08f522e627088b88c6f18dc23f499d933a131247ac7f123a105e60bc8b1c85a719bc16992b7225914a654b852891e342fc26143ab87561692152c8f511e2138415248579c823dac2068f6c8913122442b4ce1898a12ec084910a99bb453491f86d891374bec44d92ca8e6b2c4439a8afe914742bc081c8a3020604141114cd995fe2c6c1b98a2099a300ec9024be3a57e0bc45f14ccfa5b6442c081831c999b370c6ef8dd9058a3792663c1c30376067a280cf3314ba0a9c2804435886a0faa44dc1290256226a661c08b2501330651b813320c2041c18e4cbd8b7e0f82656cca907d50d76183830906ba1e740914b95a0a642d425e443d819e10f2069c8611729033e06780d29953) (ReplayFast.packedGroup 6 0x60601089ed13f5045608a847d008202cc01b8239044e036497186d70fba14cc1fb84f101620214890851105fa050e1b6853111ea283a08ac04123ea010436b844b016608e402092e30fba00dc0ff8567180e13c411185690aca03bc074811506820c3c62590610286260c56a8087109101060598aeb0082131405988630ace08e40208b730fba301c898856915d600dc07480ef16c606041d4870d16d226920c0c3410302070453b418184460c1c83080a5242d010635c80b3006e067443185690ace2bac11c80ef010202c470687ed010a060419a8041089a110c1f58dc9028a0aaa0c0c387242e0c1c5c040b387ee02cc262844d030202cc35a86c10a4e27641fa8bf9088613041f5885703a506061fb80b3098a098c8fa818101b2089c059847d0472098c17e8509113621f497d831f185217348d680910f3616c4091854f2242144a0c0c26323ea08e4059826303011446010844d24c9060622684270fba14442e68443080206041ff437f82e639ea131c0b304c60fdc5fd426387ee098a14cc3b7008a1cf2131c0b304c607a492a8335075207a407984c107d617bc2e484c509420aaa131c44b0166098c26284c126da149c93386650cc611ec00d827684c702cc262823906821b14262829915fa1304262844304c60b4e8af8c288533113421387dd055619c43f8426388860fac35c85bf06fe0aac33881d38f5e0f82059c0b316ba074c2b5826308964da2131c02105ed074e97d80b3259608e45ae889503c64ac497d887d03c6314423a844d07061b1435c83eb0b7e0f840e987390681074e6b38c91152502ce05991f516ba074c2c381ff00220a645b1866504c50a665ae81d30b0e07fc0098011016608e41a082991896098a14cd2470b8e4b543ee82d32225098e226844307d62fe41f041d3816621f497d829903d2495419a81a921fe03cc0e98a5b04c628f214cc0b30ffe0a62320c02111790a66059823916ba113497187dd053207ac39380f30f36144214ccb5d25c61f7422681d3012214420e9c5b126d102ce11c80b306724cec3ee925716ba4bec5b1871508860fac0e989df1202485a0e9d33b0d0e1d7c00d89de81672d74059858725f6074c19a83a9089a1b340d483eb0d6e0a6442b848702b5074e2268341070e1b0c5fc81d28167112c5ae92fb0472089c22183eb016607a419a83a901e603143208673022217262e4888e8ce717bc34c46418a6a16cc2f7870d084e0bde833815a81672d741f5844306d221f422683411cea0e1c0599131063a0d4417b8f330c674da452e9339138502ce1a08387108a113436285350b7e18cc18e82ab06a2109c99180b3185118ce37d86710fba2be448083e08bdf133c2cf86330ce5144642086df185112862138c2885ef4c8c22680d90a22128401086df1602182c2f78a430c823c8c7078f4b04fa0bda580c44d12dd2bc674a85b4953b08e482e48419d0e18dc17888d68dbf008442046818dbe1a0251eca5b147a046a54ac393139e33ba549c4eb24ba0f82547c04300c529d60798c55198647424ffc44d187527d601b808093db27d44ff48e586f22a4245ecbf315791e7616a82d7002a22f21b8c6bd0d621e7210bc21706e223944f6405b80b62c7a536cc9d0aee15f481141cd8aca07322f7c5ef1dfd0236046835b0b22242a26ecb2909b9294e64d82cc9427327450990230afa4082509c5770af2409217ecddd1e1a010c17e44ff89fe3ba217ecf6b1bba0bf47b94a059f2a382c1148f1e89ff0bc4812406380c6009c5cd408f89fe023a2c1c58315e2262658a8413201923d654e837313f5215e2678ca8904f467c57a47718dd61bcc8f884b70da11c8e5808a9506f6284a31bca6d1ff5170e2e18e791d22105474645c38b86408420b90388b87106c20c901a8b0741d458a8e908a63209c507452f8af22ef2181c303158504e6226813885ef0bdc00042618bda1c2208ad35f1361033e0e48115019d07de18483e482d705ac19187170a624dac36886cf0956066c29683230a5e160c1a081ef16de11041cb909922f2187c1308073077905ae1918a0d07261c5c57e853121f64b045b7936b0da20e9c0fb8989244e294c0b583070bee17e453a41f78e2e0c8c9b586d10a621b3c1d38441072648548bc92af0956066c65a81f704c1160e8ee83468a630c8c29784c50a6602bc38b8afd0a6211041a083970b0517060108c288a6314c42628723015e42e48b9453186461c8c1c984410a62160e10e9263190114c639185cd043a30a2297d2632315144e50d886112c511fe7a3807b1cf511ce20a840b1de110ee77e877087871b1c4f8432380a60c2e11f91ae8567160c62b41d3a54a178c67c81d282f3109c28988e882c3083490f40d595fe218458740538566014c2c180d518ae1b1c35786bb0d92160c15991af06761a0c32483eb05122c641ca8cae81ab014c36386bb0b060acc328864d02c2035442f852f06822fe42f192a5037602bc0bc83c123ce23a48e840d586160acc2278a0500a619345fc83c1072e03540b086510d8e160c43188f4861705845b2805282c3014c32886af0d760acc8d78393066a10ac0b04289884e23a41cc812682f30e5c186831280a70acc8d7817906761c545b1933b24fa1994029879f0512245c31b830a851305e402987150b0e218c14e80bf8b8a4742029d2c7017e))) (q (q (ReplayFast.packedGroup 6 0x8406e88d307ee014a1cec57b046a421c8fc4207a1ae08ec019820707b6429477b8e23081a1fc2103c23b1d3a08fc75a84271e0a3a8c147827d26160e748fe8eb504763a7411f8ecf1e0a3c1c1038e230d7242e41f48472873b3b3c75a80211dbe0e74540820321262a1c00b93408fe30fa477546b9805e29a2354c3e31dd5014e61c805d00a63b3c782867f0d1a25c40108eb480a3080404c92a300a20154148469b87ee1a6c2f093008d371104226832307d61c7c272861b0b464aac35446979812123c655465fa1422d3c676450ba2ca0c5a1cfc415073d13660578199253e065c4a642ed9e9e3ddc1718f5885bf342c16f82ed00ed034e32f80d2801b003437881bd0aa20d160cc85b8801b142c34d86972532072c37f83990726003482c84d924fa1fc2006d299197200341a28a96801b02541a2880318861ae46498c9918d600349638cb68d734a6465c469b8a164a6434d43458d724a641cb839321ae49f41a280c08d73209494a86b8904b4a6493e46b987d2026410082408d2f1c0c3788559a58e187a2aac5590aaa08dc6784601a3d62d7a0aac6970596055226dc42521a111de21d847689773d4475582e91f010eee01c8a68871f245489f8906831304140c4435780820d1a157d29f26164bec157821f089a161c1fa85e30b8a46441fb84ba855f087c1578ca3253e4c2c2c3887d09b60f8c8e984c4855f4b1c1fb8d7c843f087c461838f0402026435a86c103ea14b41ab8021084e29142a189d90ce20abc11292a9094e015426b4357843e230c36686c1075e14cc293852d0a124c2c2268c0b0b0e276495288251402110c56f913f11e5087e1c7820101321ad436081f50a664c2c02083bb267618041ab821f249e06a435c4825872a44840db81c113ea4bea1ddc6cd23ea0d1a1c7c38f26ca0e3c98580c0875f07a41d7438f8d824c2c1c781e90d710e3e36086cd26160ec435c437f86fe3ba21aec3bb06b90e2e1c7838b15310c460858311104a007a17ed109266e0d5a14dc2fd094e0a6a3bacb9309a91bbe25286ee8617199c345407780ee0fdc7d8830b1cae00dc94f8fbf082a102c7dc8a791f690c2e1fb8fb100ee106420b8fbf0d9a3ee203bc077274e3d5c7d180771f4200841ce8a8d05d63af49638fbd1f7e182c4848aae80ef0fdc03b830b19b646bc029c07500a501de7de807707ee3ec203bc07713e6336c3ba804120b91dd67df857f00ee27cc6f5905d04723c5c7ab860b0eea248c13e8f3480ef3efc03b8e568f8b13e491f40038936000a3dccc83053d1c6e38d871704611516202801d0a891e9e11c83468f4b113c12384028f1b2954435886d1d9d1e2621683ea8e8325cc4bc832f130d197e28687410cbd0976889825c8ee34b8c15a475f8dd6420a39ec1cd0b162542239d39d08e63b942078ee08e73053419947278f4e1b3a386c6fb0e06329418981aa8da747d435cc6b900822bb41a3407580ea010235cc39724fa0d0234dc6f10df21b4a1aec35d15b919ce2b4856517a642420b5c44d02d5198e99884ea8c13109c8f088e88753124448f438587de1d343f5919c824b189407d812486cf2c743e087530f7238ac0714337a1ae0302155c5c50f1104ae12c9216809b00ec0f482ab21ae0d9c079887d035203140638891025604240268b25136504ae1c2812c809b0cdc2a48c45066e1524095804d00b104ae09581310f1e19444ce436786ce0aae01d81e907260aac0c38133009a0692155c3370a9200ec0f480c5018e032492f889102120ec439082ab06850cde09591c312a90aae5928c44825700ec225860905560cdc09542ab80760aac0cd812d24462dbc25a88d907520d0c6a790d70f8a09da155c1e9055600ec3049099066e43fc62242aba2460d0a026d0d7007607a41c9804d02520d0c92f872101e60aac1d84659a3d649ba2c8c44b148904ae84c8c44809b04a409581e90726497c079804d014a2b4a16ac2d505ae00742c846098956313a2f7cd6d17ea2f7a2dbd10d2099166e086878c8b07148423485b70aa21bcc994456b824e0c242b7453185d24aea289c61b0d510f7e1ef84da82fb075c0be40b39ba22812020c0b3258e0102155c197114502ce15587ff01650aae15580b3008213060cd8475a6be4e1219ac065224a44a2155c0b3008204c44138041016604c45b79257070e1c54351938d0d9e12d45b1866304ed02ce02092c7098201040598131146e2dfc11c803b269607fc448928f0aca159c44782ab23ea14c41a042aba4460442059c0b323ea02cc2608041068208e444d8771199d053e29686d68167130402092fb10fa11d4020803b03fe159c11c84c110fa4b0496d80b304b206a43ee8be9068102ce02092db007607fc2b3934b0472130443e92fb06d21134991921703d20cd41d4812318a2223c3d2939315fa144c6708509055619642e0844d151630a474380b30b0625bc33b870f0c122a6c562814f1545144e0f4885e88eb11d4289928e8a6313ac13b45299c9e10647c04513818a1a6a260c4c1008200d407480ef1146013409180a520c247d41a044c186ce010221cd369049625a21b6c67716950c3e30c859b08710c0e07e829885fb129c1e64115860a2b72046c307011a048a059ca8515722b0c181815715410106059929f008247d408a4263818e032c541888e83a7131414890630a51) (ReplayFast.packedGroup 6 0x1c481082391e3a010c7bf8227012d02a6038902104723c742ca823f1c0a010c7bf822701b2037473d810705ba02a2083cf1d04f608243bc906d020e248c7a3410784f63dfc010824310860a3c922900e81533d1c04bc3f1069901c6774803b1efe008411f8e05047200a47f882cd23a64a642b488ed00ea136473d80dd11be0b9c7d78071020e09b4667937b198100a681080a91cf627cc7028097044e08e47bf8f1d01ba010c2ca80291dd2474c2ba88ed0cee0b049d24029815239ec0148175203a1b2c4f98e05015239ec04b8f7f01ba008416680751151025e04b89f31c0a408495781fb1dd223b412d84651f5d025e04b89f31c09025e04b80211efd025e0548e7b00463d1c0f9847f2042046478e82391efe08d406e817122b2220c18290091f5e0a6407d8ee921d215d44768677012d05c681081191e3a3dfc11a8239015239ec06e805d1e8e00a41b4831f04f606bc0da8ee902ea05c40e983d51efd074e39d873f0efa1e5c4218251057e18341d0841d0fd21ef20dac23901520b3481090e9230a23b499d867711b606a41ab41afa0423dfc11a91a3114d04660548e7b1efe4084117804300463d1c06e92dd069902a6014816d059a408482e8ba5006e089c11c823f00ea02a47bf8f1d1c0a13640d780870fda008402185951dd23d1c807802504fa07c408c8a7a80530b348108029044e08e411f8f7f1e3a381401081b51cf62e9402091c5084e249c8128ee913ee067433b81d30fde2afc147833b0c1106d6021802101ba008c0da93a50e761cfc83787492622028c13d807d0122403a0e9c86305ba217412d827b06923ebc98887770a6106d601180dd012a00847a3847f069a4cac051402980524abc7744029a1ae00a47d790211c0a07ec23288ec8053417473d89f303f6096c7a3847f1efe00840f980292042381411a80dd01461d1c837834d1e3a1c04870901706064022092c22f0df904368a690d081f310b486840f782d6113a06fc195010e13e48e488410f3615c40e940db804a0492058c2330131025e0228334810b13e4699854480ff1ed441240618db61a0202aceab08323852024c57321a6151c36a401f90fe129c1e68013002a1e2a001c0030826102c207801f20362bac746401f8006104c20580971cf2007c1a28ee6803f000c20584131cf22e94001840b082639e40428fef00aa007c7e682eb20463f34346927e803f3fbc4918f4504ce00dc16680611c06273c11f9023221e02c491d8fad031e065410380491efa3c6c00f83e71846044c8038783202a1f4c4504061863e248c7a2807f03e63fbc01b8d311a5e0ee4012810d0eb249cc78d822700863df4611827d0f061dfc3a1873120ee018407b80f901f6082410280db01be06d42cb923c821b3fbc4918f4504ce408c0588fad1efa0e2480a8701216a3c6c17c80430452308c13e9071040902c617880fb0c4a0b3a02ac40b082639e40768e03004a3df407480ef010a3fbc01b82cd09e2109c11186c502da02945d290230fe20bc484d9015021a007c02a922101611b167be8427006e2234058d1f50a21021601b82cd033a2e9485c80b101da03bc07480851efa109c83c844d0cfa1444362804121990e2607e82f10712354204bc0970005209e69d9212812f102c2098aeb20d22d741f491a7071a0f8c23e8dbd1d12387c73f802501fa132497e873b0f5a26b2001c0031d06106c81585d5131248cc0018e83083640ac2ea89891de60fa470391a707c640a404b90268007209c057882707ee403420a902b068a3bcc2bf816d033a3fe441f903105e2000a41fc923175e40a4254849b1ff20d7c001824d06d626aa413c0ed1c0e0fdc806841520560d1477980d90afe449c3e887450002089c82e4197832e1b5a0aec1e302b9087e363821e8b93073c2e442598e320962336c33921ad0f7e33683de8fe3175453647a383b61e8a3dac44d23b11aa610080990e2e2dd2072c1df01c905961cb816484db1bec136408383c6020a326c651270910a636486c71db1096635089ca82fb02f40a983ef02fa1d843f5880d08521b8441f4089811209622e6d36b0e2e1b3c3268bd48a6f075c0ec88b2867b010419e44898192300a027c7150a6e013a103c6732341014e3548eeb0fe23c1c02984191c45014e10387f11e0e3ad4782860b104e1aa4775857f00a630e402e82350f6a102c20a8ef71e0221141e384890f923a74396823919ce29bc77687890b9a1eac441484588fa21a4420d1c909f215c43cd84791ac60432413c6a91dd6009c1034825a3ea27fa3f8c5870d523bac029929f1c4610342f185c51ded1aa63548207840e3732354c6a91d691ed678280531d9e1a3433f89ea8d533c1411a86a91c4600e494f8f070aee182c3da80d907c63bb467388310e524a1c77d91a71e02103c5348ef68f6b3c143548e23253e3c1c3058577046a0f8c776859311a91aa678286a91dee1044780882501ba008c11a8b590992469c77d46a99e0a1aa4783805317fd1aa63da882480a7081c6e680531e0e3ad43f88e231e0a1ed477684190d511fc63f88ef700a63c1c413840b1dd5209e0298f071e0a15dc1038dcd1d6a08d43f88ef70c0e0f8c7768ce710621ca49438efb081e469c780482587c63bb23f8d245056a014e75a8053040e373411a8f0480a7014c94f8e2280a7081c6e6844d1d6a)) (q (ReplayFast.packedGroup 6 0xd72166c00d0b350b2600683548583003458c42bf801a1c12105c00d04150a660068b2e85230034193428f801a0a42144c00d0ef509ce006890a80630034018426d801a1012085c00d0215020e006808284cf00342e74193801a064a12ac00d1865094600684fc8493003463d4247801a2de2078c00d01e108ce00685a4845f003459a422d801a2602040c00d0101088e0068222845700343424229801a16ea112c00d0c89082600685be840f00342b74205801a151a0fec00d0a85046e006811a83e3003427741d3801a137a0e7c00d0995072e0068c50838f003412341c5801a3a120d2c00d0349061e0068186824f00340934123801a048a0ded23908d24c9a0dac3e9018106be895800d26e2137a0cfc10f22a506560068312831f077415e85eb017a0d9c93541719eea390408cc4191ed5043688991a281af00345bf80d70915041e17282e700a502ce147871707ca20d48bc40b183ea0902054c0971335028e11390d7014602a40588227235e106405940b18146089c058823504521e3c78d40b18146089c058822b0f1e373a058c2270f1e380a054c0a90146089c058822b20ba36ba058c0a9044e41746de40a98146089c82e91068147089c05480a320ba392a051c0a90146089c3c78f0f235e10647ca40a98146089c11780a920ba389a054c0a3044e1e3c787822f083246bc78840a3844e37843c78ddf014600dc59092cd0832378a051c22703f101fe11c867303f90146954909922c9001e00383f71da1001e03f8e1900a2371c003823b20b901fe03f84191db9001e754807f1dba3b6c3058e97045615fc0518ea1159a20c43be906f000d028e051807f1dba10644918e1880a301fc76e857f01463aa476d84190c16386420a840b12463b6476a8ea1016227a474b8051047202a2058c05d0e3e003403f80a31d523b7476d84191c32105476c840b1daa00dc922808720223afc055818f032a248c3058051015202c4083821520c212fc2188560820f3aa403f8edd1db6028c20a8ed908323864028840b1daa182c95482251da615b426d839c816308343348b028153437c2b28567021a0882051cea9001a036403f8edd2616371c1fb8ed1082a102c20c8ed91daa3864043803709e2088c8318edb004e01fc76e857f0c16490c47f8ed30e0e3a5a03fd29f1c32028c6e380231d52037403f8ed5144a10441f18ed91da63b6c11a8b59234e3b5a03fc00d1c32028c6e380231d52037421380210b8a3b6c11a807f0b0a0f8c98b8ed3089a112459a8b5911ce138c475407f8146371c7548edb1c3203740108ed100fe105c75f8ed90d8e014c33c85870bc61a2422688ea814738641f483e71da201fc5128edb1da6161c20b802b1d7e17142c985e31db219fc3638607190a2f6203fc00d06464c2c76880a31daa1024214804100fe3aa2051c44d0b8a475a044c00d011102661b182c9124d025e16f82ec80f70b6485a801b104e0ef203cc5f9269d010e29b8ae8801b0fdc04c82cd020e01ec0218c9700f2200c5df8c93001a30240548ba5197101e603d807919724a6403d8043192e01e465c88531926041c166857b18120b8407d89ee80f30b34015807b0086325c083857b013201e41168c93107231746a287cf0d2e0f1a021c11900f62ddc02182cd012e0c8c5c2409780f6025400680af174a200c0b68a528087041c04c822f059a0e5c1c980d92512010a03dc7030de2041c03d8095001a025c94f861f0232200c04c822b059a1be41cb86ff07320e4c14486df174a03641a0867500862dec5b582e91751025e03d86f90e061bc437f8393012e0a2494f861e812f01ec04c820107320e4c99987b880f70e641ca807b10ca0b3461f85ee80f705c422680b1020e02641cb839300f62c0c886860b14be214c04b83b5014609f41538c730dce31b2051c39912e60e641c98979072e0e641908974812f02641cb8399191a025c13e897480f705c422680d90162041c04c822b059a31c45e4802b00f60ed43ca8cfc80f72f2403d809904fa00841ca83990726337c0cf8d45197e09241a5878315ae2b3c3a583790145067e66f8bc9072a06f40e28399072630440cf81731176281c1f98a0282e305c405881af0042072c37886ff08924cd43478a44835f0264100871e81630b3408c825501622ee420c8323191902c604c827d035e02c208cc23f152902c6166809904020e641c981190f722f3c11f8b8301ba02c20d7c021072a0e641c98c5a820f041c68983950e06026410081af106a041c0de81c507320e4c6588c87004209f45408a7f06960dbc66989271a8a2fb20d7c099072a0e640d780952516200c4c98cb1190e219c66941af9b360b320b8c6f90de21bfc1c98288820f041c04a82cd082e366c3668d8c82331be41ca8703039e1bc437f839313e60ed41c3928f0c3e0a22083ccb1004202641ca839910062fbc6698c43190e09f44588a7e815312940e340438086009c2bd859515e1025e04c8bb519a901c607092148053195c9a88684804b009401490d71c0900a6012905d005209cc7bf9021046a00940148ff1255e480427f8a46804b40841138239047e3c7470280430b2a01c4012827b07e20822012c0971e8e02a411f8e0500e2009408b82391e3a010c7bf8021044e00a47f882dd1cf60dfc032873f0e92028c03e900f0f12423204bc23f1c0a) (q (ReplayFast.packedGroup 6 0x6640e98c17093a040c09789d313c211a44ed412f8a7e14ec22389c70a42270a081c103015e04ba0e9c19920b204ba0ccc12f01be06641a28c16833302ac06f83631a4e117c3fb884d0c4601f469b8d511a0e066495a8d308333037c09780ab05de338c85c807520b9040e06f827d23d614ec29c852b1585037e06f812f068a040c013802d16d9040e0558499037e439c3e6880906d9037e097802f01be0664081812c81bf037c055849907ce30749d88c3081bf02ac24c812f01da00bc03e8117005a4ee40df8d9d1afe102c6b480df143d04be00f80ab17ae04bc5d8802d094a074a1bfc4a50a7a14e49dd920a83a706fc5f8412f803e04bc5f3801f01564f1c5f8412f803e12ac08481d3025e2f820e9c01f17a212ac29d853909f21f141e88da11a662eec1af8bc503a60d2c2a68b22825f007c03e840b17ed0426084812e84fb008464f42698826106469040318a7e14f401887d904d20ed46a942698a7a14e433b929b09ce4ed46a340318a7a14e4397880908be139c33b8d7e803f09f403e80ab003e34dc1f18d571b3a4a6c2bc86770e5220c43d69128803f09f4055853f0a7a00c41348d3107d2354c5d1804507a61f643978809082635a41b6801f08fa120c24a93d11afe21fc6c7401f88be35fc00f841b1b1d0db629e853927a613a2134c3e31a6100c613e80ab00620f8c134849d0906125460b8d271a560db42098d2086db10b49908c6f1b4109a601883e3015609f433b853f0a7614f429c84e7100a1fdc209845f1a42349c216929d18f2106c1348d2b09f22ada018c0ab04fa19dc29e85390062346c1b684e7100a1fdc209845f1a82351c00f841b1a990db60558483092a351c6a6801f08263502018c6770afa14f429c929b0b261f6439488091062139c2da847d093a1254113836d07d24c2c60b8d2b006244ea1b6c2270ab909f6055802b053a01f420c8d9c84cb1264055407d81564a7c03e839704ca0db41ca827c86db0db41918bcb0a7a14e42c391d90bc62eec24c867b0b8a139c5f0880500be4f0a1b6c53f0a72112c22183951571099613282a38b8a475c29f8539089a09f42208449013e244a132c07d072e1034132838904f9099603e8397081a105c6b286cd1a1a161c9528c7f04ca0a8c493817327890a7624c81be80fb161494f80ab0a7e14e41f1807d073217145ff837f0c3a11042248cb3053a0db203ec3e30a7e14ec29e8539073a2f6c6a9807d0cee0ef42738805100e017c42783f90abe14ba1dec47d093a45b460e439d87d214fc29e839d25360ed61e9804517450e762c287d90fae1ca440487e110624f0c1ce8c890b8e0dfc659439d8b2615e42c2853d0a7219dc27385af08fa1274303916d254a30121ccc53d0a7235a46a0867725361f6440484e708fa12748b68c20872f4a7c5eb80ab0a7e34c433b8397089610fc8f583230d1a2aec0508a32872f14e41cb83230d1a2b2404f8920872f14fc29c844315b2092c5a5439580422f021c9c61b120506fe29e8539037d0e260108ca686ff109c010853f0a7a14e42f1861d06fe1a841198ab5088a2b021bfc53f0a7614e455b844515850d9e594925086c7120c693435da1ce0d5e853929a837f06fc87342a38a7614e430040ab99760084055827d8a7e14e42248441157102ae65d80210a7e14e4055844308962ae2055c0ab1b52161c9528c8f1976178c2e28d7300424f0c3f38785108609f4633827b0a720a8c474823921f60ecc0578af317f902ae1ab80ab07ce2eaa055c35707c634f4055841917f902ae1ab835d1ae60f8c0558d3c86bb0d5c20583e31a790d5e6ae835d0e5220c41ab8c670b32368c65d8577014620521abc35716262eaa1aed29b1b450d5e29f853d008a0f4c39488311b46164c90c8cba81f314fc29e93aa815732ec20a8d97006e15fc043835701560364077835d1aba10b407c808f0ada088c112906307c10d7601392431b450d5e1e2816d0332014c06f8baf1b110cb60018436851b17842ef822e841741141f5415d80424bd20acc3ed0c3101b6036894f049a01b40ae832d089611340ac85db051a110c1058b1d0bd6270a196c44b089a01b452e8b550cca48045b1428d865a2642105c1e113a505760369201089610e20acc021157a0ae4526406d849a25f403681590042259a0acc15d047205620aed30b01920a343da921f0896162c6018ba503fe0fdc317928f25f6004c8d688490d31056698581591bb6089c06c8f6516ba2c2c7ad4159a6162e94958831f1042020a036c97d00da0932041c9a106422642036c06d01060e6c226930b0896110c0208e750d1a18ca066c1e302b203b41054083819a083c064930b251e020c221804116ba1392066d30b00820902036c36906ae0e6c59c835d06d203340f180c902ba1ecc947810b00d90d761ae837b11c90d76493837714210d5e06487dd051a1ed49714355884e41e4474434f8dae254c367434da3263be40294349a1760d3c0a88a34867b249c0ec81d711c1021647d8b1115fe0a5c582400d801a021219ac00d10810c9e006833c805300340144049801a012206fc00d01bd040e0068102862700342454311801a0c42181c00d11f10a6e006829a85fb003439e4075801a01d2176c00d0ee90ba600682fc85cb00343d242df801a144a020c00d00810b76006856a811b003404642cf801a) (ReplayFast.packedGroup 6 0x1a2c61e40a187ee43ec05580f90a560334947879b01924b1c05040cd815603e40cd853321ae03ac06640f9a1f603e4985928f0192144207cd30b251e078c0658a74815702ac44a930b25f502ae87d852b26164a3c97d80c90f364e04050c511185101fe0108a4f158e0ae45564035806a00844b688a900fe3e6c9ba407f804211344b7842712c6144415c913d128100d623e8021006a25044b68519115205b4010844d12de435c33e91ab057220644b1876303d206a49b78343012a060c3908369076100d6010896d0a3211f418f8021115211344b7870f2356208c3e1895d26e6258c19d9368806312047b7401f80622e9400f4031803e057c05580a10a9e03e403f80310d8e00d420c8d82806b007c05586c7006a01fc01893ad083230d207cc4f90f360b32055c0ff02bd028629d853902ea028451f853f168e00c422180f8814300c40c3809d00fe10640998175006a0f1400f853d0a7202840b980ab123102860188187014214fc29c84431571061e018807f0a7205d420c853f145e14f451d8133006a0f1400f80ab82be1b1c1ec84f9186a355c9e480ab1b3904ce0ba80310266113422081738a7e14e4517809d122504ce00f8173055604ca0bac175026600d40ba801f0d92069a0bac01f0d8e00d403f80310a7614e42958419186a14cc24d8b5082e701fc018840d082e359201ac03502bf01fc018801f081a106420b8d6f0d8e359201ac03501ff03fc09940f58b061bac07a410389aa344426b40ff854600c201ac0ff003e0bfc00f807f00621064363803100fe00ac6c18cd71b3a00d42409145022d03fe03f8031003e14f429c9053261203fc08182ff0d8e4814009815f085a10fc8058b4d083212046c1415f811e100c84686cb239d040e00f9053261203fc9028013020611dc79d813380fe00c420c84171b25040e29d853d0a724984081842d087e04ca07fc01f0a7e14ec29e8539096e12c4930909901fd04ce8058b56820714fc29d853d21322d0207cc09d123903d637481bc80ff00c403f8133020603d4299803100fe04cc081815f01ea14ec29c80f90a562d4207cc03100fe04cc60b815f01ea14ec29c80f913c103d603f80f502e600c40998103003e34ac64590ef07be18ac2088d210782062a0b9c53902be14fc4e4415f806204cc03f91eb0207305c081843f089614fc0af812f1195057e29f80a1013a238a081c01f0a7e14e40818a2f02ea05cc0cb8d2a8207110c29c810311a204be04f89268207110c29c80a115e503d6018853d0a7203d40818a3b15b2110c04e8918820714fc29e844b087e28b404e891081eb14fc29d853d01ea040c21f85251681040e29d853d0a7214ac5ab40f580fe04cc69591eb01e903e600f84851a4e13e4134819881eb14240d3836900621b9429d853d0a722d5c56c815f0836110422181a116b624640f28bad166101fe099801f07d20f8c03f8b5d08fa12cc25680f516da2e345cb93b3030d03d607a8103275a351a07ac53b0a72307461580f9025e1f6203fc01f07ae0fa40188b5d07c6007c29f853b0a7a14e423e84ad037e2db46138c1d00fe118460680f519f610ec93080ff96ae10fc5a0407f8a7e14ec07f846100fd06fe0ba93ad1af1069628383cc83331b1c69b41978d96341a0c5c41b1a6d061e94d80f9174500c60188bb102674a6400f412f9026147a06fc03b24f100d631380ff08cd00c606f87cd101200d45f5803117ae14f429c872a81bf00c45eb802d01be11f40974035806200d45eb412f97e2045e2bd83c68063037c23e803081bf037c5f5853d0a72125c5ae8bd7005a2fc42bd93bb078d037e01a8b5d17ad00d624d803117ae00d45b383e717b62fc4055c357240d01f639b854d024d00d60188bd7003e14f429c84e910121f34893857f0d8e2fda018c3e907c62d9c0818bda803f00d45ae801f006200d4055847d07c62f6c9d88bf0806300d422d8035022e00c405593b101be01f403fc3e3183901f601a803907c602ac9568807109e1fec33b8809106e04949d8807d1aae314c665864300fe155467440df8156045c9d880df006a0fa45c64117806a0f8c6a9810307d22e8a081c53d0a721ea407c4031806a0fa405583e316ba11f4257803081bf0f8c01ac0ab01be00d49e68265006b040c06f807d025e062c08b8133082a00d42048d6e806b00d4534413381be04bc0c58103022e00d403e8d93081629a46b2411781be04bc08b80ab06fe01f46158415186904be08180df003e14ec29c8bd71a5604bc40893bd0a3d04be00f8bd702061364394807d1a6e037c695840f1a42045c29f853b0a7203e468d842d098a2cf412c8b3a822f040c06f801f00fa045c5eb8d371a562e1c20786b91a41045e0558499022e040c06f807d025e364c5ce81331856102c6b28197233504ce06f80ab005a0f9c6a6835d1b1d04be03e812f082a3674055802d053904be081811700fa105426c8c34822f037c0c5410381be045c081813300fa04ba099c01f26162d9a08bc11701be007c03e819917ae305c07780e9006a061c09981a5215a4dea0ccc1990156126401380ab037e10546c74199804e01f40558d93093e06fc6ce412f81da04ba0c5c01f00fa2fdc20a8bea822f045c06f853f0a72062c262844b08862cf2097cb9d082a2e9a081c01f17ae03b45c340df815614ec29e853901be))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae03d86cb01560e041fb898481572e941fb8017070e01ec32886cb0d7e1b240af80ab0591057e62a80210e7101ee318807b0b16195a03dc6bf0d6618c403d849118f901ee36486bf0c9e18c435983f702be058403d816f2401058631883530d961b2435f864f0d660fdc5ea911302c204dc99b815f261619b406b92a117024894088407b85b2006c85a92f10f6e0fac104857300f642cc2e9416f8cae199c19c8d3482c3044c85f8477061e11e20afc63106a2427400e825c827f3f7c7ea8dfb0c8e3b32099c93f12620cbc49540ed9bb63d8475386471eb9035e00b80ae81a307d411040cd89a6005466440b5844a277a049c0a300b1013e1a58a9e802f013c9008016809f005c02786c70d924a6409f4079994226f2027c04f002e01e4049401f803e1db2058c01f0ed5028635f86b3024d013e02780a1004225bc63190fb0042258a027c04f0569029e7b18f67082a3d6a049cba501fd01e603c804f002e1af43588127039e14cc8f5858b07ee4c040ff865700221a0c248866504822a9c07685c112d1013e00b80930bfe17ec37b8079009e029c83980ab884e3152053ca37084e1bb437d80170a5609b48398c28809f005c049804f0c62162c437404f802e01e405380930bfe49d430186fb21f6162c98081ff0022013c0e292f2814f2f1c3658c8a809f01e404986030bfe1bec00b804f04821b2c5e381c4809f005c2c59299084e1bd437686fb21f6298c645930322360fdc05882410022005467d8319038a17f4027815e8127024c00b80a1014e19542e686ed0b41029e0498079084e2d7462a409380f21bb437d852b0a6609245ae84a080f32e9400b403d84120faa014c02907d5005e00b803d014e028487d80790a5614cc049819b01560084474842713f21c5c13587710bc2177c35a916d04660d640b78cc515ed02ae05580790126066c299803d19a2025a055c093007a4b1c05580b4812701e4299852b0a12005c01e80a121f647ac04988e9019a1b341fa8cff01a2035c23c801520f5035e1fb8f8e81a32c444be8a9111f62c3c04f8bb6819b00f43468017019a028487d809311d201e42998b5d033a00f483389d701cd033604980a1007a005c87d88e919fe1d7c05ac68b1929024e01e80a704d61c5c03c85330a56005c87d8b5d0266035c066861f24c624240d685f722be057c05a871f063600cc04940b5847602d203cc079002e00f405090fb02da03440b086d716e604a41fb8383056a1e7447492e102e6131419241739eb63da475382c51e99058600b80d1007a029c0b086c30d6e41ec8fe801101624d9a0b0c079027f161c43181a681a301e400b803d014e028487d813f0b0e0fdc0b080d111d2109c4db85df057e068c14a4161a3aa0e0c92481a681a301e4970813f0b0e005c01e929f20f647f40d38c8b00220054361817322ce05d416d8571052a03444eb816082eb4b8460a89d7179905ce85f90a106321a4433585c502e90586053803d044e05b47ad8f691d4e376c2c081d0827f01e400b803d014243ec36b913116e604a41fb8383056a23a4970816110c600dc2b4813f1eb63d8c53484091ebd04fe01b817321420c6435589d7027e021c2618175854211ea0b9d0bf22ce275a0b0d2e11916039c4eb88f10631057e88680e680f34b1c84280a1002e43ec03c88e901ff0fdc62a40eb91221aaa03cc7170ab2186c5b94017802e02848f58078802f03ac07f801702be4dac854415f81fe005c099c69b014d03fe075803d014e4844106913119460e0c31a401781d600f407f801702531c543934017a1f6443407f8017070603ac05091eb0252159c227914d18262e7c88f83e3022104a6075803d07ee218c19940ff814247ac22791d92299005e01e80eb01421b5c651868b002d03b62958c01229a1eaa075c5330a5602848f580eb0e2e1c542278cdd07b204a2075c0a1014e03ac8f580790a6600f407686b501fe09ac2f085df046630f2094d1eb187903fe346801681db028405380eb23d601e4299852b007a43ec3af86d1019a48449b58207089e1a2c8a68cdd180227141f183d905e6025c0108cc5209903ae366853316ba1974366819d007a029c05090fb23d6113c8a681610d1a30042db40d78e2e03aa01ec03d0e2e035c94f80eb8ee23eec30f40d7807a1c5c1fb80eb0c3e109c5b985f70a560b4a01ec03d014e08fc07583f7142647ac0508239089e487c87d88e901da035c07cc7891851035e1fb80a7044e028487d816d006e248c53488631aee4754150856908f20b6c7c784a3199a067406b81d11d5903b61fb803d141503ae05080db87ee0c8a06bceab1f023d4425d80da819b1a8c612403d814e08fc01e40ab86521d7a01ec03d01561ffc01e84c1015700f4055875f26f6029c87d80cd0682083401d8cc0819b00f4055937b01421b5c9a58191007628dc189843501ad02ae01e819b16e644c41c19085014e028487d82b507ee474c4198569260e0d0418e81c902f2315201ec0a7014247ac055803d22da1a6c094916317fe10f2055c0a10645029e19b90fb18e9029653e8346814302845d280cd0156028407480a5014e03b40f190fb0dae2dcc1c1818d032603ac42e886320ba468c2b284bf048103ae0769061064d033694f80a0815747ac87d80a101da067429980a7014a03a4147906320c24a7c5d283270ebe) (ReplayFast.packedGroup 6 0x23da08ac035084e1f74108820f23461c54985811510560fdc13b41158082099c6964075a0ba2e9403a410f82a248a2058c0b10f2209fa085c55b241a045a081c09d025d03d634d803481df04c4620802281c304c49b7814d004501f621f807c81bb220462082bd1155033e070852d01de217c0dc914901ba014432a90d302c201ec328842b019e10fc07a867121421e9c18e40f5a21a0d0419990dd080d03be42f81b92292038406e852d07c612b408140e18a5a47ac067843f00a216e496084011ef2217c0dc91490a5a1c648f5805110a20f2467040dd8a5a1c6402880e12631033e29080f4816704c400340ad8e2a2bf2040c58708860e4c05680b301960202059cd350756277a040c3f7015a02042c385e30b8a4c2c1c98bf900ca014405983ab04ed02ce8ae8c0f002e02cc0858cc512fe1e841308b448167457432f86bb055e02ca040d30b0182110c07780170e3e13949548037028e0202064c017026102ce28091d0815b4c2c12b4087986e0d1a03fc3e307c22dbc25e406580ca4c2c36686c70d821b4c0328017043e04c403280170d9a1b1c03f83f517f21b041d787b500a2087c29a91ef0b0e0e4c0fe930b0d1a014483d8011002a09dc16d8671221a1e340f3407f843e2d72032c0510d8e0f0c2c391d904aa199c332868d002e178c2e283930d6a0fd436086cd089e0c8c53592e9053611bc0e188490796033a028c44b01b61124032868d08960ecc00b8719015e01441e185510376161c8ec83e906aa02fc2f14065a3d6019422583b30d8e02bc22491d907ee0aac13c91d080cb112c1d987190d8e02bc2a8822923b206ec02882ab06aa0fa48e840518b0e4a9438c89030bc6081403283c30aa206ec83c843f0182090412b9165099e0142032c0c10482199421f916504ad014e8e18340808b17e408a403980420612017c60b0005008e0228ecd004600bc7608b5d234e00e476540459d4e008c0178ec10a1247f46e28b5d1d9612cc3cc83e3046a014c3998ec2807312cc1f180b300a500be7658ea7005e3b348fe8dc5004608d43638a3900a500be017825f1b8a3b2c03f87cb107a1f24396857f1d4e008430592190aae1772017c5d5005d008e75380391c2e3b2405680870072385c8fe8dc507c62d74765802301ba3b0c11a804516b2019426487451d8e20ec2568cf500a5021e01c8e17010e3b22056c41b1d99021e20b8ec080733b2401c8ec1010e00e47608ec9002e02bc204844318363b12043c4151d9900e676480391d8a103c94f8ecc80733b2c1f180871d8600e486184011d9a10941f48dc523f21ca40644039810e00e405683e31d9600e4226844308963a9c60d90d11d9a159c3059045034a230c23540c9906222d4753402f87d23b049858ecd0832385c017840b14d23b1203fc57f00fe0f1a059cec3023e3b1a03fc47d16ba3b0420c840b082a385c7628ec9066a3f2201ac03500fe043c059407f80fe181c01091f321ae030401a91f500fe109c01a8fd90fba468c0648287068502ce010894080ff00844a0807f016600d408784270236080c1a181f710f5046e1c0803480ff008403f8017124d01fe03f80b3089200844b080350042043c4b6897102a2008438588a910b60dcc4ae40b3804225ba03fc021160100d686b80c1068e02cc86b80c1063e1134168827b190627fc142811b01b200840af8139251e07ac493807f006a01b428d8715233e194436883691496258a0afc0b321ae030454e8c8281671c6c118829f084e187c2ef85e102be21d410c866f0165057e0af833f066d057e11884270229046e3da89fe822b0a3447e410f844e1e3c86b80a3240213448c1410da1420f842cf850a8217261c680897881e31a6c15a87650b9903a62b285670c9503861e4885081a71f7c7bf40cb8f6a468a055c6530c5e2992046c3eb0b12082a044c493092e3aaa03cc0171aa901ae1ed8c2880b7278c3ae40298b1618c401486a300f100a6035805b037206dc03d91f5089a18c40788089011a1b5401483412092195c18484890966049c2e5860507d500a6044805b036e06e407886310ca2099c5ae8028811b016c0db81b9044607fc03d91f50e2a18c482484890d7a01ac01f80910221022602d81b700f618c41b2807985b600540ff406b80b607ac0dc81b703aa01ec8fa8017089a0c7c31885d50d8e1aec35787b5021e04341b2830919f242fc7d582dd058213742f2886f235e0ce4070806a80b701ec226863102e6016c35d86af0f6a05bc14c8cf9261901ae069846b00f2286c8ca405b8c6201ec00b83f7011231940858273022a0c2418386a3024605940a5835b02d201ac97d8095215e00dc86f805b0672195c0b0808d06e20efc123408d8c620ce432b807b23ea005c226831f0356038428484a9213211ac03c926d0e2221843ab893a80d701ac86b4089838602341fb801700f618c4044810f22420c1498480e90156194419c936f0146085c00340aba17e032c06281c301561a62074c631038601ec044912105b6005400b81c9010102260e4808d07ee18c40b980890236099c074807b23ea057a046c3f70c6205cc03d802102ea024404680e9185102360468c6482eb218c2d841738912032408a416f90de032c16741618e322a220afc34100f602ac0888443128d02ae3188657095242642c8407b80f61b2c05583f71729)) (q (ReplayFast.packedGroup 6 0x3b65c489d5031e270a066cc3d00a230f421f8549076605a40b783e907c641cc06680ec82df05bc07341699712006c0ae8adb054a0af44ea816909c20ab20b7cf671eb63f8420a865b21b905760df88b682431c745ea406fa23601ba07bce410d96393a037c6ad00de1fca079c01b14d103ae31d8da081af00a43b840cb81ae00a40658717043a3edc03c82b507ee162c0ff801308e216c43658c5481b300a447e40d78052032c38b821d00f211344548017056a17d42f986f702624dbc0cc40cb805211349b582b50ee242a42fb80cb074e035c91184b501b1035e1fb80d681b3217c07b40d7819600a438b821d02d60bda065c029141a3edc15a817b0bee4dac8548717043a498c00b8079118e43340dc80cb07d2302c4cd80d3260225dc2b482d718b231a4037895e81a74b041288c28819700a438b821d002e01e401488c7089a181c0608c0b044e0fdc73b81a0818f00a493140af803602ba05ac083049902c600d83ba80ff006c06b407580520ad2037c2b70b1e289a036d20305f9015e04e90f4809b07641b783a280830e44058402f813a04ca014d1fd07ee0fac2208029010245941f3871e80530f7416f401b808200a4017804d0036015c2258017018e1c541a7850900da44fc4d18185173101b61b481ab15e90106014801b261601b4020804d00ae112c22689e71ece176c4b6406d80fe0c9a020c029005e013402b83f710c242f48c785090f7e1b5c4178041133a13148568c54808300a4017844b089a275403685ed02de10e2014c02f009a006c225844d0196194400b8e75008200a4430918f0a36275403689271422176c2f68b168053010406580170ca204c4017801b00ae0fdc225805901a601d400380290d061b2c1c380a108e601bc69940418036112c06580171cea1944098802f009a02d44d1805901a625b40208667000e176c05085e5232902d606580170ca200bc02680b5031644fc8fd8517126902d600b802f1256005c28d80b480df4cbc03740cb818e00bc026844d0196010443080170a3624f2065c0c7088600bc026801b00ae112c06580d925ce1efc41780eb0bb605bc99e81210c2617945a58ae10b5a299c89e83411ecd03ae225896c81b3032c017801b0896005c069c18b0e45032e0638443005e013400d805710c2034c28d801701960da44a381428197078449393391265031e017804d0036112c00b880b026647ec0c58133018b0dec4ae40b592ba057449540758262008c02cc2f513a500be00d844b137a006c4b1844d137e005c498802f0e11013600d80ca8083112c22689e6805f110c0e8401b889a4c2c02b804d003600bc1fb915d23ea01043658075032100be4ab80351bc6176c4a0401ba2ba01d400d4025802e16e200dc04d003607a41fb930b01e606a406280c7004a0fac0179299032500be9a6871f0dd64aa401d80ea804b4c2c1fb83eb03d2112c98580d9009a00043a287d10e7e1e5c07992fb10fa006c1cd805707ee11348ae81e3016a30a4196802f004225bc9b4897108fa16ac02c8024816b03140f481cb0806100405a826283c745740f4930b01e6031443e92fb0396015c1fb85b3008200d46148ad118a902d690191f50d96473202cc027078d01360518227261641740d485a880374e24390801b0d0607a4985804d01e6172492b83f700ae00d4614404d974a006e9c4925703d2433c98583f707d61d44051804d08861c842258687174219844ef80b5003613ec02c40d387ee142406941d38042176c42341d18bd626d20bec737011e1004699879b0246006400e817c829b0fbc0a641cf865e27320e4cc5905de0b8c75240f58666303c2e285870392178c07a86a6839317147ad80350b0e1a6c2f141c5925624c4190892c8387195c901862f05d906fe45c88c0837b077c9204113822607c20b3c167080502061fb808083571a8c0a141a78262220401141a383da43320d0ce431c9636cc3ad8e4e825f036c0974089892602247bd419b8b16437a052c0a5181d034e122839f01a506560ec850f1b0d05360a9809d24d22f943b086db101a13da040c057064500c60188f6a805f00bc161405780ae0202052cbdd0299015e9858057008246ba03fc0410149015e3da80290d921abc1b086c7002e4c2c226844307ee2fe40ca82ab07d6015c03f924f03360f8426792a680ff4c2c22686c707ea2fe403f92fb0d4901fe221844d032a4c2c1fb83eb00ae1abc36486c70e1a08ac8fa83f500520d0403f830d0ce21ebc549407fa61611341fb83eb0d5e1b24363870d0456110c8fa8bf9002e0acc1a0909900fd066e6d3822c8333040c70a41979d0e235c826858f0659064e020804d068d06463c08dbb14a238220c6c2f11d49041e0838b8a83170de41bb8926830f14b4028864c822b032c08a410f86e6043a0c2c3390615016e254805a819b12b406640ad8ca202b2084c4ab0211032e065851082fb0ea409341798a2a05f20b9c08b060505be010830082430a9c090416993ba0af44dc41658c8e39720afc017070d042e2bd810a827704ec8c441478a523e62040c44d010104e606d88e8825f008408dc96f004237a208bc623090613242314045808a09ba08ac0211d3225ba06dc0cb022a487c22780db0cb9045611c8034819700d421387dd0472109c01a913d022a00848ae8cc52346032c1fb801712f6) (q (ReplayFast.packedGroup 6 0x16f428e4059802e148c324864f003e444c8a78181008621bc37d806900b207a40df8185035246fc9bb83a480b3193c324801f10de005c889914f030201644994069863e3cb202cc0170a461b2c28486490ca2063c0778a23140e0ce41f7815726b6285c121819e8023444c11386fb1a6a028c06880110eb1015e00f86fb002e34d419d8057124a1924327801f19ee444c37d8d35067648b405140578d9643fc1b9801f19ee192432791130df634d419d922d00ae18e402c80a3129101663ae93cb27b1015e00f8cf70c92193c88986fb0ca234d419d922d0125007e36586b10456424c00f40418e1e02fa00fc6510d621c5409386650d96015c3279285092219240cf85d127aa2b2c020801f0456013400b8059038a03144c6405996ba3f2202bc0170285010632880c8803f005c0c5864f0d621c5409392850cca08ac24886c70d9601343248651002e050c0cf82430ba2094c9ea8245003e0df40e280ee803f249c540838b03d608cc54c8aa9155602ec09e8153003e01044078452809b194402680570e2a08ac248806900b2020c5d2808596ba03d202cc0690ca2013402b87150456124402c80170d96062c04180af034e396404e893480d3013438a805704561244328815b002e02d407740578ca21924327914f13aa056c08781d110de2c9c8898641002e2884042850900ae1d343f5919d07da07c41e78051009a01a40b185151655015e0ad805703a1043e32882050ca20214284864f0c92014402687150daa0da48a789d5222625f405d91a50c9e19244378051009a1c5404285090daa0da4328914f13aa056c00b8a2b0446106c14b40858ca2056c324864f2226453c32089d512fa0214087814b13a64444118414b821e0214328815b0c92193c889914f0c8227544be886f0296074459381d70176057407187670e9a05440a987eb16362cac8ce852302b10576328815b0296074404e810e8297043c042865102b619243279113229e19044ea897d10de005c0ec91a90f821eec3b490d902ba078c8ed82430262083c003817f22ae01ec0a593930395057608780850ca21924327914f13aa056c88986412352432c3e0410f810a19440ad86490c9e444c8a7864113aa21bc00b81e1144228ac11181dd0e220e8c8f68296810b194400b808512690396072854a810b0da4328815b0c92193c889914f0c8227544be886f00a2016400b837906fa227466c889f03a22c9c087808513a5043e0e890c501662caa02cc65102b6005c5088aff00b20dec54840b3870a015a042c0e523550166328815b15fe005c5088059161e021410f91fa810b1924327812080b3194400b8a1102b611240fe809d087e0212026c65102b6005c35186a100b228440fe8afb15fe02cc587844913aa087c388804d0f821da4623836f02a249a2059c65102b6016457f801714221a8c57d836f0d422c340fe850f237208bc4ea40598d4619440ad801700b202361318cd880b3194400b86b3016619440ad8017021e02343d887bb0d461acc02c815d041e26ac3898b0912cd043e04687b10f761a8c359865102b6005c2248131008605744ea82630e22001c06e83a2811b193c869869f0d421a8c35986b10d2619440ad80170e2a06544e9813102ba098c00389ab021e0d2416382e108922684098800701ba3d642a881b90cda183c2d1808d02ed065600b86510d461acc0ca815d826205720cac0170ca2224c32790d30d421a8c34986f30e2a1c4c131821b063e0e843e0881f04ca06544e842658ca2005c49a421b93560d2408789a1058e0c5c10a821b05d1098e1b583791431043e087922b1469098600b826104c6145c89f426386d60de44974261802e24ac4c5851911090136508804d15f5097e0c58374824300a4090405783ae015a12ec5810919049633b812480e300a403842578052197212ac029215109460149214845f00a49b541f192fa46f459341db83b6075c0f842298412069a054c68d181602a2028c05100c9029653883ac80cb0fdc11780290102019448d86c7253e0aac0524065845e00a4114879f00c908be0328081118502fe74081b1037901960328081017e1a3461640bf80ca0204014891b02290196014806507ee02fc4779299011102fe01480bf07ee01fc032808113ae03d205fc02907ee161c03f806501024cdc05f822e815700a47db40698cca01a495c81c1270a1414055424d9a3a0fa4196415d9882336400340ed81da0572123cf81082a3e4a00dc01b26a5046e00d811a825f006c0974139803604e20d3c01b034d091600d86088073006c01c4235803639da06ec01b01b908ce00d833c810b006c042409980360262021c01b008508c600d838e845b006c1724229803627c2112c01b0f45030e00d80c28447006c316422180360aa210fc01b0e69087600d8af28433006c4a54217803625620aec01b02b9084600d8922841f006c440420b8036245a104c01b135d081e00d90b883df006c0f74205803622da101c01b117d07f600d88fa83ef006c45641f18036239a0f6c01b115107ae00d88e083d3006c46241e7803623720f2c01b11c5078e00d890e83c3006c46641d18036241a0e5c01b120906fe00d88ce8357006c46041a9803623220ccc01b1149064e00d88b28323006c48641858036232a0bdc01b089d05be0d586d482d3263c499811d1385) (ReplayFast.packedGroup 6 0xfdc01480251c9a3dfc01589f31ece00241fb8f7f0052120424c8f8d01be3e62000c3f7000100a61fb80290002378a014c3e91d663dfc01489f31ecd00a624d802d1f2a042c5898f108013042c7ca40019efe00040128c2918aa002494c8f9924161f1c3e687c90e52202439680291f1a1f1408484ab01d63cac7ba85b106be013c7aa40299f2a000c33b8125250e3c447c18707085a131c539817a801312642408f9905fe3e32000c0011d663dfc24d802700620f1c01487d11f061d147ca800900ce089c05182370ea23d9c17c83050c7e3d540cd80fb1c9a027441440099efe126c004882902da02740578e4c8003000c7598f7f0936009c02e820300620f1c0318a8f0fa21f340048f110e8a202441480011f2a089c2d68237230613b40d58cf714ae064a018c8af1f2900a61e7828a801b00540364003801a000c3c7400d8052000c01a800d00fe30a200cc6cb2406059a009c019003a022c0a48122801b000c0fd81f90ace004c2208402800701e412b83f7002e00fc03a85f70c7a004c06385f51a66011c001801d026a0064224871701960c7c034803100520364859805b00de0224006894280df005c62a85090d9603540b889470119016e0188607007e01d42fb863d0bea005c00980c71a66011c00e813500d2089c0d08ae3013100fe03480291851000e02d8031048201a4063822f0006089c0148607257a01bc1f5858d16ba11f401f8c0b0aa620dc4168071002e1aa412a80d70c420da4825893f01ee02740d540719ece38fc2098f5e807f00c403783eb16ba00fc30880f080df016c034802907c630a202dc03104821124063822f0882032c00b8717045a07d412480130032022c55381ef0622043402d80478e2e00a40238afc80b72d741f5403187d2031c01480d9088201cc0348031047e005c6148c55012201bc38b80d2806301a41f380d90892031c0148031185231545229369028205aa018c0690882036402e8449018e005c02d8927006245ec0dc9335148900c64ad896d042e00c406187131429016e01480e6809b00440264031954a07ac55680bd142a1c2c0188ab0808b004499d403d931e073c4da400380f2005c22080450052016c846803d047a0fa400190c700d1016e01483f7065900f612b8441211a016c1f68449008a00a43038071007a020c7488dbd07ee38e473c85bd004e0bea041c92703b6027410e81e703ca1c4c28d8a1d23c501c6220908d00b601c4065821880e3392c034c42704a200e2017c02f041101161fb807f088200a4196908d0b861f6c034804480b700a43f940458e3e00a41f59169008a016c95480ab0fe63312034c029002e02bc02e824d07d21104846823b018e000c86392bd00e200e2001cf951efa000c20c91991c95016e2168707213245a4086863b0ce21cdc1e884f905120ffc2a685670d5205ea005c08300d237bc0058df5234e37dc02d840f1be5016e0348def00b602c46da400b80b636d40348def0422374c2de83e31be20edc6fc85770126008c07e800b174a37f202dc09500b5002e31185930992045c3fc872f0faa002c2b1405b80d237bc01f83e31be237e402d91a70c2237d408f8dfc812701a46f7858d004a0e3402d406980d2020e0288dfa80d30f140418068810f0d4416a81ad04b607ec875815e810700dc20580f31be501a62ea89a680b736d420d8df680b3106c1e6907307c612b40118a491fa5015e008868c809b014423a4047838e1bda01ec1ed073600f415e896f0892036c01c403d863e00f4023844912dd011e0c7843f12c900f618f918f12d900c6008868d26764d7c043823f0062004403f868d010210fc2208789027230a2018c01700224d7c99d868d00fe2d8c040913104961c5406c817b030e09642a78131052205f4434820b1851007e0088128802b004402887fe8023193c0ff8011009a194400a803f007600c4332801e806300c401d803f002201340508427011100c601d803f002a0044026871500a21b545998540803f33242a040118c92193c0908011003e273c99b40118d621b1c36586510e2a00444d88b5d0079004600f85cb0c9e004436386cb0ca2005c098800702ea4dba00fc0110d621b1c365804d0ca2005c1158057003e1c941f18007008e39142ed936e803f1b2c02c86510d621c5432786c7024e1994942805700b648c400b8011009a0fac8b2801f022a00c202dc6b10456015c120805980ae1ac411580c0803f0a6c00f40578c9e1ac438a8127250a199424880110ca2005c36583e90d8e007c1f4817b015e18dc291854f02e6100200fc43f0a6a02bc1fd8636802300443278649003e453c02b91130a12005c49581f71332265c4b9822523121c3c87e895c80af0044324864f003e453c889886f002e148c49581f7044226644c780b313290046324864f003e21bc026805700220de408e80590a4626d40c9817913750166008837306fa0de400b805700861924327801f229e444c3658509137e26f40c98979110e22244d4870f01c9004602b80170c92193c00f914f22261ac43658509009a1c540c0801100b224f4498887110e6066449d892906ee04ec1304059802e01343278649003e21bc8a780570e2a194436386b10262444c0c08011124a19d4291915f00b222ec5208a3114122264455889700b60fbc7778ef526b60a0422a80030aee)))) (q (q (ReplayFast.packedGroup 6 0x13d422e884d04b900263f3885507f2097427a40078f0a093c13a40038006153c32c80030a46142400591eb087e002402b800d0c2e08a400980070052018c6208011003204cc0a6803c802747ac0058617045210fc00185230026266c0148023026600f41bc8179166d004e8f5800b0c2e08a421f80030a46004c0118133007a05e44dd8019865e2652009d1eb0016185c114843f18820044099832f01890046033818f02d10036001800900ae10fc291800b23d61b2c006822906d2081c0708103014a27944e086dd139900361d980098022014400591eb001a002405780510066235a006c011001a10fc00185230a9e002c8f586cb00fe006401d807d011e10043cd80130246006c0a2401980a23a1c46b832d0cee00a2008c00b16b900360058b5d0016000c2918719008a00449df829100fe153c21f817d00a247ac2d988d700c630a2004c003001a00ec3af807c80070144001801500161c648f586d70daa47c40e6869d0092162487f816f015e2512001c051009a470c00487a7009a470c8f58009015e1c6421f800b15660c7c1a085510372006489886cf16e60c7435181130cc60d3400140198ffa01ec275831d0c1e1bec2c4811107fe42342018019133e0074037400980162d7400f8037005e002c38c8039001200d44eb40098e3200bc0048ced008100e6017800900f61c640d18315221900be00591eb015e0212004c01f0e3210fc004800b007200fc01780418346443201fc00b0b120f8c8e181c3221a033201cc7190d9e1a8c1d9815e80531fd44cd40098e322bbc0058009063201ec12c89e3213200a4109821500362d746874029887e1c6436791eb036a02bc1584009a26219ac33380090052002c2c486568053002c21f8029005f480c20390d101e900a638c81a314b100263338201001647ac1068029076608a40218741001202ec01c85ed10961e4c3a9802f01c500a638c81a3226200a42c4820d001647ac01b8023014e013c023811d00b900de0058ab2805344c4333866b0cae002e8f5852d0052004432a843f10be10ac02881d50372002c18f910d04122964017803d006e1acc03d83150d220c64100820d0df61d0401c85f10e9a43d201bc42b005200440058a59221a0c7c42f81b900a21954296816123e23414869400b80160fdc03f8029019e47ac2968719087e014442f81b7006e2e44008805303721954088803f003a222c35090c507fa01ec37b83590b3a183a01fc43f005201442968111211a217c008842b068e014c0dd863d249600e407f4037897a16e49608698801700a402886550a5a152400d800b006e12e41f183cb095a008c09f833100b2059473040378a5a47ac05780f4806b1b3c60f8486806700949b7401ba60627cc00d90d718160f9c01f89f3181608ec34680330766109c012846d244201b200dc03513e61a3400d899a806b27cc34683f7006a00dc1d9805520ce23bc6689223015100de4f9868d004a4da201ac9f30d1a009455f403180d200960108051000200942ed805a804b014401280170062006c03380210bb60002018c02107ee2e9401886cb0d923152018c051174a48041fb80210b6200c411c806a80632e940088025002e008419593a705d6082404d8132804b005c0108025258204c49bc801b096e0144020402580a200940108ba5006900960128021006233fc0e4807f00a2021c5134025802e00940578021010200d60008e1507ee00da012c017004a00d2001c00301d901be00181ae80db000c08d4069800625ba033c0031155018e00180dc80bb000c0c0405b8006266202ac0030e9d013e0018640808f000c36f400d8006011c006817a808f10b41fb930307d500ee001842f008e34ca006c6bd0d9614b42a78d9f001900960128017007604c2023c52302f500ee25c8047096212dc00b8081022210b4040811100764b0409681050a05011e25884b70972005c02a8ae72582041402380810d3210fc027405589720faa023c08118a9010625c8c54806f106475540358262006e01480350036013c4618003002e008401d812d02f629141ec846c803700d400b801b006e013438a919f096a230c95791d313e620cc01d933b0676159c07483eb05264c140c492c1025500de0018029002e02bc01b806507ee27cc1f5817b085a30a201bc035002e02bc01b8041269208d2020ce4f05c638f41fb92af1692390c1138e4b147236ca01bc0af1c7e302c11a40358052019400b80af07ee00dc0008031006a000c4f9802902f60fdc01b8017015e019407c40378006005c014804f015e05ec001868d00420fdc0328037243e046a01bcb130f12065a014c0170e3214b402891c3069d006e00b801500a21b5c0a78509003600dc0278041008e283425590bf0051013e001812e808f000c02886d7003614243af814f002a005c023804121f206e4027817b15ca2912027c00104e20fdc08c4041808e00040208cf304e2062c10c40479c9e390417882e71c2a4b6c71e4041800608d47278e4105e2097c0c58433145201040c84037802e4e9c01b803f25b6025a01fc003022900de001811519fd00d607382ef00a900c61fb8f81006233fc0408001028e00dc079840b1f1500c60188051000100c61fb8529015e0674123402b800605ea014cb8b020e063403b400980064c6a000c0011bc62c4c78880011bc6) (ReplayFast.packedGroup 4 0x135c49b40098a920194745846914c100160068755125221c4010842503be1c3c8c481d300963fa40de881b10321b8c2f485e7036602dc05c800510021fa421184210af60fb400786d9079e0f6426689368003003408181df0e1e14345b088171032207440687e920ca20bc000892710e221cc01085db03a6012c30a80e3084615ec01386e10bd2179c0d880b70172002c27a4001801a2d8440c87e90ec6205c40681030a1a2edc38781531d022d4c1b480010bb621e443b895b002a25c400883ed09e6107c24780088023176c2a4802b0db20f6415d40098bae17640a98b61102e203440d88590a1a1c3c205802d078e0a0c27987c70d2a44cc3b98bb305e2169c0304001801a040c5b088190ec62d4c38781530a1a1fa45db80af0a9201942118421078a0fb40048bb306fa41344ad80db0001003601281ec801300944ae40078e1e00840ef91891fd2347c04f804b1036205c40c882321fa1b8c37085eb0bd2179c0de87b1101a1e1c3f481b1036602dc05c80050842108c1dc857b001a003c27a83f917861f9c3f280070ede0b2c0aa80090c51003e1dc800b07f22f0c02f87e50f8e1dbc22c83c6801b07cc13a400b88ba1f1c1e3845708aa4452004c57b07720024003827503e60d2c007800b07f21f8c02f882d0f8e097437781008017)) (q (ReplayFast.packedGroup 2 0x160008549001a02bc081802b00ca1d54002892712d6256c28d91ab10321fa421083ed0db20f6452280ad12d1001600680050a3643541be8006800b152401580651272001428485170d4224d4326893f0012114409b81c100164a9c73d842d07920f2c0d28a6080171524015800500ca0f144fe842d09c6) (q (ReplayFast.packedGroup 1 0x400285db124e25ac888851b2356256c40c8763000e25c400883fb085a29149b4925106ce149c32a9130800f249c2a48065015a00541b4936f0305) (ReplayFast.packedGroup 0 0xc40128001000625b2000c0170a92019400681030056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31635 : (runProg 6 (evenMask 217) (s31635,get4 s31635 0) p31635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7730 u116 116),(R u1 Z3 1)⟩,⟨Z917,(R Z5086 u86 86),Z917,Z917⟩,⟨(R Z1919 u102 102),Z6106,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6844,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4069 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R Z5316 u86 86),Z1154,Z1154⟩,⟨(R u44 Z2138 44),Z6320,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3093,Z7012,Z3093,Z3093⟩⟩,⟨⟨Z429,Z4827,Z429,Z429⟩,⟨Z1364,(R Z5538 u90 90),Z1364,Z1364⟩,⟨Z2342,Z6490,Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z7169,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R (R Z4961 u12 12) u76 76),Z695,Z695⟩,⟨(R u126 Z1530 126),Z5984,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2549 49),(R Z6664 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R Z7530 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7766 u116 116),Z35⟩,⟨(R Z966 u81 81),Z5141,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6139,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2912,Z6899,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z267 38),Z4665,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1188,(R Z5359 u86 86),Z1188,Z1188⟩,⟨Z2154,(R Z6364 u88 88),Z2154,Z2154⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7071,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4899,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1395,Z5661,Z1395,Z1395⟩,⟨Z2375,Z6539,Z2375,Z2375⟩,⟨(R u127 Z3297 127),(R Z7396 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z719,(R (R Z4984 u12 12) u76 76),Z719,Z719⟩,⟨Z1629,(R Z6018 u116 116),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z6706 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,Z7577,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨(R (R Z1021 u88 88) u116 116),Z5184,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6240 u88 88),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2981,(R Z6948 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4749 u12 12) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1204,(R Z5404 u86 86),Z1204,Z1204⟩,⟨(R Z2186 u108 108),Z6404,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3217 126),Z7108,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4921 u12 12) u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5823,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6571,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3355,(R Z7441 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5010 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6047 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z6730,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7640 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,(R Z5223 u90 90),Z1079,Z1079⟩,⟨Z2105,Z6286,Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6976,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4788 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1291,Z5484,Z1291,Z1291⟩,⟨(R u44 Z2245 44),Z6452,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3238 63),Z7129,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4940 u12 12) u76 76) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,Z5890,Z1495,Z1495⟩,⟨(R u49 Z2522 49),Z6606,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,(R Z7506 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5047 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,Z6071,Z1817,Z1817⟩,⟨(R u126 Z2790 126),(R (R Z6803 u88 88) u116 116),(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3665,Z7677,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z7739,(R u1 Z9 1)⟩,⟨Z940,Z5099,Z940,Z940⟩,⟨(R u38 Z1929 38),(R Z6114 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2866,Z6879,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4079 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R Z5325 u86 86),Z1171,Z1171⟩,⟨Z2142,(R Z6339 u116 116),Z2142,Z2142⟩,⟨(R Z3119 u116 116),(R Z7024 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5561 u90 90),Z1371,Z1371⟩,⟨Z2348,Z6496,Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z7296,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R (R (R Z4966 u12 12) u76 76) u90 90),Z703,Z703⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6671,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,(R Z7544 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R Z7805 u116 116),(R u1 Z40 1)⟩,⟨Z976,Z5146,Z976,Z976⟩,⟨(R Z2001 u40 40),Z6148,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,Z6921,Z2935,Z2935⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4735 u12 12) u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1192,(R Z5367 u86 86),Z1192,Z1192⟩,⟨Z2168,(R Z6372 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3164 127),(R Z7084 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,(R (R Z4906 u12 12) u76 76),Z492,Z492⟩,⟨Z1401,Z5730,Z1401,Z1401⟩,⟨Z2381,Z6548,Z2381,Z2381⟩,⟨Z3318,(R (R Z7408 u88 88) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z723,(R (R Z4991 u12 12) u76 76),Z723,Z723⟩,⟨Z1645,Z6026,Z1645,Z1645⟩,⟨Z2656,Z6711,Z2656,Z2656⟩,⟨Z3575,Z7591,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1044,(R Z5196 u86 86),Z1044,Z1044⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6248,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z2992 126),(R Z6955 u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z334 79),Z4757,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1236,(R Z5413 u86 86),Z1236,Z1236⟩,⟨(R u44 Z2191 44),Z6414,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3221 126),Z7114,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4925 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,Z5830,Z1447,Z1447⟩,⟨Z2454,Z6580,Z2454,Z2454⟩,⟨Z3375,(R Z7486 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5032 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1752 100),Z6054,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2738 113),(R Z6745 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z7646,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3883,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1086,Z5289,Z1086,Z1086⟩,⟨Z2110,Z6292,Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z6981,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4796 u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1298,Z5496,Z1298,Z1298⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6459,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3248 127),Z7135,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4946 u12 12) u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z5956,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6619 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7511 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5052 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6080,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2811 63),(R Z6815 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3672,Z7687,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,Z7747,(R u65 Z19 65)⟩,⟨Z950,(R Z5108 u90 90),Z950,Z950⟩,⟨(R u38 Z1933 38),Z6122,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2881,Z6885,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4108 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z5333 u86 86) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z6348,Z2146,Z2146⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7034 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4877,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R Z5569 u90 90),Z1381,Z1381⟩,⟨(R u38 Z2353 38),Z6512,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3273 63),(R Z7318 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R (R (R Z4972 u12 12) u76 76) u90 90),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5998,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6692 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R Z7562 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R Z7816 u116 116),(R u65 Z63 65)⟩,⟨Z987,Z5169,Z987,Z987⟩,⟨(R u104 Z2007 104),(R Z6159 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4739 u12 12) u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1196,(R Z5371 u86 86),Z1196,Z1196⟩,⟨Z2172,(R (R Z6390 u88 88) u116 116),Z2172,Z2172⟩,⟨(R u126 Z3209 126),(R (R Z7092 u88 88) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4910 u12 12) u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1409,Z5739,Z1409,Z1409⟩,⟨(R u126 Z2390 126),(R Z6559 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3325,Z7413,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4999 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z6031,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2669,Z6716,Z2669,Z2669⟩,⟨Z3589,Z7596,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5205 u86 86),Z1063,Z1063⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨(R u126 Z3003 126),Z6960,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R Z5420 u90 90),Z1273,Z1273⟩,⟨Z2230,Z6436,Z2230,Z2230⟩,⟨(R u126 Z3225 126),Z7118,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4931 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z5843,Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z6590 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3395,(R Z7491 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5037 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),Z6059,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),Z6777,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z7651,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4049 u12 12) u76 76),Z179,Z179⟩,⟨Z1096,Z5296,Z1096,Z1096⟩,⟨Z2121,Z6302,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z6989 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4807,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1307,(R Z5510 u90 90),Z1307,Z1307⟩,⟨Z2305,Z6470,Z2305,Z2305⟩,⟨(R u127 Z3252 127),Z7148,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R (R (R Z4950 u12 12) u76 76) u86 86),Z682,Z682⟩,⟨Z1505,Z5966,Z1505,Z1505⟩,⟨(R u113 Z2534 113),Z6624,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7518 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5061,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1874 38),(R Z6091 u116 116),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2826 63),Z6820,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,Z7695,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7758,(R u65 Z24 65)⟩,⟨Z961,Z5131,Z961,Z961⟩,⟨(R u38 Z1943 38),Z6132,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2885 u40 40),Z6890,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z4179,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1184,(R Z5341 u86 86),Z1184,Z1184⟩,⟨(R u44 Z2150 44),(R Z6358 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3139 63),(R Z7065 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z465,Z4890,Z465,Z465⟩,⟨Z1390,Z5636,Z1390,Z1390⟩,⟨Z2361,Z6532,Z2361,Z2361⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7351,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z715,(R (R (R Z4976 u12 12) u76 76) u90 90),Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6700,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7566 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R Z7849 u116 116),(R u65 Z68 65)⟩,⟨(R u82 Z998 82),Z5178,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2015,Z6166,Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6943 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4745 u12 12) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1200,(R Z5393 u86 86),Z1200,Z1200⟩,⟨Z2182,(R Z6398 u88 88),Z2182,Z2182⟩,⟨(R u126 Z3213 126),Z7096,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z512,(R (R Z4916 u12 12) u76 76),Z512,Z512⟩,⟨Z1429,Z5750,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6564,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3341,(R Z7431 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5006 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6042,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u36 36),Z6721,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3613,Z7629,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5210,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2093,Z6272,Z2093,Z2093⟩,⟨Z3018,Z6971,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨(R (R Z1285 u81 81) u90 90),Z5457,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),Z6444,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3229 126),Z7124,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4935 u12 12) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5855,Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z6596,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3413,(R Z7501 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5042 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z6064,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u38 Z2765 38),(R Z6793 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3647,(R Z7664 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4059 u12 12) u76 76) u86 86),Z194,Z194⟩,⟨(R Z1102 u18 18),Z5310,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2134,Z6311,Z2134,Z2134⟩,⟨Z3086,(R Z6998 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),(R Z4818 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,(R Z5521 u90 90),Z1341,Z1341⟩,⟨Z2326,(R Z6482 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3256 127),Z7159,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R (R Z4955 u12 12) u76 76),Z691,Z691⟩,⟨Z1512,(R Z5976 u88 88),Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z6659,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3501,(R Z7523 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5076 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1897,Z6096,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z6826 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3699,(R Z7709 u116 116),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R Z7731 u116 116),(R u1 Z5 1)⟩,⟨Z922,(R Z5088 u90 90),Z922,Z922⟩,⟨(R Z1920 u102 102),Z6108,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6845 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4071 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,(R Z5320 u86 86),Z1155,Z1155⟩,⟨(R u44 Z2139 44),Z6328,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3101,(R Z7013 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),Z4835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5539 u90 90),Z1366,Z1366⟩,⟨Z2344,Z6492,Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z7170 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R (R Z4962 u12 12) u76 76),Z696,Z696⟩,⟨(R u126 Z1536 126),Z5986,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2572 113),Z6667,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,(R Z7537 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7767 u116 116),(R u1 Z36 1)⟩,⟨(R Z967 u81 81),Z5143,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6140,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2920 49),Z6900,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z4685,Z268,Z268⟩,⟨Z1189,(R Z5361 u86 86),Z1189,Z1189⟩,⟨Z2155,(R Z6366 u88 88),Z2155,Z2155⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7081,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4901,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1396,Z5698,Z1396,Z1396⟩,⟨(R u126 Z2377 126),Z6540,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3299 127),Z7397,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z720,(R (R Z4987 u12 12) u76 76),Z720,Z720⟩,⟨Z1630,(R Z6019 u116 116),Z1630,Z1630⟩,⟨(R u113 Z2636 113),(R Z6707 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7587,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5188,Z1023,Z1023⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6242,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2986 u62 62),(R Z6949 u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4752 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1205,(R Z5408 u86 86),Z1205,Z1205⟩,⟨Z2187,Z6408,Z2187,Z2187⟩,⟨(R u126 Z3218 126),Z7109,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4922 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5824,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6572,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7442,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5029 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6048 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6734 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,Z7641,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3880,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1080,(R Z5232 u90 90),Z1080,Z1080⟩,⟨Z2107,Z6288,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z6978,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4791 u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1292,Z5486,Z1292,Z1292⟩,⟨(R u44 Z2248 44),Z6455,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3241 63),Z7131,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4941 u12 12) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,Z5918,Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6608,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7508 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5048 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6072,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6804 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3666,Z7683,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3730,Z7744,(R u1 Z10 1)⟩,⟨Z941,Z5100,Z941,Z941⟩,⟨(R u38 Z1930 38),Z6118,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2872,(R Z6881 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4093 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z5328 u86 86) u90 90),Z1174,Z1174⟩,⟨Z2143,(R Z6340 u116 116),Z2143,Z2143⟩,⟨(R Z3120 u108 108),Z7025,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4856,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z5566 u90 90),Z1375,Z1375⟩,⟨Z2349,Z6500,Z2349,Z2349⟩,⟨(R u63 Z3270 63),Z7305,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,(R (R (R Z4967 u12 12) u76 76) u90 90),Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5994,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6672,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3533,(R Z7545 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R Z7812 u116 116),(R u1 Z42 1)⟩,⟨Z977,Z5165,Z977,Z977⟩,⟨(R Z2002 u40 40),Z6155,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6929 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4736 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1193,(R Z5368 u86 86),Z1193,Z1193⟩,⟨Z2169,(R Z6378 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3165 127),(R Z7085 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z503,(R (R (R Z4907 u12 12) u76 76) u90 90),Z503,Z503⟩,⟨Z1403,Z5733,Z1403,Z1403⟩,⟨(R u126 Z2384 126),Z6555,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,(R Z7409 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4995 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),Z6027,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2658,Z6712,Z2658,Z2658⟩,⟨Z3577,Z7593,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z5197 u86 86),Z1046,Z1046⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6250,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2994,(R (R Z6956 u88 88) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z335 79),Z4760,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1254,(R Z5415 u86 86),Z1254,Z1254⟩,⟨(R u44 Z2193 44),Z6415,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3222 126),(R Z7115 u116 116),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z618,(R (R Z4926 u12 12) u76 76),Z618,Z618⟩,⟨Z1452,Z5833,Z1452,Z1452⟩,⟨(R Z2478 u40 40),Z6586,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3378,Z7488,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5033 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1753 100),Z6055,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2739 113),Z6746,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z7648,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3884,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1090,Z5292,Z1090,Z1090⟩,⟨Z2112,(R Z6294 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3057 127),Z6982,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4797 u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1300,Z5500,Z1300,Z1300⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6460,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3249 127),Z7136,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R (R (R Z4947 u12 12) u76 76) u86 86),Z669,Z669⟩,⟨Z1501,Z5958,Z1501,Z1501⟩,⟨(R u113 Z2528 113),(R Z6620 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R Z7512 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5054 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6087,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),Z6817,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7689,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,Z7755,(R u65 Z20 65)⟩,⟨Z951,(R Z5111 u90 90),Z951,Z951⟩,⟨(R u38 Z1934 38),Z6128,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2882 u40 40),Z6886,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z244,(R (R Z4112 u12 12) u76 76),Z244,Z244⟩,⟨(R Z1180 u88 88),(R (R Z5335 u86 86) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),(R Z6350 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3124,(R Z7035 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5573 u90 90),Z1382,Z1382⟩,⟨Z2355,(R Z6522 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3274 63),Z7322,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z711,(R (R (R Z4973 u12 12) u76 76) u90 90),Z711,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6000,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6695,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,(R Z7563 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3794,Z7817,(R u82 (R u65 Z64 65) 82)⟩,⟨Z988,Z5170,Z988,Z988⟩,⟨(R u104 Z2009 104),(R Z6160 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),Z6934,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4740 u12 12) u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1197,(R Z5390 u86 86),Z1197,Z1197⟩,⟨Z2179,(R (R Z6391 u88 88) u116 116),Z2179,Z2179⟩,⟨(R u126 Z3210 126),(R Z7093 u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4913 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1412,Z5740,Z1412,Z1412⟩,⟨(R u126 Z2393 126),(R Z6560 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3326,Z7419,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5000 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),Z6032,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6717 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,Z7610,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R Z5206 u86 86),Z1064,Z1064⟩,⟨Z2084,Z6259,Z2084,Z2084⟩,⟨Z3005,Z6967,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z344 79),(R Z4768 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5424 u90 90),Z1274,Z1274⟩,⟨Z2235,(R Z6438 u116 116),Z2235,Z2235⟩,⟨(R u126 Z3226 126),Z7119,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4932 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,Z5845,Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6591 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R Z7498 u88 88) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5038 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z6060,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,Z6781,Z2750,Z2750⟩,⟨Z3642,Z7656,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4051 u12 12) u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1098 u18 18),Z5299,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2130,Z6306,Z2130,Z2130⟩,⟨Z3068,Z6990,Z3068,Z3068⟩⟩,⟨⟨(R Z400 u88 88),Z4810,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1310 u18 18),(R Z5514 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2317,Z6472,Z2317,Z2317⟩,⟨(R u127 Z3253 127),(R Z7149 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R (R (R Z4952 u12 12) u76 76) u90 90),Z688,Z688⟩,⟨Z1506,Z5968,Z1506,Z1506⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6627,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3467,(R (R Z7519 u88 88) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5070,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1875 38),(R Z6092 u116 116),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2834 127),Z6821,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,Z7696,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7763 u116 116),(R u65 Z25 65)⟩,⟨Z963,Z5134,Z963,Z963⟩,⟨(R u38 Z1944 38),Z6134,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 Z2888 104),Z6891,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z261,(R Z4272 u86 86),Z261,Z261⟩,⟨Z1185,(R Z5350 u86 86),Z1185,Z1185⟩,⟨(R u44 Z2151 44),(R Z6360 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3140 63),Z7066,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z476,Z4891,Z476,Z476⟩,⟨Z1392,Z5656,Z1392,Z1392⟩,⟨(R u38 Z2363 38),Z6535,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7359 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z716,(R (R (R Z4977 u12 12) u76 76) u90 90),Z716,Z716⟩,⟨Z1606,Z6014,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z6702 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,Z7567,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3800,(R Z7850 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z999 82),Z5179,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2019,Z6168,Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6944,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4746 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1201,(R Z5395 u86 86),Z1201,Z1201⟩,⟨(R Z2183 u108 108),(R Z6399 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3214 126),Z7097,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4917 u12 12) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1438,Z5818,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6566,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5007 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6043,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6727,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7630 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨(R (R Z1074 u81 81) u86 86),Z5211,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2095,Z6280,Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z6972,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z359,Z4782,Z359,Z359⟩,⟨(R (R Z1286 u81 81) u90 90),Z5458,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),Z6446,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7125 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4937 u12 12) u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5857,Z1490,Z1490⟩,⟨(R u49 Z2516 49),Z6598,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3417,(R Z7502 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5043 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1797 100),Z6067,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u38 Z2769 38),(R Z6794 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3649,Z7665,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4060 u12 12) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5313 u86 86) u90 90),Z1129,Z1129⟩,⟨Z2135,Z6312,Z2135,Z2135⟩,⟨(R u44 Z3087 44),Z6999,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4819 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5525 u90 90),Z1343,Z1343⟩,⟨Z2328,(R Z6484 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3257 127),Z7162,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R (R Z4958 u12 12) u76 76),Z692,Z692⟩,⟨Z1514,Z5978,Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z6660,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z7527 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5077 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1911,Z6098,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6827,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,Z7710,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7732,(R u1 Z7 1)⟩,⟨Z938,Z5090,Z938,Z938⟩,⟨(R Z1922 u102 102),Z6111,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z6846,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4075 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z5323 u86 86),Z1167,Z1167⟩,⟨(R u44 Z2140 44),Z6336,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3110,Z7014,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),Z4842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z5559 u90 90),Z1369,Z1369⟩,⟨Z2345,Z6494,Z2345,Z2345⟩,⟨(R u127 Z3262 127),(R Z7171 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z697,(R (R Z4963 u12 12) u76 76),Z697,Z697⟩,⟨(R u126 Z1542 126),Z5988,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2573 113),Z6668,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R Z7542 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,Z7768,(R u1 Z37 1)⟩,⟨(R Z969 u81 81),Z5144,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6917,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,(R (R Z4733 u12 12) u76 76),Z275,Z275⟩,⟨Z1190,(R Z5365 u86 86),Z1190,Z1190⟩,⟨Z2156,(R Z6368 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z7082 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R (R Z4904 u12 12) u76 76),Z484,Z484⟩,⟨Z1398,Z5703,Z1398,Z1398⟩,⟨Z2378,Z6546,Z2378,Z2378⟩,⟨(R u127 Z3300 127),(R Z7399 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z721,(R (R Z4988 u12 12) u76 76),Z721,Z721⟩,⟨Z1631,(R Z6020 u116 116),Z1631,Z1631⟩,⟨(R Z2645 u116 116),(R Z6708 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3569,Z7588,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5193 u86 86),Z1025,Z1025⟩,⟨(R u104 Z2064 104),Z6244,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2989,(R Z6950 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z328 79),Z4753,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1208,(R Z5410 u86 86),Z1208,Z1208⟩,⟨(R Z2188 u108 108),Z6410,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3219 126),Z7110,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4923 u12 12) u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1445 u76 76),Z5826,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6578,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z7450 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5030 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z6051,Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6736,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,Z7642,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3881,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1084,Z5265,Z1084,Z1084⟩,⟨Z2108,Z6290,Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R Z6979 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4792 u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1294,Z5491,Z1294,Z1294⟩,⟨(R u44 Z2254 44),Z6456,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3244 63),Z7133,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4944 u12 12) u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,Z5954,Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6615,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R (R Z7509 u88 88) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5049 u12 12) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1848 100),Z6078,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2806,(R Z6805 u88 88),Z2806,Z2806⟩,⟨Z3668,(R Z7685 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7745 u116 116),(R u1 Z12 1)⟩,⟨Z948,(R Z5103 u90 90),Z948,Z948⟩,⟨(R u38 Z1931 38),Z6119,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2877,(R Z6882 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4096 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z5329 u86 86) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6342,Z2144,Z2144⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7031 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R Z5567 u90 90),Z1376,Z1376⟩,⟨(R u38 Z2350 38),Z6503,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3271 63),(R Z7309 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,(R (R (R Z4968 u12 12) u76 76) u90 90),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5995,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6690 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3534,(R Z7555 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7813,(R u1 Z44 1)⟩,⟨Z979,Z5166,Z979,Z979⟩,⟨(R u104 Z2004 104),Z6156,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2943 113),Z6930,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4737 u12 12) u76 76) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1194,(R Z5369 u86 86),Z1194,Z1194⟩,⟨Z2170,(R Z6380 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3166 127),(R Z7087 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4908 u12 12) u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1405,Z5735,Z1405,Z1405⟩,⟨(R u126 Z2386 126),Z6556,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3320,(R Z7410 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4996 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1654 u88 88),Z6028,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,Z6713,Z2665,Z2665⟩,⟨Z3578,(R Z7594 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R Z5201 u86 86),Z1048,Z1048⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6252,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u126 Z2997 126),(R Z6957 u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 Z340 79),Z4761,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,(R Z5418 u90 90),Z1259,Z1259⟩,⟨Z2215,Z6416,Z2215,Z2215⟩,⟨(R u126 Z3223 126),Z7116,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4929 u12 12) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1468,Z5839,Z1468,Z1468⟩,⟨(R u104 Z2494 104),Z6587,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3392,(R Z7489 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5034 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1763 u102 102),Z6056,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),Z6747,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7649 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z173,(R (R Z3976 u12 12) u76 76),Z173,Z173⟩,⟨Z1091,Z5294,Z1091,Z1091⟩,⟨Z2113,Z6298,Z2113,Z2113⟩,⟨(R u127 Z3061 127),Z6984,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4802,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1301,Z5504,Z1301,Z1301⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6462,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3250 127),Z7144,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R (R (R Z4948 u12 12) u76 76) u86 86),Z671,Z671⟩,⟨Z1502,Z5959,Z1502,Z1502⟩,⟨(R u113 Z2530 113),Z6622,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7514 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z794 79),(R Z5057 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6818,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3682,Z7693,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7756 u116 116),(R u65 Z21 65)⟩,⟨Z952,(R Z5112 u90 90),Z952,Z952⟩,⟨(R u38 Z1941 38),Z6130,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2883 u40 40),(R Z6887 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z247,(R (R Z4116 u12 12) u76 76),Z247,Z247⟩,⟨Z1181,(R (R Z5336 u86 86) u90 90),Z1181,Z1181⟩,⟨(R u44 Z2148 44),(R Z6352 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3136 63),Z7036,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z455,Z4885,Z455,Z455⟩,⟨Z1388,Z5601,Z1388,Z1388⟩,⟨(R u38 Z2357 38),(R Z6524 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7329 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z712,(R (R (R Z4974 u12 12) u76 76) u90 90),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6006,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6696,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,(R (R Z7564 u88 88) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,Z7839,(R u65 Z66 65)⟩,⟨Z989,Z5173,Z989,Z989⟩,⟨(R u104 Z2010 104),Z6163,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),Z6935,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R Z4743 u12 12) u76 76),Z300,Z300⟩,⟨Z1198,(R Z5391 u86 86),Z1198,Z1198⟩,⟨Z2180,(R (R Z6392 u88 88) u116 116),Z2180,Z2180⟩,⟨(R u126 Z3211 126),(R Z7094 u88 88),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4914 u12 12) u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1425,Z5744,Z1425,Z1425⟩,⟨(R Z2396 u102 102),Z6562,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3327,Z7422,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5004 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u36 36),Z6719,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3593,Z7611,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5208 u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2089,Z6260,Z2089,Z2089⟩,⟨(R u126 Z3008 126),(R Z6968 u116 116),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u79 Z346 79),Z4769,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5428 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),Z6442,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3227 126),Z7120,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4933 u12 12) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1480,Z5847,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R Z6592 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7499 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z758,(R (R Z5039 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1788 u36 36),Z6062,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6782,Z2753,Z2753⟩,⟨Z3644,Z7658,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4056 u12 12) u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1099 u18 18),Z5300,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2131,Z6308,Z2131,Z2131⟩,⟨Z3071,Z6993,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨Z1311,(R Z5515 u90 90),Z1311,Z1311⟩,⟨Z2318,Z6478,Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z7150,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R (R Z4953 u12 12) u76 76),Z689,Z689⟩,⟨Z1508,Z5972,Z1508,Z1508⟩,⟨Z2541,Z6628,Z2541,Z2541⟩,⟨Z3498,(R Z7520 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1879 38),Z6094,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2837 127),Z6823,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,Z7703,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,Z7764,(R u65 Z28 65)⟩,⟨(R Z964 u81 81),Z5135,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6135,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u104 Z2899 104),Z6893,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u38 Z262 38),Z4525,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1186,(R Z5352 u86 86),Z1186,Z1186⟩,⟨(R u44 Z2152 44),(R Z6362 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7067,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z478,Z4894,Z478,Z478⟩,⟨Z1393,Z5659,Z1393,Z1393⟩,⟨(R u38 Z2366 38),Z6536,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3295 127),Z7360,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z717,(R (R Z4979 u12 12) u76 76),Z717,Z717⟩,⟨Z1617,Z6015,Z1617,Z1617⟩,⟨(R u113 Z2633 113),(R Z6703 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7568,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,Z7851,(R u65 Z70 65)⟩,⟨Z1004,Z5180,Z1004,Z1004⟩,⟨Z2029,Z6236,Z2029,Z2029⟩,⟨Z2961,(R Z6946 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4747 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1202,(R Z5400 u86 86),Z1202,Z1202⟩,⟨(R Z2184 u108 108),(R Z6400 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z3215 126),Z7106,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4918 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5819,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6567,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7434,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5008 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6044,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6728 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7631 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R Z1075 u81 81),Z5219,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2102,(R Z6282 u116 116),Z2102,Z2102⟩,⟨(R u63 Z3031 63),Z6973,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z365,(R Z4784 u86 86),Z365,Z365⟩,⟨(R Z1287 u81 81),Z5461,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z6448,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z7126,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4938 u12 12) u76 76) u86 86) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,Z5858,Z1492,Z1492⟩,⟨(R u49 Z2517 49),Z6599,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3418,(R Z7503 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5044 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),Z6068,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2775 u62 62),(R Z6795 u88 88),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4061 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,(R Z5314 u86 86),Z1130,Z1130⟩,⟨Z2136,Z6316,Z2136,Z2136⟩,⟨(R u44 Z3088 44),Z7000,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4821 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R Z5529 u90 90),Z1362,Z1362⟩,⟨Z2329,Z6486,Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R Z7167 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R (R Z4959 u12 12) u76 76),Z693,Z693⟩,⟨Z1517,Z5980,Z1517,Z1517⟩,⟨(R u49 Z2546 49),(R Z6662 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z7528 u88 88) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5084 u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1917,Z6099,Z1917,Z1917⟩,⟨(R u127 Z2847 127),Z6828,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3704,Z7721,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z7738 u116 116),(R u1 Z8 1)⟩,⟨Z939,Z5091,Z939,Z939⟩,⟨Z1923,Z6112,Z1923,Z1923⟩,⟨Z2859,(R Z6860 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4077 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z5324 u86 86),Z1168,Z1168⟩,⟨Z2141,(R Z6338 u116 116),Z2141,Z2141⟩,⟨(R (R Z3118 u108 108) u116 116),Z7015,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4852,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5560 u90 90),Z1370,Z1370⟩,⟨Z2347,Z6495,Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7172,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,(R (R Z4964 u12 12) u76 76),Z702,Z702⟩,⟨(R (R Z1547 u86 86) u90 90),Z5991,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6670,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3528,(R (R Z7543 u88 88) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7773 u116 116),(R u1 Z39 1)⟩,⟨Z970,Z5145,Z970,Z970⟩,⟨(R Z1998 u40 40),Z6147,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6918 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,(R (R Z4734 u12 12) u76 76),Z284,Z284⟩,⟨Z1191,(R Z5366 u86 86),Z1191,Z1191⟩,⟨Z2167,(R Z6371 u88 88),Z2167,Z2167⟩,⟨(R u127 Z3163 127),(R Z7083 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z4905 u12 12) u76 76) u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1399,Z5725,Z1399,Z1399⟩,⟨(R u126 Z2380 126),Z6547,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3317,(R Z7400 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z722,(R (R Z4989 u12 12) u76 76),Z722,Z722⟩,⟨Z1644,Z6023,Z1644,Z1644⟩,⟨Z2652,Z6710,Z2652,Z2652⟩,⟨Z3572,Z7589,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R (R Z5194 u86 86) u90 90),Z1037,Z1037⟩,⟨(R u104 Z2065 104),Z6246,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u62 62),(R Z6951 u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4754 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R Z5412 u86 86),Z1235,Z1235⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨(R u126 Z3220 126),Z7112,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4924 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5828,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6579,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5031 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),Z6052,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),Z6737,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,Z7644,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3882,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1085,Z5288,Z1085,Z1085⟩,⟨Z2109,Z6291,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z6980,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4795 u86 86),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1295,Z5494,Z1295,Z1295⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6458,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3247 63),(R Z7134 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4945 u12 12) u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,Z5955,Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6616,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R Z7510 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5051 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6079,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2808 63),Z6808,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3670,(R Z7686 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7746,(R u1 Z18 1)⟩,⟨Z949,(R Z5104 u90 90),Z949,Z949⟩,⟨(R u38 Z1932 38),Z6120,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2880 u40 40),Z6883,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4097 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z5332 u86 86) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z6347,Z2145,Z2145⟩,⟨(R (R Z3122 u108 108) u116 116),Z7032,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4876,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R Z5568 u90 90),Z1377,Z1377⟩,⟨Z2352,Z6504,Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R Z7310 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,(R (R (R Z4971 u12 12) u76 76) u90 90),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5996,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6691 u116 116),Z2594,Z2594⟩,⟨Z3536,(R Z7556 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R Z7815 u116 116),(R u65 Z62 65)⟩,⟨Z980,Z5168,Z980,Z980⟩,⟨(R u104 Z2006 104),(R Z6158 u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2946 113),Z6931,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4738 u12 12) u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1195,(R Z5370 u86 86),Z1195,Z1195⟩,⟨Z2171,(R Z6386 u88 88),Z2171,Z2171⟩,⟨(R u126 Z3208 126),(R Z7091 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4909 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,Z5736,Z1407,Z1407⟩,⟨Z2387,(R Z6557 u116 116),Z2387,Z2387⟩,⟨Z3324,Z7412,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4998 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,Z6030,Z1655,Z1655⟩,⟨(R Z2668 u36 36),Z6715,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,Z7595,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1049,(R Z5204 u86 86),Z1049,Z1049⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6254,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u126 Z3002 126),(R Z6958 u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z341 79),Z4763,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R Z5419 u90 90),Z1260,Z1260⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨(R u126 Z3224 126),Z7117,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4930 u12 12) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1470,Z5841,Z1470,Z1470⟩,⟨(R u104 Z2495 104),Z6588,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3393,(R Z7490 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5036 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6769,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,Z7650,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z3988 u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1092,Z5295,Z1092,Z1092⟩,⟨Z2115,Z6300,Z2115,Z2115⟩,⟨(R u127 Z3062 127),Z6988,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4806,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1304,Z5506,Z1304,Z1304⟩,⟨Z2300,Z6464,Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z7146,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,(R (R (R Z4949 u12 12) u76 76) u86 86),Z676,Z676⟩,⟨Z1503,Z5960,Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6623,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R Z7516 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z810 u76 76),(R Z5059 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1873 38),(R Z6090 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2820 63),Z6819,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3683,(R Z7694 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7757,(R u65 Z23 65)⟩,⟨Z960,Z5127,Z960,Z960⟩,⟨(R u38 Z1942 38),Z6131,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2884 u40 40),Z6889,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z249,Z4177,Z249,Z249⟩,⟨Z1183,(R (R Z5337 u86 86) u90 90),Z1183,Z1183⟩,⟨(R u44 Z2149 44),(R Z6354 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3137 63),Z7057,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z459,Z4886,Z459,Z459⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨(R u38 Z2359 38),Z6528,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7331,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z714,(R (R (R Z4975 u12 12) u76 76) u90 90),Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6007,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6699,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3547,(R (R Z7565 u88 88) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3797,Z7842,(R u82 (R u65 Z67 65) 82)⟩,⟨Z990,Z5175,Z990,Z990⟩,⟨(R u104 Z2013 104),Z6164,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2955 113),Z6936,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4744 u12 12) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1199,(R Z5392 u86 86),Z1199,Z1199⟩,⟨Z2181,(R Z6394 u88 88),Z2181,Z2181⟩,⟨(R u126 Z3212 126),Z7095,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4915 u12 12) u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1427,Z5745,Z1427,Z1427⟩,⟨Z2401,Z6563,Z2401,Z2401⟩,⟨Z3335,Z7423,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5005 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6040,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u36 36),Z6720,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3594,Z7628,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5209,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2090,Z6264,Z2090,Z2090⟩,⟨(R Z3015 u90 90),Z6970,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z349,Z4773,Z349,Z349⟩,⟨(R (R Z1283 u81 81) u90 90),Z5443,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),Z6443,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3228 126),Z7122,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4934 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5853,Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6595,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3410,(R Z7500 u88 88),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5040 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z6063,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2756 38),Z6791,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3645,Z7663,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4057 u12 12) u76 76) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1101 u18 18),Z5304,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2133,Z6310,Z2133,Z2133⟩,⟨(R u44 Z3085 44),Z6997,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4815 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1314 u18 18),(R Z5516 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2319,Z6480,Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z7151,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R (R Z4954 u12 12) u76 76),Z690,Z690⟩,⟨Z1511,(R Z5974 u88 88),Z1511,Z1511⟩,⟨(R u49 Z2542 49),Z6658,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R Z7521 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z5074 u86 86) u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1885,Z6095,Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6825,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,Z7708,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3762,Z7765,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z965 u81 81),Z5136,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6136,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6898 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u38 Z263 38),Z4527,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1187,(R Z5356 u86 86),Z1187,Z1187⟩,⟨Z2153,(R Z6363 u88 88),Z2153,Z2153⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7068 u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4895,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1394,Z5660,Z1394,Z1394⟩,⟨(R Z2371 u62 62),Z6538,(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨(R u127 Z3296 127),(R Z7395 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z718,(R (R Z4980 u12 12) u76 76),Z718,Z718⟩,⟨Z1628,Z6016,Z1628,Z1628⟩,⟨(R u113 Z2634 113),(R Z6704 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7575 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3823,(R Z7852 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1010 82),Z5183,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6238 u88 88),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2965,(R Z6947 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4748 u12 12) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1203,(R Z5401 u86 86),Z1203,Z1203⟩,⟨(R Z2185 u108 108),Z6402,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3216 126),Z7107,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4919 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),Z5821,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6568,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5009 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6729,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,Z7632,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z153,Z3868,Z153,Z153⟩,⟨Z1078,(R Z5222 u90 90),Z1078,Z1078⟩,⟨Z2104,(R Z6284 u116 116),Z2104,Z2104⟩,⟨(R u63 Z3037 63),Z6974,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z370,(R (R Z4785 u86 86) u90 90),Z370,Z370⟩,⟨Z1289,Z5462,Z1289,Z1289⟩,⟨(R u44 Z2243 44),Z6450,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3237 63),Z7127,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4939 u12 12) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,Z5864,Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6600,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7504 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5045 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z6070,Z1808,Z1808⟩,⟨(R u126 Z2781 126),(R Z6796 u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3661,Z7676,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4063 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R Z5315 u86 86),Z1153,Z1153⟩,⟨(R u44 Z2137 44),Z6319,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3091 44),(R Z7006 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4823 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R Z5535 u90 90),Z1363,Z1363⟩,⟨Z2330,Z6488,Z2330,Z2330⟩,⟨(R u127 Z3259 127),Z7168,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R (R Z4960 u12 12) u76 76),Z694,Z694⟩,⟨Z1529,Z5982,Z1529,Z1529⟩,⟨(R u49 Z2547 49),(R Z6663 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R Z7529 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5085 u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1918 u102 102),Z6100,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6837,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3706,Z7728,Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31635 ok31635)
